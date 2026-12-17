param(
    [Parameter(Mandatory=$true)][int]$TimeoutSec,
    [Parameter(Mandatory=$true)][string]$WorkDir,
    [string]$CmdLine = "",
    [string]$CmdB64 = "",
    [int]$MaxJobMiB = 4096
)

if ($CmdB64 -ne "") {
    $CmdLine = [System.Text.Encoding]::UTF8.GetString([System.Convert]::FromBase64String($CmdB64))
}
if ($CmdLine -eq "") {
    throw "Either CmdLine or CmdB64 must be provided."
}

$code = @'
using System;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;

public class HardJobRunner {
    [StructLayout(LayoutKind.Sequential)]
    public struct STARTUPINFO {
        public uint cb;
        public string lpReserved;
        public string lpDesktop;
        public string lpTitle;
        public uint dwX, dwY, dwXSize, dwYSize, dwXCountChars, dwYCountChars, dwFillAttribute, dwFlags;
        public short wShowWindow, cbReserved2;
        public IntPtr lpReserved2, hStdInput, hStdOutput, hStdError;
    }
    [StructLayout(LayoutKind.Sequential)]
    public struct PROCESS_INFORMATION {
        public IntPtr hProcess, hThread;
        public uint dwProcessId, dwThreadId;
    }
    [StructLayout(LayoutKind.Sequential)]
    public struct SECURITY_ATTRIBUTES {
        public int nLength;
        public IntPtr lpSecurityDescriptor;
        public int bInheritHandle;
    }
    [StructLayout(LayoutKind.Sequential)]
    public struct IO_COUNTERS {
        public ulong ReadOperationCount, WriteOperationCount, OtherOperationCount;
        public ulong ReadTransferCount, WriteTransferCount, OtherTransferCount;
    }
    [StructLayout(LayoutKind.Sequential)]
    public struct JOBOBJECT_BASIC_LIMIT_INFORMATION {
        public long PerProcessUserTimeLimit, PerJobUserTimeLimit;
        public uint LimitFlags;
        public UIntPtr MinimumWorkingSetSize, MaximumWorkingSetSize;
        public uint ActiveProcessLimit;
        public UIntPtr Affinity;
        public uint PriorityClass, SchedulingClass;
    }
    [StructLayout(LayoutKind.Sequential)]
    public struct JOBOBJECT_EXTENDED_LIMIT_INFORMATION {
        public JOBOBJECT_BASIC_LIMIT_INFORMATION BasicLimitInformation;
        public IO_COUNTERS IoInfo;
        public UIntPtr ProcessMemoryLimit, JobMemoryLimit, PeakProcessMemoryUsed, PeakJobMemoryUsed;
    }
    [StructLayout(LayoutKind.Sequential)]
    public struct JOBOBJECT_BASIC_ACCOUNTING_INFORMATION {
        public long TotalUserTime, TotalKernelTime, ThisPeriodTotalUserTime, ThisPeriodTotalKernelTime;
        public uint TotalPageFaultCount, TotalProcesses, ActiveProcesses, TotalTerminatedProcesses;
    }

    [DllImport("kernel32.dll", CharSet = CharSet.Unicode, SetLastError = true)]
    static extern IntPtr CreateJobObjectW(IntPtr lpJobAttributes, string lpName);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool SetInformationJobObject(IntPtr hJob, int JobObjectInfoClass, ref JOBOBJECT_EXTENDED_LIMIT_INFORMATION lpJobObjectInfo, uint cbJobObjectInfoLength);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool AssignProcessToJobObject(IntPtr hJob, IntPtr hProcess);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool IsProcessInJob(IntPtr ProcessHandle, IntPtr JobHandle, out bool Result);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool TerminateJobObject(IntPtr hJob, uint uExitCode);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool QueryInformationJobObject(IntPtr hJob, int JobObjectInfoClass, out JOBOBJECT_EXTENDED_LIMIT_INFORMATION lpJobObjectInfo, uint cbJobObjectInfoLength, out uint lpReturnLength);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool QueryInformationJobObject(IntPtr hJob, int JobObjectInfoClass, out JOBOBJECT_BASIC_ACCOUNTING_INFORMATION lpJobObjectInfo, uint cbJobObjectInfoLength, out uint lpReturnLength);

    [DllImport("kernel32.dll", CharSet = CharSet.Unicode, SetLastError = true)]
    static extern bool CreateProcessW(string lpApplicationName, string lpCommandLine, IntPtr lpProcessAttributes, IntPtr lpThreadAttributes, bool bInheritHandles, uint dwCreationFlags, IntPtr lpEnvironment, string lpCurrentDirectory, ref STARTUPINFO lpStartupInfo, out PROCESS_INFORMATION lpProcessInformation);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool CreatePipe(out IntPtr hReadPipe, out IntPtr hWritePipe, ref SECURITY_ATTRIBUTES lpPipeAttributes, uint nSize);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool SetHandleInformation(IntPtr hObject, uint dwMask, uint dwFlags);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern uint ResumeThread(IntPtr hThread);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern uint WaitForSingleObject(IntPtr hHandle, uint dwMilliseconds);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool GetExitCodeProcess(IntPtr hProcess, out uint lpExitCode);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool ReadFile(IntPtr hFile, byte[] lpBuffer, uint nNumberOfBytesToRead, out uint lpNumberOfBytesRead, IntPtr lpOverlapped);

    [DllImport("kernel32.dll", SetLastError = true)]
    static extern bool CloseHandle(IntPtr hObject);

    const uint CREATE_SUSPENDED = 0x00000004;
    const uint STARTF_USESTDHANDLES = 0x00000100;
    const uint HANDLE_FLAG_INHERIT = 0x00000001;
    const uint JOB_OBJECT_LIMIT_JOB_MEMORY = 0x00000200;
    const uint JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000;
    const uint JOB_OBJECT_LIMIT_BREAKAWAY_OK = 0x00000800;
    const uint JOB_OBJECT_LIMIT_SILENT_BREAKAWAY_OK = 0x00001000;
    const uint WAIT_TIMEOUT = 0x00000102;

    public static int Run(string workDir, string cmdLine, int timeoutSec, int maxJobMiB) {
        IntPtr job = CreateJobObjectW(IntPtr.Zero, null);
        if (job == IntPtr.Zero) throw new Exception("CreateJobObjectW failed: " + Marshal.GetLastWin32Error());

        ulong limitBytes = (ulong)maxJobMiB * 1024UL * 1024UL;
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION ext = new JOBOBJECT_EXTENDED_LIMIT_INFORMATION();
        ext.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_JOB_MEMORY;
        ext.JobMemoryLimit = (UIntPtr)limitBytes;
        if (!SetInformationJobObject(job, 9, ref ext, (uint)Marshal.SizeOf(typeof(JOBOBJECT_EXTENDED_LIMIT_INFORMATION)))) {
            int e = Marshal.GetLastWin32Error();
            CloseHandle(job);
            throw new Exception("SetInformationJobObject failed: " + e);
        }

        SECURITY_ATTRIBUTES sa = new SECURITY_ATTRIBUTES();
        sa.nLength = Marshal.SizeOf(typeof(SECURITY_ATTRIBUTES));
        sa.bInheritHandle = 1;

        IntPtr outRead, outWrite, errRead, errWrite;
        CreatePipe(out outRead, out outWrite, ref sa, 0);
        CreatePipe(out errRead, out errWrite, ref sa, 0);
        SetHandleInformation(outRead, HANDLE_FLAG_INHERIT, 0);
        SetHandleInformation(errRead, HANDLE_FLAG_INHERIT, 0);

        STARTUPINFO si = new STARTUPINFO();
        si.cb = (uint)Marshal.SizeOf(typeof(STARTUPINFO));
        si.dwFlags = STARTF_USESTDHANDLES;
        si.hStdInput = IntPtr.Zero;
        si.hStdOutput = outWrite;
        si.hStdError = errWrite;

        PROCESS_INFORMATION pi;
        if (!CreateProcessW(null, cmdLine, IntPtr.Zero, IntPtr.Zero, true, CREATE_SUSPENDED, IntPtr.Zero, workDir, ref si, out pi)) {
            int e = Marshal.GetLastWin32Error();
            CloseHandle(outRead); CloseHandle(outWrite); CloseHandle(errRead); CloseHandle(errWrite); CloseHandle(job);
            throw new Exception("CreateProcessW failed: " + e);
        }
        CloseHandle(outWrite);
        CloseHandle(errWrite);

        if (!AssignProcessToJobObject(job, pi.hProcess)) {
            int e = Marshal.GetLastWin32Error();
            TerminateJobObject(job, 137);
            CloseHandle(pi.hThread); CloseHandle(pi.hProcess); CloseHandle(outRead); CloseHandle(errRead); CloseHandle(job);
            throw new Exception("AssignProcessToJobObject failed: " + e);
        }

        // Pre-resume verification: confirm child is inside job, limits are active, and breakaway is disallowed.
        bool inJob = false;
        if (!IsProcessInJob(pi.hProcess, job, out inJob) || !inJob) {
            TerminateJobObject(job, 138);
            CloseHandle(pi.hThread); CloseHandle(pi.hProcess); CloseHandle(outRead); CloseHandle(errRead); CloseHandle(job);
            throw new Exception("Pre-resume IsProcessInJob check failed.");
        }
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION preInfo;
        uint preLen;
        if (!QueryInformationJobObject(job, 9, out preInfo, (uint)Marshal.SizeOf(typeof(JOBOBJECT_EXTENDED_LIMIT_INFORMATION)), out preLen)) {
            int e = Marshal.GetLastWin32Error();
            TerminateJobObject(job, 139);
            CloseHandle(pi.hThread); CloseHandle(pi.hProcess); CloseHandle(outRead); CloseHandle(errRead); CloseHandle(job);
            throw new Exception("Pre-resume QueryInformationJobObject failed: " + e);
        }
        uint flags = preInfo.BasicLimitInformation.LimitFlags;
        bool hasJobMem = (flags & JOB_OBJECT_LIMIT_JOB_MEMORY) != 0;
        bool hasKillClose = (flags & JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE) != 0;
        bool breakawayAllowed = (flags & (JOB_OBJECT_LIMIT_BREAKAWAY_OK | JOB_OBJECT_LIMIT_SILENT_BREAKAWAY_OK)) != 0;
        ulong effectiveLimitBytes = (ulong)preInfo.JobMemoryLimit;
        if (!hasJobMem || !hasKillClose || breakawayAllowed || effectiveLimitBytes != limitBytes) {
            TerminateJobObject(job, 140);
            CloseHandle(pi.hThread); CloseHandle(pi.hProcess); CloseHandle(outRead); CloseHandle(errRead); CloseHandle(job);
            throw new Exception(string.Format("Job limit mismatch: flags=0x{0:X}, limit={1}, expected={2}", flags, effectiveLimitBytes, limitBytes));
        }

        var outSb = new StringBuilder();
        var errSb = new StringBuilder();
        var tOut = new Thread(() => {
            byte[] buf = new byte[4096];
            uint n;
            while (ReadFile(outRead, buf, (uint)buf.Length, out n, IntPtr.Zero) && n > 0) {
                outSb.Append(Encoding.UTF8.GetString(buf, 0, (int)n));
            }
        });
        var tErr = new Thread(() => {
            byte[] buf = new byte[4096];
            uint n;
            while (ReadFile(errRead, buf, (uint)buf.Length, out n, IntPtr.Zero) && n > 0) {
                errSb.Append(Encoding.UTF8.GetString(buf, 0, (int)n));
            }
        });
        tOut.Start();
        tErr.Start();

        var sw = Stopwatch.StartNew();
        ResumeThread(pi.hThread);
        uint waitRes = WaitForSingleObject(pi.hProcess, (uint)(timeoutSec * 1000));
        bool timedOut = (waitRes == WAIT_TIMEOUT);
        if (timedOut) {
            TerminateJobObject(job, 124);
            WaitForSingleObject(pi.hProcess, 5000);
        }
        sw.Stop();

        uint exitCode = 124;
        if (!timedOut) {
            GetExitCodeProcess(pi.hProcess, out exitCode);
        }

        // Ensure entire job tree is stopped if any descendant lingered.
        JOBOBJECT_BASIC_ACCOUNTING_INFORMATION acctBefore;
        uint acctLen;
        bool okAcct = QueryInformationJobObject(job, 1, out acctBefore, (uint)Marshal.SizeOf(typeof(JOBOBJECT_BASIC_ACCOUNTING_INFORMATION)), out acctLen);
        if (okAcct && acctBefore.ActiveProcesses > 0) {
            TerminateJobObject(job, timedOut ? 124U : exitCode);
            Thread.Sleep(50);
        }

        JOBOBJECT_EXTENDED_LIMIT_INFORMATION qinfo;
        uint retLen;
        bool ok = QueryInformationJobObject(job, 9, out qinfo, (uint)Marshal.SizeOf(typeof(JOBOBJECT_EXTENDED_LIMIT_INFORMATION)), out retLen);
        JOBOBJECT_BASIC_ACCOUNTING_INFORMATION acctAfter;
        bool okAcctAfter = QueryInformationJobObject(job, 1, out acctAfter, (uint)Marshal.SizeOf(typeof(JOBOBJECT_BASIC_ACCOUNTING_INFORMATION)), out acctLen);

        tOut.Join(2000);
        tErr.Join(2000);

        CloseHandle(pi.hThread);
        CloseHandle(pi.hProcess);
        CloseHandle(outRead);
        CloseHandle(errRead);
        CloseHandle(job);

        double peakProcCommitMiB = ok ? (double)qinfo.PeakProcessMemoryUsed / (1024.0 * 1024.0) : -1.0;
        double peakJobCommitMiB = ok ? (double)qinfo.PeakJobMemoryUsed / (1024.0 * 1024.0) : -1.0;
        Console.WriteLine("JobEnforced=True InJobPreResume={0} BreakawayAllowed={1} JobCommitLimitMiB={2:F2} TimeoutCapSec={3} TotalProcs={4} ActiveProcsAfter={5}",
            inJob, breakawayAllowed, (double)effectiveLimitBytes / (1024.0 * 1024.0), timeoutSec,
            okAcctAfter ? acctAfter.TotalProcesses : 0, okAcctAfter ? acctAfter.ActiveProcesses : 0);
        Console.WriteLine("Exit={0} TimedOut={1} TimeSec={2:F3} PeakProcCommitMiB={3:F2} PeakJobCommitMiB={4:F2}",
            exitCode, timedOut, sw.Elapsed.TotalSeconds, peakProcCommitMiB, peakJobCommitMiB);
        if (outSb.Length > 0) {
            Console.WriteLine("--- STDOUT ---");
            Console.Write(outSb.ToString());
            if (!outSb.ToString().EndsWith("\n")) Console.WriteLine();
        }
        if (errSb.Length > 0) {
            Console.WriteLine("--- STDERR ---");
            Console.Write(errSb.ToString());
            if (!errSb.ToString().EndsWith("\n")) Console.WriteLine();
        }
        return (int)exitCode;
    }
}
'@

if (-not ("HardJobRunner" -as [type])) {
    Add-Type -TypeDefinition $code
}
$rc = [HardJobRunner]::Run($WorkDir, $CmdLine, $TimeoutSec, $MaxJobMiB)
exit $rc
