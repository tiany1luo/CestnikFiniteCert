# PowerShell 7, Windows; no authenticated sources or previous project artifacts.
param(
  [Parameter(Mandatory=$true)][string]$Scratch,
  [Parameter(Mandatory=$true)][string]$LeanExe,
  [Parameter(Mandatory=$true)][string]$PythonExe,
  [switch]$InspectOnly
)
$ErrorActionPreference='Stop'
[Console]::OutputEncoding=[Text.UTF8Encoding]::new($false)
$utf=[Text.UTF8Encoding]::new($false)
$sw=[Diagnostics.Stopwatch]::StartNew()
$begin=[datetime]::UtcNow
$cut=$begin.AddMinutes(220)
$source=(Resolve-Path -LiteralPath (Split-Path -Parent $PSScriptRoot)).Path
$w=[IO.Path]::GetFullPath($Scratch)
if(!$IsWindows){throw 'Windows and PowerShell 7 are required for Win32 Job enforcement'}
if($w.StartsWith($source+[IO.Path]::DirectorySeparatorChar,[StringComparison]::OrdinalIgnoreCase) -or (Test-Path -LiteralPath $w)){throw 'Scratch must be a new directory outside the package'}
$lean=(Resolve-Path -LiteralPath $LeanExe).Path
$py=(Resolve-Path -LiteralPath $PythonExe).Path
$job=Join-Path $PSScriptRoot 'JobRunner.ps1'
function Sha($p){(Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash.ToLowerInvariant()}
function Save($p,$s){[IO.File]::WriteAllText($p,$s,$utf)}
if((Sha $job) -cne 'ab43a8095346bb771b6185ea815743f83d636b3fe8dddc449b47fc2dbb8e91d6'){throw 'Wrong JobRunner'}
if((Get-Item $lean).Name -cne 'lean.exe' -or (Get-Item $py).Extension -cne '.exe'){throw 'Pass the real installed lean.exe and python.exe explicitly'}
if(Get-Process -Name lean,lake -ErrorAction SilentlyContinue){throw 'Lean slot occupied'}
foreach($app in @('.git','build','.lake')){if(Test-Path -LiteralPath (Join-Path $source $app)){throw 'Package source is not clean'}}
$files=Get-ChildItem -LiteralPath $source -Force -Recurse
if($files|Where-Object {$_.Extension -in @('.olean','.ilean') -or ($_.Attributes -band [IO.FileAttributes]::ReparsePoint)}){throw 'Unexpected binary or link in package'}
if($InspectOnly){Write-Host 'Empty scratch and clean package layout confirmed; no kernels started.';exit 0}
New-Item -ItemType Directory -Path $w | Out-Null
$pkg=Join-Path $w 'release'
New-Item -ItemType Directory -Path $pkg | Out-Null
foreach($f in Get-ChildItem -LiteralPath $source -Force){Copy-Item -LiteralPath $f.FullName -Recurse -Destination $pkg}
$stored=@(Get-ChildItem -LiteralPath $pkg -Recurse -Force -File)
foreach($f in @('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_GITHASH','LEAN_CC','LAKE_HOME','PYTHONPATH','PYTHONHOME','VIRTUAL_ENV','GIT_ASKPASS','GH_TOKEN','GITHUB_TOKEN','GIT_CONFIG_COUNT','SSH_AUTH_SOCK')){[Environment]::SetEnvironmentVariable($f,$null,'Process')}
$env:GIT_TERMINAL_PROMPT='0'
$env:GIT_CONFIG_NOSYSTEM='1'
$env:GIT_CONFIG_GLOBAL='NUL'
$env:PYTHONNOUSERSITE='1'
$src=Join-Path $pkg 'build\src'
$lib=Join-Path $pkg 'build\lean'
$logs=Join-Path $w 'logs'
$null=New-Item -ItemType Directory -Path $logs,$lib
$env:LEAN_PATH=$lib
$manifest=Get-Content -LiteralPath "$pkg\manifests\SOURCE_HASHES.json" -Raw -Encoding utf8|ConvertFrom-Json
if($manifest.modules.Count -ne 1225){throw 'Unexpected DAG size'}
$modNames=@($manifest.modules|ForEach-Object{$_.module})
if(($modNames|Select-Object -Unique).Count -ne 1225){throw 'Duplicate module'}
$start=[ordered]@{authorizationUtc=$begin.ToString('o');runUtc=[datetime]::UtcNow.ToString('o');cutoffUtc=$cut.ToString('o');leanSHA256=(Sha $lean);runnerSHA256=(Sha $job);releaseFiles=$stored.Count;initialProjectOleanns=0;isolatedLeanPath='release/build/lean';jobCapSec=89;jobCapMiB=4096;cumulativeCapSec=11700}
Save "$w\RUN.json" (ConvertTo-Json -InputObject $start)
function Run($name,$work,$command,$sec,$mib,$hash){
  if($sw.Elapsed.TotalSeconds+$sec+15 -gt 11700 -or [datetime]::UtcNow.AddSeconds($sec+15) -ge $cut){throw "Budget stop before $name"}
  if(Get-Process -Name lean,lake -ErrorAction SilentlyContinue){throw "Lean slot occupied before $name"}
  $file=Join-Path $logs "$name.log"
  if(Test-Path -LiteralPath $file){throw "Ledger already present: $name"}
  $tick=[Diagnostics.Stopwatch]::StartNew()
  & pwsh -NoProfile -File $job -TimeoutSec $sec -MaxJobMiB $mib -WorkDir $work -CmdLine $command > $file
  $rc=$LASTEXITCODE
  $wall=$tick.Elapsed.TotalSeconds.ToString('F4',[Globalization.CultureInfo]::InvariantCulture)
  Add-Content -LiteralPath $file -Encoding utf8 -Value "LedgerWallSec=$wall SourceSHA256=$hash"
  $s=[IO.File]::ReadAllText($file)
  if($rc -ne 0 -or $s -notmatch 'JobEnforced=True InJobPreResume=True BreakawayAllowed=False' -or $s -notmatch 'Exit=0 TimedOut=False' -or $s -notmatch 'ActiveProcsAfter=0') {Write-Host ($s -split '\r?\n'|Select-Object -First 65|Out-String);throw "Job failed: $name ($rc)"}
  if($mib -eq 4096){
    if($s -match 'sorryAx|ofReduceBool|trustCompiler|declaration uses .sorry.'){throw "Unsound artifact $name"}
    foreach($m in [regex]::Matches($s,'depends on axioms:\s*\[([^\]]*)\]')){foreach($x in ($m.Groups[1].Value -split ',\s*')){if($x -and $x -cnotin @('propext','Classical.choice','Quot.sound')){throw "Unexpected axiom $x in $name"}}}
  }
  return $s
}
$version=Run 'meta-bridge-version' $pkg ('"'+$lean+'" --version') 15 1024 (Sha $lean)
if($version -notmatch 'version 4\.37\.0-rc2'){throw 'Incorrect Lean version'}
$pycmd='"'+$py+'" -I -B '
Write-Host 'Clean standalone package copied; private Git access is not required'
$test=Run 'meta-offline-tests' $pkg ($pycmd+'tests\test_suite.py') 59 1024 (Sha "$pkg\tests\test_suite.py")
Write-Host ($test -split '\r?\n'|Select-Object -Last 17|Out-String)
$gen=Run 'meta-generate' $pkg ($pycmd+'scripts\generate.py --stdout-jsonl --with-tests') 59 1024 (Sha "$pkg\scripts\generate.py")
$count=0
$data=Join-Path $pkg 'build\data'
$null=New-Item -ItemType Directory -Path $src,$data
foreach($line in ($gen -split '\r?\n')){
  if(!$line.StartsWith('{')){continue}
  $rec=$line|ConvertFrom-Json
  if($rec.relpath -cnotmatch '^(?:src/[A-Za-z][A-Za-z0-9_]*\.lean|data/cand47_S3\.8M_9of9\.json)$'){throw "Unsafe generated path"}
  $target=Join-Path "$pkg\build" $rec.relpath
  if(Test-Path -LiteralPath $target){throw 'Duplicate generated file'}
  Save $target $rec.content
  $count++
}
$datap=Join-Path $data 'cand47_S3.8M_9of9.json'
if($count -ne 1228 -or (Sha $datap) -cne '649defe22336d6689302a0df690f7c95b943d3153c75d2c82c7c7c05f6c48a49'){throw "Bad generated data $count"}
$axiomNames=@('F37CloseAudit.throughTen37','F37CloseAudit.throughFixedEndpoint')
$first="'F37CloseAudit.throughTen37' depends on axioms: [propext, Classical.choice, Quot.sound]"
$second="'F37CloseAudit.throughFixedEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]"
$ledger=Join-Path $w 'BUILT.jsonl'
Write-Host "Generated $count artifacts; starting cold acceptance from an empty proof library"
$i=0
foreach($entry in $manifest.modules){
  $i++
  $n=$entry.module
  if($n -cnotmatch '^[A-Za-z][A-Za-z0-9_]+$'){throw "Invalid module name"}
  $sh=Sha "$src\$n.lean"
  if($sh -cne $entry.sha256){throw "Source identity mismatch: $n"}
  $obj="$lib\$n.olean"
  if(Test-Path -LiteralPath $obj){throw "Unexpected old object $n"}
  $tag=('m{0:D4}-{1}' -f $i,$n)
  $out=Run $tag $src ('"'+$lean+'" -j 1 -s 32768 -o "'+$obj+'" '+$n+'.lean') 89 4096 $sh
  if(!(Test-Path -LiteralPath $obj)){throw "Missing compiled artifact $n"}
  $a=[ordered]@{index=$i;module=$n;srcSHA256=$sh;objSHA256=(Sha $obj);log="$tag.log";logSHA256=(Sha "$logs\$tag.log")}
  Add-Content -LiteralPath $ledger -Encoding utf8 -Value (ConvertTo-Json -InputObject $a -Compress)
  if($i%25 -eq 0 -or $n -match '^(Cand47SeedClose|F37GeomMaster|F37GeomAnchors|F37GeomAll|F37CloseAudit)$'){Write-Host ("[$i/1225] $n; elapsed "+$sw.Elapsed)}
  if($n -eq 'F37CloseAudit' -and (!$out.Contains($first) -or !$out.Contains($second))){throw 'Final audit declarations not confirmed'}
}
foreach($n in @('PilotTests','SeedBatchRejectTests')){
  $null=Run "test-$n" $src ('"'+$lean+'" -j 1 -s 32768 '+$n+'.lean') 89 4096 (Sha "$src\$n.lean")
  Write-Host "TEST_OK $n"
}
$probe=@'
import F37CloseAudit
example : ∀ n : Nat, n ≤ (10 : Nat)^37 → ∃ v, Mr002FormalF1.OptionMirror.a n = some v := F37CloseAudit.throughTen37
example : ∀ n : Nat, n ≤ 366242872985157909402876744417033315273 → ∃ v, Mr002FormalF1.OptionMirror.a n = some v := F37CloseAudit.throughFixedEndpoint
#print axioms F37CloseAudit.throughTen37
#print axioms F37CloseAudit.throughFixedEndpoint
'@
Save "$src\DotReleaseAudit.lean" $probe
$audit=Run 'result-exact-axioms' $src ('"'+$lean+'" -j 1 -s 32768 DotReleaseAudit.lean') 89 4096 (Sha "$src\DotReleaseAudit.lean")
if(!$audit.Contains($first) -or !$audit.Contains($second)){throw 'Exact theorem audit not found'}
Save "$w\DONE.json" (ConvertTo-Json -InputObject ([ordered]@{finishedUtc=[datetime]::UtcNow.ToString('o');compiled=$i;scriptElapsedSec=$sw.Elapsed.TotalSeconds;theorems=$axiomNames;tests=@('PilotTests','SeedBatchRejectTests')}))
Write-Host $audit
