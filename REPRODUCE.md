# Standalone Windows reproduction (PowerShell 7)

Use a clean unpacked copy of this source package. Pass the installed, actual Lean 4.37.0-rc2 executable (do not pass an elan shim), a locally installed Python ≥3.10 executable, and a fresh scratch directory outside the package. No private Git checkout or authentication is required.

```powershell
pwsh -NoProfile -File scripts/verify_bounded.ps1 -Scratch <new-directory> -LeanExe <lean.exe> -PythonExe <python.exe>
```

This runner creates an empty project library, does not inherit project LEAN_PATH, verifies source hashes, compiles one Lean job at a time, and separately tests both exact statements and their axioms. It uses the bundled source-only JobRunner with a before-resume resource check. Both rejection test files are checked. It leaves an append-only record and does not delete old scratch directories. No cache from an earlier run is silently resumed. Windows is the reference platform for the Part C replay; the POSIX verifier is not a tested cross-platform equivalent.

## POSIX alternative (not exercised in the Windows replay)

Use the same installed Lean toolchain and Python ≥3.10. Run `python scripts/verify.py --clean --with-reject-tests --direct-lean` from a fresh copy with no `build` or `.lake`. The POSIX helper has per-job limits; if running under an overall time budget, enforce the cumulative limit separately. Do not interpret a dry run as kernel checking.
