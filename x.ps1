[CmdletBinding(PositionalBinding = $false)]
param(
    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]] $TaskArguments
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandArgumentPassing = 'Standard'
$NativeTask = Join-Path $PSScriptRoot '_build/default/.x/x.exe'
$TaskSources = @('.x/x.ml', '.x/dev_environment.ml', '.x/test_run.ml')
# Clean through the bootstrap so the running executable sits outside _build.
$Cleaning = ($TaskArguments -join ' ') -cmatch '^(--system |--plan |--output (rich|compact) |--color (auto|always|never) )*clean$'

Push-Location -LiteralPath $PSScriptRoot
try {
    if ((-not $Cleaning) -and (Test-Path -LiteralPath $NativeTask -PathType Leaf) -and
        -not (Get-Item -LiteralPath $TaskSources -ErrorAction SilentlyContinue |
              Where-Object { $_.LastWriteTimeUtc -gt (Get-Item -LiteralPath $NativeTask).LastWriteTimeUtc })) {
        & $NativeTask @TaskArguments
    } elseif (Get-Command nix -CommandType Application -ErrorAction SilentlyContinue) {
        & nix run '.#x' -- @TaskArguments
    } elseif (Get-Command ocaml -CommandType Application -ErrorAction SilentlyContinue) {
        & ocaml -I '+unix' unix.cma .x/bootstrap.ocaml --system @TaskArguments
    } elseif (Get-Command opam -CommandType Application -ErrorAction SilentlyContinue) {
        & opam exec -- ocaml -I '+unix' unix.cma .x/bootstrap.ocaml --system @TaskArguments
    } else {
        [Console]::Error.WriteLine('x: install Nix or OCaml and opam to bootstrap development tasks.')
        exit 1
    }
    exit $LASTEXITCODE
} finally {
    Pop-Location
}
