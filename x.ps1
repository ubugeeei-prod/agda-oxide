[CmdletBinding(PositionalBinding = $false)]
param(
    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]] $TaskArguments
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandArgumentPassing = 'Standard'
$NativeTask = Join-Path $PSScriptRoot '_build/default/.x/x.exe'
$TaskSource = Join-Path $PSScriptRoot '.x/x.ml'
# Clean through the bootstrap so the running executable sits outside _build.
$Cleaning = ($TaskArguments -join ' ') -cmatch '^(--system |--plan |--output (rich|compact) |--color (auto|always|never) )*clean$'

Push-Location -LiteralPath $PSScriptRoot
try {
    if ((-not $Cleaning) -and (Test-Path -LiteralPath $NativeTask -PathType Leaf) -and
        (-not (Test-Path -LiteralPath $TaskSource -PathType Leaf) -or
         (Get-Item -LiteralPath $NativeTask).LastWriteTimeUtc -ge
         (Get-Item -LiteralPath $TaskSource).LastWriteTimeUtc)) {
        & $NativeTask @TaskArguments
    } elseif (Get-Command nix -CommandType Application -ErrorAction SilentlyContinue) {
        & nix run '.#x' -- @TaskArguments
    } elseif (Get-Command ocaml -CommandType Application -ErrorAction SilentlyContinue) {
        & ocaml -I '+unix' unix.cma .x/x.ml --system @TaskArguments
    } elseif (Get-Command opam -CommandType Application -ErrorAction SilentlyContinue) {
        & opam exec -- ocaml -I '+unix' unix.cma .x/x.ml --system @TaskArguments
    } else {
        [Console]::Error.WriteLine('x: install Nix or OCaml and opam to bootstrap development tasks.')
        exit 1
    }
    exit $LASTEXITCODE
} finally {
    Pop-Location
}
