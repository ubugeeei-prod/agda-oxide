# Fetch package indexes for the Website browser install

Playwright 1.65.2 uses `apt-get update` before installing the system
dependencies for Chromium and WebKit. Ubuntu runners also configure APT to
fetch package-description translations, AppStream components, and
command-not-found catalogs. Those catalogs support package discovery. The
noninteractive browser install uses the signed binary package indexes.

Install a temporary APT configuration for the Playwright step that skips
these three optional index types. Let Playwright run its original
`install --with-deps chromium webkit` command, and remove the configuration
when that command succeeds or fails. APT still updates its signed package
indexes and verifies its package downloads. The browser versions and the
Website test command come from the existing lockfile and workflow.
[Playwright 1.65.2 Linux installer](https://github.com/microsoft/playwright/blob/v1.65.2/packages/playwright-core/src/server/registry/dependencies.ts)
and [APT optional index targets](https://github.com/Debian/apt/blob/2.7.14/doc/acquire-additional-files.md).

## Evidence

The Website jobs for `fc541fb85` and `81426c556` both hit the pinned
browser cache. Each requested the same 244 Ubuntu package versions with
238 MB of archives. Their signed repositories advertised about 14.4 MB of
translation, AppStream, and command-not-found index files. The index refreshes
took 58 s and 28 s. Archive transfers took 105 s and 198 s.

Compare fresh Ubuntu 24.04 arm64 containers with the distribution's Apt,
AppStream, and command-not-found configuration. Time `apt-get update` with
default English metadata and with the Playwright step's index scope, in the
order shown. Every run produced the same SHA-256 hashes for all 15 binary
package indexes.

| Index scope | Downloaded (MB) | Elapsed (s) | User (s) | System (s) |
| --- | ---: | ---: | ---: | ---: |
| Default | 57.0 | 12.28 | 0.02 | 0.02 |
| Package indexes | 37.3 | 10.57 | 0.02 | 0.03 |
| Package indexes | 37.3 | 8.68 | 0.02 | 0.02 |
| Default | 57.0 | 16.60 | 0.02 | 0.03 |

Two Playwright 1.65.2 `install-deps chromium webkit` runs finished with
identical sets of 473 installed package versions. These containers started
with translations disabled. APT downloaded 44.9 MB of indexes and 214 MB
of archives in the default run, then 37.3 MB of indexes and 214 MB of
archives with the scoped settings. The full installs took 163.35 s and
178.47 s, including archive transfers of 117 s and 123 s. The measured time
improvement applies to refreshing indexes. Download and installation time
still dominate a fresh runner.

In Noble, the workflow step passed the original arguments to the installer
and removed its temporary configuration after both success and an injected
failure. The failure propagated the installer's original exit status.

An Ubuntu APT caching proxy returned HTTP 503 on the cold run and again
after reconnecting with retries. The index change uses APT directly through
the existing runner repositories.
