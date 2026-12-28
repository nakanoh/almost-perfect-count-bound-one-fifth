# Verification record

The proof and specification use the same pinned Lean toolchain. All
checks were local. The project has no dependency on a running service.

| Check | Coverage | Evidence |
| --- | --- | --- |
| Source digests and Python replay | Five original files, identical replay log, 34 rejections | [Digests](logs/input.log) and [replay](logs/replay.log) |
| Layout and prohibited tokens | 18 regular modules, 100 lines and 3344 bytes in the independent template | [Layout](logs/layout.log) |
| Warning-free default build | All proof modules and the audit | [Build](logs/build.log) |
| Template build | 11 independent statements, one allowed placeholder apiece | [Template](logs/challenge.log) |
| Kernel replay | All project modules including the template and audit | [Replay](logs/leanchecker.log) |
| Transitive dependencies | All 38 public theorems, including the three decoded certificate checks | [Dependencies](logs/dependencies.log) |
| Lake Comparator | Both modules built and exported by Lake, 11 statements checked, default Lean kernel | [Comparison](logs/comparator.log) |

## Trust and scope

The permitted dependencies are `propext`, `Classical.choice` and
`Quot.sound`. The solution has no import of the template. The replay of
the template only checks its structural validity. Its placeholders are
never used as proofs. Comparator checks the solution against those
statements and enforces the permitted dependency list.

The dependency report comes from [Audit.lean](Audit.lean). The Python
checker independently enumerates public theorem declarations in the proof
sources and fails if the report omits any. The certificate tests are
audited separately from the 11 mathematical statements in the comparison.
In particular [Almost/Certificate.lean](Almost/Certificate.lean) imports
the arithmetic results for testing. The asymptotic theorem uses none of
the certificate tests.

## Local sandbox

Lake and its bundled exporter, comparator and Lean kernel were unmodified.
The operating environment denied the routing socket used by the system
Bubblewrap to bring up loopback in a new network namespace. The successful
local comparison used Lake's `COMPARATOR_BWRAP` setting with a local
Bubblewrap 0.12.0 build. Its network initialization checks that loopback is
down and leaves it down. It aborts if the check fails or loopback is up.
The new network namespace and Lake's other isolation options were preserved.
No sandbox-disable option or precomputed export was used for the reported run.
This documents a local comparison under a different loopback setting from
the standard Bubblewrap binary. The release contains no sandbox executable,
environment override or changes to the user's system.

[Environment](logs/environment.txt) records the Lean and Lake versions,
Mathlib commit, local sandbox version and binary SHA-256 digest, followed
by the network interface probe inside a fresh namespace. The normal
reproduction script calls `lake comparator` and leaves the default Linux
sandbox in place.

## Source correspondence

* The pinned upstream file has SHA-256 `f5255ff631a30c193dcc729ff464871bd77b931db0f6d9a6fe931febc3205719`.
* The supplied Batch 13B archive has SHA-256 `3637635483f611b99468cd4975b5b56bbc644b254884e9d20578b074c2d9c423`.
* The five relevant originals have individual hashes in [audit/source.SHA256SUMS](audit/source.SHA256SUMS).
* The release manifest covers every regular file except the manifest itself.
  Run `sha256sum --strict --check SHA256SUMS` from the extracted project root.
