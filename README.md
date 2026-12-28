# Almost perfect integers and the one-fifth upper exponent

Let $A(X)$ count the positive integers $n$ through $X$ for which $1+\sigma(n)=2n$.
The main theorem proves that **for every real $\varepsilon>0$ there is a cutoff
$X_0$ such that for every $X\ge X_0$**

$$
A(X)\le X^{1/5+\varepsilon}.
$$

This is the upper bound usually written $A(X)\le X^{1/5+o(1)}$.
The proof includes even integers and every power of two. It uses no
external mathematical hypotheses. It leaves open whether any almost
perfect integer outside the powers of two exists.

The namespace and predicate agree with
[Formal Conjectures at d3dbc6f](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean).
The project imports Mathlib directly. The input [audit note](audit/almost_perfect/proof.md)
gives the prior exponent of $1/4$ and its references. The Lean argument
establishes its own bound independently of that comparison. Taking
$\varepsilon=1/40$ gives $9/40<1/4$, hence an eventual strict fourth-root bound.

## Reading the proof

[Challenge.lean](Challenge.lean) is an independent specification with 11
public theorem statements. [Solution.lean](Solution.lean) imports the
proofs and exposes the asymptotic results. All names in the table belong
to the namespace `AlmostPerfectNumbers`.

| Declaration | What it establishes |
| --- | --- |
| `count_one_fifth` | The upper estimate for natural cutoffs |
| `count_one_fifth_real` | The estimate for real cutoffs using the natural floor |
| `count_lt_quarter` | A strict fourth-root comparison for all sufficiently large real cutoffs |
| `ap_odd_part`, `ap_pow_two` | The odd part is a square, and every power of two qualifies |
| `ap_finite_list` | Exactly the 18 certificate values through 200000 |
| `sigma_odd_part`, `last_prime_identity` | Divisor-sum parity, multiplicativity and the integer polynomial identity |
| `unit_roots` | At most $2^{\omega(M)}$ roots in a complete system for odd $M$, including $M=1$ |
| `exponent_identities`, `audit_statistics` | The rational calculations and the four certificate counters |

The definition of `count` filters the closed interval from 1 to the cutoff.
Zero also fails the defining equation. The unbounded estimate does not
use the finite computation. The [proof guide](PROOF.md) explains the
integer estimates used in place of some analytic steps in the input note.

## Reproduction

Use Linux, Lean 4.36.0, Python 3.11 or later, GNU coreutils, Git, Bash and
Bubblewrap. Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
With the toolchain selected by `lean-toolchain`, run the following from
the project root. The cache command fetches the transitive dependencies
of the imported modules.

```bash
mapfile -t deps < <(awk '$1=="import" && $2~/^Mathlib\./ {print $2}
  $1=="public" && $2=="import" && $3~/^Mathlib\./ {print $3}' Almost/*.lean *.lean | sort -u)
lake exe cache get "${deps[@]}"
bash scripts/verify.sh
```

The default `lake --wfail build` builds the proof modules, solution and
dependency audit. The independent template is built separately with
`lake build Challenge`. Its 11 placeholder warnings are expected. The
script checks file hashes, replays the Python evidence, runs the kernel
replay for every project module, verifies the dependency report for
each of the 38 public theorems and calls `lake comparator` directly.
The comparison uses the four fields of [comparator.json](comparator.json).
It builds and exports both sides. No precomputed exports are required.

The release environment restricted network setup inside new namespaces.
The [verification record](VERIFICATION.md) documents the local Bubblewrap
profile and the logs. On a normal Linux host the script uses the installed
Bubblewrap with Lake's defaults.

## Provenance and license

The five unmodified input files are in [audit/almost_perfect](audit/almost_perfect/).
Their digests are copied from the supplied archive into [audit/source.SHA256SUMS](audit/source.SHA256SUMS).
The Lean proofs check the mathematical content directly. The Python tests
also exercise certificate parsing and rejection of altered data.

The project is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE)
for attribution. This package contains local verification evidence and makes
no claim of registry acceptance or independent review.
