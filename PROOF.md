# Guide to the Lean proof

## The scale

Let $X$ be a positive integer and let $N=\lceil X^{1/20}\rceil$.
Then $X\le N^{20}$ and $N^4\le16 X^{1/5}$. For a fixed
$\varepsilon>0$ put $\delta=\varepsilon/4$.
For sufficiently large $X$, one positive integer $D\le X^\delta$
bounds both of the following quantities uniformly.

* The number of divisors of each $m\le X^2$.
* The number of positive $e\le X$ with any one prescribed radical $r\le X$.
  The radical is the product of the distinct prime divisors.

[Support.lean](Almost/Support.lean) establishes both estimates. For a positive
integer $k$, if $p\ge2^k$ then $(t+1)^k\le p^t$. For smaller primes the
same bound holds with a factor $k^k$, by writing $t=kq+s$ with $s<k$.
Multiplication gives $\tau(m)^k\le(k^k)^{2^k}m$.
For fixed radical $r$, write $e=a^k b$ by reducing the prime exponents
modulo $k$. Then $a^k\le X$ and $b$ divides $r^k$. Apply the divisor
estimate with exponent $k^2$ to $r^k$. The resulting number of pairs,
raised to the power $k$, is at most $X^3$ once $X$ exceeds the fixed
constants. Choose $k>3/\delta$. This gives the two uniform estimates
without any analytic number theory assumptions.

## Selecting prime powers

[Shape.lean](Almost/Shape.lean) shows that every odd prime has even
valuation, since otherwise its geometric sum is even. Thus $n=2^j b^2$
for odd $b$. Absorb the square part of $2^j$ into the square to get
$n=d a^2$ with $d\in\{1,2\}$. This combines all powers of two into two
counting problems. The input argument instead fixes the whole power of two.

[Select.lean](Almost/Select.lean) visits the distinct primes of $a$ in
decreasing order. The budget for the radical of the selected odd part is
$T=8DN^4$. Select the full prime power if the new radical fits the budget
and always include the full power of two. Write $a=ef$ with $e$ selected.
Then $\gcd(e,f)=1$, $f$ is odd and $\operatorname{rad}(e)\le2T$.

If some prime is skipped, let $p$ be the smallest skipped prime. Write
$a=uv$ with $u$ the full part below $p$, and let $R$ be the product of
the selected primes above $p$. The invariant gives $pR>T$, $Ru\le e$,
and either $R=1$ or $R>p$.

## Why the small case has at most two choices

Set $Y=du^2$, $V=v^2$, $S=\sigma(Y)$ and $W=\sigma(V)-V$.
Every proper divisor of $V$ is at most $V/p$, so $Wp\le DV$.
Multiplicativity gives

$$
1+S(W+V)=2YV.
$$

Thus $S<2Y$, and the integral gap is at least one. In particular
$V\le1+SW$. Since $V\ge2$, this implies $V\le2SW$ and hence $p\le4DY$.
This is [Defect.lean](Almost/Defect.lean). The divisor estimate absorbs the
loss in place of the logarithm in the supplied note.

If $R>p$, then $R^2> T$ and $R\ge N^2$. Consequently

$$
8DN^6\le pR^2\le4Ddu^2 R^2\le8De^2.
$$

If $R=1$, then $p>T$ forces $Y>N^4$. Unless $v=p$, we have $v\ge p^2$
and $Yv^2>N^{20}$, which is impossible.
[Dichotomy.lean](Almost/Dichotomy.lean) therefore shows that $e<N^3$
implies $f=1$ or $f$ is prime.

For a prime $f$, put $Z=de^2$ and $M=\sigma(Z)$. We must have

$$
1+M(1+f+f^2)=2Zf^2.
$$

Dividing the left side by $f^2$ gives a strictly decreasing function for
positive $f$. [Fibers.lean](Almost/Fibers.lean) compares two candidates
by cross multiplication. This leaves at most one prime and the possible
value 1, for a contribution at most $2N^3$ for each $d$.

## The large case

For $e\ge N^3$, use $2Zf^2\equiv1\pmod M$. The modulus is odd and
$e^2\le M\le X^2$. For a fixed root $z$, each root $x$ determines
$g=\gcd(M,x+z)$. The difference of squares gives $x\equiv z$ modulo
$M/g$ and $x\equiv-z$ modulo $g$. The factors $g$ and $M/g$ are coprime,
since a common divisor divides $2z$ and $M$. The divisor $g$ therefore
determines the residue class. Its prime support also determines $g$,
which proves the sharper $2^{\omega(M)}$ bound in
[UnitRoots.lean](Almost/UnitRoots.lean). For the main count it suffices to
use $\tau(M)\le D$ in [Residue.lean](Almost/Residue.lean).

Because $ef\le N^{10}$, the number of choices for each selected $e$ is at
most $D(1+\lfloor N^{10}/e^3\rfloor)$. There are at most $2TD$ eligible
values of $e$. The cubic terms sum to at most $2N^4$ by the integer
telescoping estimate in [Tail.lean](Almost/Tail.lean), starting at $N^3$.

## The total

[Count.lean](Almost/Count.lean) covers the solutions by finite unions and
adds the upper estimates for both values of $d$.
[Scale.lean](Almost/Scale.lean) then gives

$$
A(X)\le2\bigl(2N^3+D(2TD+2N^4)\bigr)
\le40D^3N^4\le640X^{1/5+3\delta}\le X^{1/5+\varepsilon}.
$$

The last step holds once $X^\delta\ge640$. The real-cutoff version follows
from the natural-cutoff theorem by taking the floor.

## Independent finite evidence

[Finite.lean](Almost/Finite.lean) uses $n=2^j b^2$ with $b$ odd. For
$S=\sigma(b^2)$ the equation forces $2(S-b^2)$ to divide $S-1$.
For $n\le200000$, $b\le447$. The kernel rules out all 223 odd candidates
from 3 through 447 by this divisibility condition. A proved prime-power
evaluator computes $S$ and falls back to the defining sum if necessary.
The remaining value $b=1$ gives exactly the 18 listed powers of two.

[Statistics.lean](Almost/Statistics.lean) reconstructs the rows of the
independent check. The admissible parts, eligible moduli, root total and
eligible prime tests are respectively 334, 72, 195 and 581. The identities
checked on those rows are proved for general parameters. The complete
residue count uses equality modulo $M$, including the case $M=1$.

[Certificate.lean](Almost/Certificate.lean) models the decoded seven fields
in fixed schema order. Its 27 changed leaves and seven deleted fields
produce 34 distinct payloads, all different from the reconstructed one.
The original Python programs handle JSON parsing, duplicate keys and the
independent divisor sieve. Their output is compared byte for byte with the
supplied log.
