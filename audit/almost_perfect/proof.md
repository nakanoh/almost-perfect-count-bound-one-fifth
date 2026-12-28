# Almost perfect integers, including the even case

The [pinned question](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean) asks for a witness outside powers of two. We show that the count of **all** positive integers $n\le X$ satisfying $\sigma(n)=2n-1$ is at most $X^{1/5+o(1)}$. This includes every possible witness. Zero cannot satisfy the equation in the natural-number definition either. The result leaves existence open.

[Pollack and Pomerance, Theorem 1.1](https://math.dartmouth.edu/~carlp/pollack-pomerance-preprint.pdf) and [PR 1065](https://github.com/vincentkoc/solved-conjectures/pull/1065) yield exponent $1/4$ for this count through a more general congruence. [Shnoudi](https://doi.org/10.5281/zenodo.23674490) addresses a restriction on the number of odd prime factors. The proof below shares its selection rule with the quasiperfect estimate. Here all powers of two are included in the modulus construction.

Write $n=H a^2$, with $H$ a power of two and $a$ odd. This follows since $\sigma(n)$ is odd. Fix $H\le X$. Put $L=\log_2(2X)$, $T=X^{1/5}(8L)^2$, $A=X^{3/20}$. Visit the distinct primes in $a$ in decreasing order. Select each prime if it keeps the product of selected distinct primes at most $T$. Take $e$ to be the full part of $a$ on selected primes, and $f=a/e$.

If any prime is skipped, let $p$ be the smallest skipped prime. Let $R$ be the product of selected primes greater than $p$, and $u$ the full part of $a$ below $p$. Then $pR>T$, $e\ge Ru$, $v=a/u\ge pR$. Write $S=\sigma(Hu^2)$ and $Y=Hu^2$. Since $n$ is deficient and $v$ coprime to $Y$,
$$
2-1/Y\ge S/Y=(2-1/n)v^2/\sigma(v^2)\ge 2-2L/p-1/n.
$$
For the last step use $1\ge v^2/\sigma(v^2)\ge\prod_{q\mid v}(1-1/q)\ge1-L/p$. Since $n\ge2Y$, we have $p\le4LY$. If $R>1$, then $R>p$ and $R>\sqrt T$. Thus $He^2\ge R^2Y>T^{3/2}/(4L)>A^2$. If $R=1$ and $v$ has two or more prime factors with multiplicity, $n\ge Yp^4\ge p^5/(4L)>X$. The remaining skipped case has $v=p$, $e=u$ and
$$ (2Y-S)p^2-Sp-(S+1)=0. $$
The leading coefficient is positive. Hence when $\sqrt H e<A$ we have at most $2A$ solutions with a skipped prime and at most $A$ with $e=a$.

For $\sqrt H e\ge A$ use $M=\sigma(He^2)\mid 2He^2 f^2-1$. Thus the leading coefficient is invertible modulo $M$, which is odd. Each odd prime power allows at most two square roots of a unit by factoring the difference of squares. Hence there are at most $2^{\omega(M)}=X^{o(1)}$ classes for $f$ modulo $M$, since $\omega(M)!\le M\le X^2$. The number of choices is at most
$$ X^{o(1)}\left(1+\frac{\sqrt X}{H^{3/2} e^3}\right). $$

For each of at most $T$ radical values $r$, the number of $e\le X$ supported on its primes is at most $X^\eta(1-2^{-\eta})^{-\omega(r)}$ for any fixed $\eta>0$ by geometric series. This costs $X^{o(1)}$ uniformly by taking $\eta$ arbitrarily small. Summing the other term uses
$$ \sum_{e\ge\max(1,A/\sqrt H)}e^{-3}\ll H/A^2, $$
so it contributes at most $X^{o(1)}\sqrt X/(\sqrt H A^2)\le X^{1/5+o(1)}$. Summing over at most $L$ powers $H$ proves the result.

The checks on powers of two, quadratic identities, residue classes, and exponents exercise the finite parts. They do not replace the argument for unbounded $X$.
