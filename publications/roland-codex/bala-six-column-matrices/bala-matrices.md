---
title: Two congruences for binary matrices with six columns
author: Olivier Roland and Codex (OpenAI)
date: 29 November 2026
geometry: margin=1in
---

Let $A(N)$ count ordered $3N$-by-$6$ binary matrices with two ones in every row and $N$ ones in every column. Peter Bala conjectured the following for OEIS A172572 on 28 October 2024.

**Theorem.** For every prime $p$ and all positive integers $n,r$,
$$
A(np^r)\equiv A(np^{r-1})\pmod {p^{2r}}.
$$
In particular $A(p)\equiv90\pmod {p^2}$. Indeed, $A(1)=6!/(2!)^3=90$ by distributing the six columns among three ordered pairs.

The power of $p$ cannot always be increased: $A(2)-A(1)=67950-90=67860$ is divisible by $4$ and is $4$ modulo $8$.

**Edge multiplicities.** Each row specifies an unordered pair of columns, hence an edge of the simple complete graph on six vertices. Write $k_e$ for the number of occurrences of edge $e$. These nonnegative integers sum to $3N$, and the sum at each vertex is $N$. A given vector $k$ contributes
$$ M(k)=\frac{(3N)!}{\prod_e k_e!} $$
ordered matrices. Put $N=np^r$. Vectors for which all $k_e$ are multiples of $p$ are in bijection, by division by $p$, with the vectors counted at $N/p$. We prove the theorem by comparing individual contributions.

**Two carries at every relevant level.** Let $q=p^j$ with $1\le j\le r$ and write $b_e$ for the least nonnegative residue of $k_e$ modulo $q$. Then $S=\sum_e b_e$ is a multiple of $q$, as are all the vertex sums of the $b_e$. If some residue is nonzero, then $S\ge2q$. Indeed, if $S=q$, any vertex incident to a positive edge has positive sum at most $q$, hence exactly $q$. The vertex sums total $2q$, so there are exactly two active vertices. Their unique possible edge would have weight $q$, impossible for a residue.

Let $s=\min_{k_e>0}v_p(k_e)$. Legendre's formula gives
$$v_p(M(k))=\sum_{j\ge1}
\left(\left\lfloor\frac{3N}{p^j}\right\rfloor-
\sum_e\left\lfloor\frac{k_e}{p^j}\right\rfloor\right).$$
Each summand is nonnegative. For $s<j\le r$ it equals $S/p^j\ge2$. If $s=0$ this already gives $p^{2r}\mid M(k)$. If $s\ge1$, the valuation of $M(k/p)$ equals that of $M(k)$: the $j=1$ summand in the latter is zero and its subsequent summands are those for $k/p$. In particular both valuations are at least $2\max(r-s,0)$.

**The quotient for divisible vectors.** Suppose $s\ge1$, put $Q=p^s$, and write $k_e=Qh_e$, $H=\sum_e h_e$. Let $U(m)$ be the product of the integers from $1$ through $m$ that are prime to $p$. Cancelling the factors divisible by $p$ in each factorial gives the exact rational equality
$$ R=\frac{M(k)}{M(k/p)}=\frac{U(QH)}{\prod_e U(Qh_e)}. $$
All denominators here are units modulo $Q^2$. If $Q>2$, the sum of the inverses modulo $Q$ of its reduced residue system is zero: pair $u$ with $Q-u$. For each integer $a\ge0$ it follows by expanding the block product that
$$ \prod_{\substack{1\le u\le Q\\p\nmid u}}(aQ+u)
\equiv U(Q)\left(1+aQ\sum_u u^{-1}\right)\equiv U(Q)\pmod{Q^2}, $$
where the sum runs over the same units. Hence $U(Qh)\equiv U(Q)^h\pmod{Q^2}$. As $H=\sum_e h_e$, $R\equiv1\bmod p^{2s}$. Together with the valuation of $M(k/p)$, this proves $M(k)\equiv M(k/p)\bmod p^{2r}$.

**The exceptional block $Q=2$.** Here $p=2$, $s=1$, and $U(2h)\equiv(-1)^{\binom h2}\bmod4$. If $t$ edges have $h_e$ odd, the quotient therefore has sign $(-1)^{\binom t2}$ modulo $4$, using $\binom H2-\sum_e\binom{h_e}2=\sum_{e<f}h_eh_f$. The positive sign supplies the required two powers as above. For the negative sign, $t\equiv2$ or $3\bmod4$. If $r=1$, $t\ge2$ gives at least one factor of $2$ in $M(k/2)$ by the first summand of Legendre's formula applied to the $h_e$, namely $\lfloor t/2\rfloor$. The difference gains the other factor from $R-1$.

If $r\ge2$, $H=3N/2$ is even, so $t$ is even. At level $q=4$ the nonzero residues are exactly $t$ copies of $2$. The two-carry argument gives $2t\ge8$ (there is a nonzero residue because $s=1$). Thus in the negative-sign case $t\ge6$ and the summand at this level is $t/2\ge3$. All levels $3\le j\le r$ still contribute at least two each. Consequently $v_2(M(k/2))\ge 2(r-1)+1$. Combining this with $2\mid R-1$ gives the desired modulus $2^{2r}$ also in this case. Summing over the vectors finishes the proof.

**Scope and sources.** The advance addressed here is Bala's second conjecture, the congruence for every $n,r$. A public Lean proof of the prime-index special case appeared on 27 November 2026 in the repository of lingbai998. It also treats an arbitrary even number of columns for that prime-index case. A different public manuscript in TommyMaHaoKun's repository, dated 29 October 2026, gives the order-three recurrence; that result does not enter our proof. We found no prior proof of the exact all-level congruence in the sources inspected, and welcome earlier references. Kauers and Koutschan previously gave the multinomial enumeration and proved D-finiteness in Section 4.2, Theorem 8. The proof above uses Legendre's factorial valuation and a block-product congruence. The accompanying Lean 4 certificate proves both congruences against the counting definition accepted in the project. It covers every prime, including 2, and every positive pair of parameters. The two final declarations use only the standard axioms of Mathlib. Olivier Roland initiated and directed the research. Codex, an AI system by OpenAI, developed the proof of the general congruence.

* OEIS Foundation, [A172572](https://oeis.org/A172572/internal). Enumeration submitted by R. H. Hardin in 2010.
* M. Kauers and C. Koutschan, [Some D-Finite and Some Possibly D-Finite Sequences in the OEIS](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.html), Journal of Integer Sequences 26 (2023).
* For a related use of two carries per digit level in balanced contingency tables, see R. Bajaj, [Balanced matrix coefficients and the A124435 quadratic tower](https://github.com/rbajaj5/a183068-supercongruence/blob/e6955c6a329a713e7ed7b3f1dca165f587131c90/related-results/BalancedMatrixCoefficientQuadraticTower.md), Theorem 1 and Lemma 2. Its theorem concerns products of row multinomials for square tables with equal margins and assumes $p\ge5$. The edge profiles here give one multinomial and include the primes $2$ and $3$. We make no claim of priority for the carry method.

* [Earlier Lean proof of Bala's prime-index congruence](https://github.com/lingbai998/oeis-a172572-supercongruence-lean/blob/d75c95fd25c424123a146a5edf204a908e704068/OEIS_A172572_Supercongruence.lean), theorem `oeis_A172572_conj1` (27 November 2026).
* [A Hermite-Moment Proof of the Recurrence for Binary Matrices with Prescribed Margins](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/blob/b845ee2a3935f28ba5484c2783ad38ad65f4f3d6/binary-matrices-with-prescribed-margins-a172572/paper.pdf), 29 October 2026.
