# Appendix. A uniform upper bound for the diameter

Olivier Roland and Codex (OpenAI), 29 November 2026

Let $G_p$ be the graph whose vertices are the ordered positive quadruples of squared norm $p$. Distinct vertices are adjacent if they share a coordinate value. For every prime $p\equiv7\pmod 8$, set $c=1+(2-\sqrt3)/4$. Then

$$
  \operatorname{diam}(G_p)\le
  2\left(1+\left\lfloor\frac{\log((p+1)/2)}{\log c}\right\rfloor\right).
$$

This gives a worst-case bound of order $\log p$. The typical diameter asked for by Roland Bacher remains undetermined. [Original question](https://mathoverflow.net/questions/26916)

**The projective graph.** Take the degree-four Schreier graph $Z$ on $\mathbf P^1(\mathbf F_p)$ of Davidoff, Sarnak and Valette. Their first prime is $3$ and their second prime is $p\ge7>2\sqrt3$. Their four generators are reductions of integral quaternions of norm three, using their splitting of the Hamilton algebra modulo $p$. Their adjacency matrix $A_{xy}$ counts the generators sending $x$ to $y$, including repetitions and fixed points. The graph is connected, its rows sum to four, and the largest eigenvalue on the orthogonal complement of the constants is at most $2\sqrt3$. The possible eigenvalue $-4$ in a bipartite graph also satisfies this one-sided inequality. [Davidoff, Sarnak and Valette, §2.6, Theorem 4.2.2 and §4.2, Exercise 2, pp. 114–115](https://math.bme.hu/~gabor/oktatas/SztoM/DavidoffSarnakValette.pdf)

**Lifting one edge.** Write $L=\mathbf Z[1,i,j,k]$ for the Lipschitz order. Conjugation is written with a bar. The reduction of $L$ modulo an odd prime is the two-by-two matrix algebra, with norm as determinant and conjugation as adjugation. To a norm-$p$ quaternion $x$ associate the image line $\lambda(x)$ of its rank-one reduction modulo $p$. If $\lambda(x)=\lambda(z)$, then $\bar xz\equiv0\pmod p$. Thus $z=xu$ for the integral norm-one unit $u=\bar xz/p$, and $x,z$ have the same multiset of absolute coordinates.

Fix any of the four norm-three generators $s$. Modulo three, the signed units $\{\pm1,\pm i,\pm j,\pm k\}$ act transitively on the four lines. Indeed, their projective image has order four and its nonidentity elements are represented by $i,j,k$, each with characteristic polynomial $T^2+1$ and hence no eigenline over $\mathbf F_3$. The matrices $s,sx$ have rank one here. Choose a unit $v$ such that $\ker(sv)=\ker(sx)$. Since the image of the adjugate of $sv$ is its kernel, the quaternion

$$
  y=\frac{sx\,\overline{sv}}3
    =s(x\bar v)s^{-1}
$$

is integral. It has norm $p$, its image line is $s\lambda(x)$, and its real part is a signed coordinate of $x$. Thus $x$ and **every** representative over $s\lambda(x)$ share an absolute coordinate. All four absolute coordinates are positive, since three squares cannot sum to seven modulo eight.

Given two ordered positive endpoints, start with the quaternion given by the first tuple. Lift a shortest projective path to the line of the second tuple. If the path has positive length, use the desired endpoint itself as the representative on the final line. Each projective edge then costs at most one edge of $G_p$. If the two lines coincide, the tuples are equal or adjacent by the unit argument. As $Z$ has more than one vertex, this proves $\operatorname{diam}(G_p)\le\operatorname{diam}(Z)$.

**Growth of balls.** Set $n=p+1$, the number of projective lines. For any nonempty set $S$ of at most $n/2$ lines, center its indicator by subtracting the constant $|S|/n$. The spectral bound gives

$$
 \sum_{x\in S,\,y\notin S}A_{xy}
 =\langle 1_S,(4I-A)1_S\rangle
 \ge(4-2\sqrt3)|S|(1-|S|/n)
 \ge(2-\sqrt3)|S|.
$$

Each outside vertex receives at most four of these edges, counted with multiplicity. The closed neighborhood of $S$ therefore has size at least $c|S|$. For $r=1+\lfloor\log(n/2)/\log c\rfloor$, every radius-$r$ ball contains more than $n/2$ vertices. Otherwise the growth bound would apply at all previous radii, giving size at least $c^r>n/2$. Any two such balls meet, so the diameter is at most $2r$, as claimed.
