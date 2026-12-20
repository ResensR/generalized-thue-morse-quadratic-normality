# Normality of squares and other quadratic values of generalized Thue–Morse constants

[Chinese edition](./Thue-Morse-normality-zh.md) · [Main theorem](#1-statements-and-scope) · [Lean verification](#scope-of-the-lean-verification)

*A research manuscript on the Thue–Morse constant and sequences with arbitrarily long gaps between complements. Both marginal statements of Theorem 1 and the uniformity criterion on the real side have been verified in Lean 4. Theorem 2 has not been fully formalized. This manuscript has not undergone independent peer review. No claim of priority is made.*

## Intro

Start with the single digit `0`. Each step doubles the length of the word. Here are four ways to proceed. Split each new word down the middle and compare its two halves.

| First few steps | Rule for the whole sequence |
|---|---|
| `0` → `00` → `0000` → `00000000` | Always repeat the left half. |
| `0` → `00` → `0000` → `00001111` | From step three onward, the right half is always the bitwise complement of the left. |
| `0` → `01` → `0101` → `01010101` | Complement only at the first step. |
| `0` → `01` → `0110` → `01101001` | Complement at every step. This gives the classical Thue–Morse sequence. |

The first two rows agree through `0000`. The first gives the number zero, whose square is zero. Read the second as a decimal fraction and square it. Even a string like `9876543210` will occur infinitely often in the result, with limiting frequency exactly $10^{-10}$.

**What makes the difference?** Let us spell out the two operations.

### Two operations on words

Our alphabet is $\{0,1\}$. Write $uv$ for the concatenation of $u$ and $v$, in that order. Write $\overline w$ for the word obtained from $w$ by interchanging $0$ and $1$ at every position, leaving the positions in order. The two operations are

$$
C(w)=ww,\qquad F(w)=w\overline w.
$$

For instance, the complement of `0110` is `1001`.

- With $C$, append `0110` to `0110` to get `01100110`.
- With $F$, append `1001` to `0110` to get `01101001`.

Both operations leave the entire left half intact. A step such as `01 → 0100` is illegal. Its right half must be either `01` or `10`.

Start with the one-letter word $w_0=0$. Choose any infinite instruction sequence $s_0s_1s_2\cdots\in\{C,F\}^{\mathbb N}$ and put $w_{k+1}=s_k(w_k)$. Each word $w_k$ is a prefix of the next and has length $2^k$. Together they determine a unique infinite word $\omega_0\omega_1\omega_2\cdots$.

### What exactly do we square?

Fix an integer base $b\ge2$. Put the infinite word after the radix point to obtain

$$
x=(0.\omega_0\omega_1\omega_2\cdots)_b
=\sum_{n\ge0}\omega_n b^{-n-1}.
$$

Square the real number $x$ and read the fractional digits of $x^2$ in the same base. For the last row of the table, in base ten, we get

$$
\begin{aligned}
x   &=0.011010011001011010010110\ldots,\\
x^2 &=0.000121220342242383462665\ldots.
\end{aligned}
$$

Squaring each digit separately would leave every digit unchanged. Ordinary multiplication has already produced new digits such as `2`, `3` and `4`. How are the digits distributed in the long run?

> **Main theorem.** For every infinite word generated above, $x^2$ is normal in base $b$ if and only if the instruction $F$ occurs infinitely often. More generally, the same equivalence holds with $x^2$ replaced by any $ax^2+dx+c$ with $a,d,c\in\mathbb Q$ and $a\ne0$.

We use the fractional part of the result and choose the expansion ending in zeros whenever there are two expansions. Normality means that for every $\ell\ge1$ and every prescribed word of length $\ell$, the number of its occurrences among the first $N$ starting positions, divided by $N$, tends to $b^{-\ell}$. We advance one digit at a time, allowing overlaps. For example, `0000` contains three occurrences of `00`.

**The prefix `0 → 00 → 0000` alone cannot decide the question.** Both of the first two rows are legal. If eventually every instruction is $C$, the same finite word repeats forever, giving a rational number. Even the third row, which uses $F$ once, ends up repeating `01`. In base ten it gives $x=1/99$, whose square is again rational.

How sparse can the complements be? Suppose that only steps $1,10,100,1000,\ldots$ use $F$ and all other steps use $C$. From step $101$ through step $999$ we make $899$ consecutive copies. The word obtained at step $100$ now occurs $2^{899}$ times in succession.

**Why does every finite block of digits still have the right limiting frequency in the square, however long the gaps between complements?**

The proof starts by extending each finite word periodically. In suitable coordinates, copying acts by an exact linear map. When we trace errors backward, a single probability estimate covers an entire run of copies, even one lasting hundreds of millions of steps.

## 1. Statements and scope

Write $x$ from the introduction as $c_b$. Encode the instruction at level $i$ by $\epsilon_i=1$ for $C$ and $\epsilon_i=-1$ for $F$. From now on we index levels and digits starting at zero, so the first step in the examples is level $0$. For $n=\sum_i n_i2^i$, set

$$
t_n=\prod_{i:n_i=1}\epsilon_i,\qquad \omega_n=(1-t_n)/2,\qquad
c_b=\sum_{n\ge0}\omega_n b^{-n-1},\qquad c_b^*=\sum_{n\ge0}\omega_n b^n .
$$

This agrees with concatenation. For $0\le n<2^k$, the index $2^k+n$ has one more nonzero binary digit than $n$, so $t_{2^k+n}=\epsilon_k t_n$, exactly the rule for the right half. We decompose indices in binary even when the reading base $b\ge2$ is a different integer. The second sum reads the digits from the units place upward and belongs to $\mathbb Z_b=\lim_{\longleftarrow m}\mathbb Z/b^m\mathbb Z$. We evaluate rational polynomials in $\prod_{p\mid b}\mathbb Q_p$, where $p$ runs over prime divisors of the base. Write $\mathbb T=\mathbb R/\mathbb Z$ and $\pi_j(y)=(y\bmod b^j)/b^j\in\mathbb T$, using the least nonnegative representative.

Let $\mathcal I$ be the set of rules with infinitely many minus signs. Let $K\subset\mathcal I$ be any nonempty compact set in the topology of coordinatewise convergence. A useful example is the class of rules with at least one complement in every $R$ consecutive levels, denoted by $\Sigma_R$. In every uniform assertion the rule may vary with the sample length. The base and polynomials stay fixed.

**Theorem 1 (the two marginals).** Let $P,Q\in\mathbb Q[X]$ both have degree exactly two. For each length $\ell$ and each base-$b$ word $w$ of that length, write $I_w$ for its left-closed, right-open interval. Then

$$
\lim_{N\to\infty}\sup_{\epsilon\in K}
\left|\frac1N\sum_{j=0}^{N-1}
\mathbf1_{I_w}(\{b^jP(c_b)\})-b^{-\ell}\right|=0. \tag{1}
$$

For the rules in $K$ satisfying $Q(c_b^*)\in\mathbb Z_b$, every word in $Q(c_b^*)$, read from the units digit toward higher powers, has the same uniform limiting frequency, again allowing overlaps. Changing $b$ changes the number under study. We make no assertion of absolute normality.

**A topological criterion.** For any nonempty family of rules $E$, the uniform convergence in (1) holds for every word if and only if $\overline E\subset\mathcal I$. Equivalently, the minimum number of complements among the first $k$ levels tends to infinity with $k$.

For sufficiency take $K=\overline E$. Conversely, if the closure contains an eventually all-copy rule, the corresponding $c_b$ has a periodic expansion and $P(c_b)$ is rational. For each fixed $N$, empirical averages of continuous test functions depend continuously on the rule. Approximation on digit grids converts uniform convergence of word frequencies into uniform convergence for continuous tests. It therefore extends to the closure, contradicting the finite orbit. Compactness gives the equivalent formulation in terms of the minimum count.

Uniformity fails on all of $\mathcal I$ since we can copy for as long as we like before the first complement. If $E$ is closed and forward shift-invariant, the condition is also equivalent to excluding the all-plus rule. Shift arbitrarily long copy runs to the front to obtain that rule as a limit.

**Theorem 2 (joint distribution, not fully formalized).** Fix $b,P,Q$. For rules in $K$ satisfying $Q(c_b^*)\in\mathbb Z_b$, consider the pairs

$$
\left( b^{M-j}P(c_b)\bmod1,\ \pi_j(Q(c_b^*))\right),
\qquad 1\le j\le M. \tag{2}
$$

Equidistribution means that for every continuous test function the empirical averages converge uniformly over the eligible rules to its integral against Haar probability measure on the two-dimensional torus.

- If $b$ is a power of two, equidistribution holds for every such $K$ at lengths $M=n2^k+O(1)$, where $n$ is any fixed positive integer and the remainder is a bounded integer sequence.
- If $K\subset\Sigma_R$, equidistribution holds for every base $b$, even at lengths $M=n2^k+o(2^k)$, where $n$ is any fixed positive integer and the remainder is a prescribed integer sequence.
- For general $b$ and arbitrary $K$ as above, Section 6 gives an exact one-dimensional criterion at lengths $M=2^k$. If it holds, the conclusion extends to every fixed $n$ at lengths $M=n2^k+O(1)$. Whether the criterion always holds remains open here.

The joint assertion uses the specific reverse pairing in (2). Each marginal in Theorem 1 allows arbitrary lengths. Section 7 also treats zero-entropy summands, equal-length block codes and other projections.

**Readers interested only in the main theorem can skip Section 2.** Section 3 expresses squaring as a two-dimensional recursion. Section 4 bounds the probability of frequencies landing in the same residue class. Sections 5.1–5.3 bound the probability of two samples landing in the same small cell. Section 5.4 combines the bounds to eliminate frequencies by decreasing a second moment. Sections 6.1–6.3 treat the two possible types of limiting rule at the outer end. The start of Section 7 recovers arbitrary lengths and quadratic polynomials. All we need from (3) on this route is that we push the same inner distribution forward along every path of a given length and average the results.

For joint distribution, also read Sections 2, 6.4 and 7.1–7.3 and Appendix A. Appendix B gives a quantitative bound for bounded gaps. Appendix C gives a finite word-counting argument. The last sections specify the extent of machine verification.

## 2. Frequency spreading and conditional entropy

Let $Tz=bz$ act on $\mathbb T^d$. Use half-open grid cells, including their lower endpoints, and pad terminating expansions with zeros. Write $H_m$ for the entropy of the depth-$m$ grid, in base $b$. Under a $T$-invariant probability measure the digit process is stationary. The entropy increments $H_{m+1}-H_m$ decrease to the entropy rate $h=\lim_m H_m/m$. Each increment is therefore at least $h$. The entropy rate equals $d$ precisely when every grid is uniform, or equivalently when the measure is Haar.

**A criterion for Fourier coefficients to vanish.** Let $\mathcal K$ be a nonempty family of $T$-invariant probability measures and let $\mathcal F$ be a set of nonzero integer row vectors. Suppose there are constants $0\le\beta<\alpha\le d$ with the following properties.

1. Every probability measure dominated by a finite multiple of some $\rho\in\mathcal K$ and invariant under $T$ has entropy rate at least $\alpha$.
2. For each target $\rho\in\mathcal K$ we have representations of the form

   $$
   \rho=\mathbb E\,G_*\rho_s,\qquad \rho_s\in\mathcal K. \tag{3}
   $$

   Here $G$ is a finitely supported random nonsingular integer matrix, and $\rho_s$ is the same for all paths. Right multiplication by each $G$ and multiplication by $b$ both map $\mathcal F$ into itself.
3. Given a finite set $F\subset\mathcal F$ and $\eta>0$, for each sufficiently large $m$ we can choose one common representation such that for each $h\in F$, after discarding paths of total probability at most $\eta$, every atom of $hG\bmod b^m$ has mass at most $C(F,\eta,\rho)b^{-(d-\beta)m}$. The discarded paths may depend on $h$. We do not renormalize the remaining mass. The constant is independent of $m$, although the representation may depend on $m$.

Then the Fourier coefficients of every $\rho\in\mathcal K$ vanish on $\mathcal F$. In the application with $d=2$ we use all nonzero frequencies. For $d=4$ we only use frequencies that form a full-rank two-by-two matrix when arranged in two rows.

The parameter $\beta$ measures how sparse the frequencies may be in finite quotients. If only about $b^{(d-\beta)m}$ frequencies are accessible, Fourier averaging can cost a factor of $b^{\beta m}$. The inequality $\alpha>\beta$ lets us recover that loss through conditional entropy.

**Proof.** Call a positive measure admissible if its Fourier coefficients vanish on $\mathcal F$. For each $\rho$ the stationary admissible submeasures it dominates form a weakly compact set, so the maximum of their masses is attained. Let $a$ be the infimum of these maxima over the family. Suppose $a<1$. From each chosen input subtract a stationary admissible submeasure of mass exactly $a$, denoted by $\gamma_s$, and normalize the remainder to a probability $\nu_s$. By condition 1, $h(\nu_s)\ge\alpha$.

Choose $\beta<r<\alpha$. For $Z\sim\nu_s$ let $A$ be the integer vector encoded by the first $m$ digits in each coordinate and let $V$ encode the next $l$ digits. Stationarity and the lower bound on entropy increments give

$$
H(A\mid V)=H_{m+l}-H_l\ge\alpha m
$$

for every finite $l$. We use only finite conditional probabilities. Write $p_v(u)=\Pr(A=u\mid V=v)$, ignoring values of $v$ with zero probability. Restrict to points satisfying $p_V(A)\le b^{-rm}$, obtaining a submeasure $\sigma_s$ of mass $p$. Given $V$, there are at most $b^{rm}$ discarded candidates. Encode the retention decision first, then the candidate. This gives

$$
\alpha m\le1+(1-p)rm+pdm,\qquad
p\ge c:=\frac{\alpha-r}{2(d-r)}
$$

for all sufficiently large $m$. Write $e(t)=\exp(2\pi it)$. Truncating $Z$ to $A/b^m+V/b^{m+l}$ incurs a Fourier error at frequency $w$ of at most $2\pi\|w\|_1 b^{-m-l}$. Condition on $V$, factor out a phase of modulus one and apply Cauchy–Schwarz. The squared modulus of the truncated coefficient is bounded by

$$
B(w)=\sum_v\Pr(V=v)\left|\sum_{u:p_v(u)\le b^{-rm}}p_v(u)e(wu/b^m)\right|^2 .
$$

This depends only on $w\bmod b^m$ and is at most one. By finite-group orthogonality, the average of $B$ over all residue classes is at most $b^{-rm}$. Condition 3 now gives

$$
\left|\widehat{\mathbb E G_*\sigma_s}(h)\right|
\le \sqrt{\eta+C(F,\eta,\rho)b^{-(r-\beta)m}}
+2\pi b^{-m-l}\max_{G}\|hG\|_1.
$$

The order of choices matters. First fix $F,\eta$, then choose $m$ and the common representation, and only then choose $l$. The matrix support is finite, so we can make the last term arbitrarily small simultaneously for all $h\in F$ without affecting the mass bound.

Exhaust $\mathcal F$ by increasing finite sets and send the bound to zero in this order. Consider the measures

$$
\mathbb E G_*\big(\gamma_s+(1-a)\sigma_s\big)\le\rho
$$

Every weak limit is admissible and has mass at least $a+(1-a)c$. It need not be stationary. Take Cesàro averages under $T$ and pass to a weak limit again. Admissibility, mass and domination persist, and the new limit is stationary. This uniform improvement contradicts the definition of $a$. Hence $a=1$. $\square$

**A single-measure variant.** For all nonzero frequencies and $\beta=0$, we also have a conclusion without condition 1. Suppose the target and each common input are stationary and the representations satisfy condition 3. The inputs need not belong to a specified family. If the target has a nonzero singular part, its normalization has entropy rate zero.

Indeed, nonsingular integer matrices preserve both absolute continuity and singularity, and finite mixtures preserve this decomposition. Restrict (3) to the normalized singular parts. For fixed $G$, the image and the inverse image of each depth-$n$ cell meet only $O_G(1)$ cells of the same depth, so entropy rate is preserved. The grid entropy of a finite mixture differs from the average component entropy by at most the entropy of the path. Fixing the representation before letting $n\to\infty$ shows that the singular input and target have the same entropy rate. If it were positive, the preceding retention argument would give a positive multiple of Haar measure dominated by the singular target, a contradiction. The stationary absolutely continuous part is a multiple of Haar measure, since its Fourier coefficients are constant along $h,bh,b^2h,\ldots$ for nonzero $h$ and tend to zero there.

## 3. Squaring and periodic coordinates

Let $S$ be the left shift on rules and put $f_\epsilon(z)=\sum_{n\ge0}t_n z^n$. Splitting indices by their binary digits gives

$$
f_\epsilon(z)=(1+\epsilon_0z)f_{S\epsilon}(z^2).
$$

For $F_\epsilon=f_\epsilon^2$, extract the even and odd powers separately, replacing each exponent by half its value rounded down. Use $F_\epsilon,zF_\epsilon$ as the source basis and the corresponding two series for the shifted rule as the target basis. Writing images as columns, the two matrices are $B_a,A_a$, respectively, where

$$
A_a=\begin{pmatrix}a&1\\0&1\end{pmatrix},\qquad
B_a=\begin{pmatrix}1&0\\1&a\end{pmatrix},\qquad a=2\epsilon_0.
$$

For $M=2^k$ put $D=b^M$ and define

$$
\begin{aligned}
\tau&=\sum_{n\ge0} t_n b^{-n-1}=1/(b-1)-2c_b,\\
\zeta&=\sum_{n\ge0} t_n b^n=1/(1-b)-2c_b^*,\\
L_M&=\sum_{n<M}t_nb^{M-1-n}=\prod_{i<k}(b^{2^i}+\epsilon_i),\\
L_M^2&=D U_M+V_M,\quad 0\le U_M,V_M<D,\qquad
\xi_M=L_M^2/(D-1)^2.
\end{aligned}
$$

Reversing a block changes only its overall sign, since $t_{M-1-n}=t_{M-1}t_n$. Thus $V_M\equiv\zeta^2\equiv\xi_M\pmod D$. Also $L_M/D=\tau+O_b(D^{-1})$, and both $U_M/D$ and $\xi_M$ equal $\tau^2+O_b(D^{-1})$.

For $1\le j\le M$ define points on the torus and their empirical measure by

$$
z_{M,j}=\big(b^{M-j}\xi_M,\ -b^{-j}\xi_M\big)\bmod1,
\qquad \mu_{k,\epsilon}=M^{-1}\sum_j\delta_{z_{M,j}} .
$$

**In the second coordinate, $b^{-j}$ denotes the multiplicative inverse modulo $(D-1)^2$.** On the torus this coordinate equals $\pi_j(\xi_M)-\xi_M/b^j$, where the last term uses ordinary real division. In fact, if $c$ denotes the inverse and $r$ is an integer representative of $\xi_M$ modulo $b^j$, then $c\xi_M\equiv(\xi_M-r)/b^j\pmod1$, as one sees by clearing denominators. For denominator one take the coordinate to be zero. Multiplying both coordinates by $b$ replaces $j$ by $j-1$. In the sup metric on the torus we have

$$
z_{M,j}=b^{-j}(U_M,V_M)^{\mathsf T}+O_b(b^{-j})
=\big(b^{M-j}\tau^2,\pi_j(\zeta^2)\big)+O_b(b^{-j}).
$$

**One integer identity for a doubling step.** Put $r=b^{M-j}$ and $Q=(D-1)^2$. Since $b^jr(2-D)=1-Q$, we can write $z_{M,j}$ directly as $Z/Q\bmod1$, where

$$
Z=Z(D,L_M,r)=rL_M^2(1,D-2)^{\mathsf T}.
$$

On doubling we have $D'=D^2$, $L'=(D+\epsilon_k)L_M$ and $Q'=Q(D+1)^2$. Indices $j$ and $M+j$ correspond to $r'=Dr$ and $r'=r$, respectively. Let the corresponding matrix be $T=A_{2\epsilon_k}$ or $B_{2\epsilon_k}$. Expanding both coordinates gives

$$
Z(D',L',r')\equiv (D+1)^2TZ+E\pmod{Q'}.
$$

For a copy, $E=0$. For a complement, the two errors are

$$
E_A=rL_M^2(8D+4,4)^{\mathsf T},\qquad
E_B=rL_M^2(-4D,-4D-8)^{\mathsf T}.
$$

Since $0<L_M\le D-1$ and $D\ge2$, we have $\|E\|_\infty/Q'\le r(8D+4)/(D+1)^2\le 8b^{-j}$. After $s$ consecutive levels let $G$ denote the product, with later matrices on the left, and let $Z_{\mathrm{out}}$ denote the actual output. The maximum absolute row sum is at most three, and the index never decreases. Summing the stepwise errors geometrically gives

$$
d(Z_{\mathrm{out}},Gz_{M,j})\le 4(3^s-1)b^{-j}. \tag{4}
$$

**Copying introduces exactly zero error.** Suppose we next make $g$ consecutive copies and put $t=2^g$. Since $L_{tM}=L_M(D^t-1)/(D-1)$, we have $\xi_{tM}=\xi_M$. Write $(x,y)=z_{M,j}$ and $S_0=x+y$. Modulo $(D-1)^2$ we have $D^u\equiv1+u(D-1)$ even for negative integers $u$. Hence

$$
z_{tM,j+dM}=\big(x+(t-1-d)S_0,\ y+dS_0\big),\qquad 0\le d<t. \tag{5}
$$

In particular, $g=1$ gives $A_2,B_2$. The sum of the coordinates becomes $tS_0$. Moreover, $S_0=b^{M-j} L_M^2/(D-1)\bmod1$. For uniform $j$ its distribution is **exactly invariant** under multiplication by $b$ since $D\equiv1\pmod{D-1}$.

**Representing weak limits.** With the inner and outer lengths fixed, choosing a uniform final index amounts to independently choosing a uniform inner index and a fair branch at each level. Along any sequence with $k\to\infty,\epsilon\in K$ we can pass to a subsequence on which $\mu_{k,\epsilon}$ converges weakly to $\rho$ and the signs read backward from the outer end stabilize coordinatewise to an infinite sequence. Multiplication by $b$ costs only the endpoints, so the limit is stationary. Fix the outer $s$ steps. The mean error in (4) tends to zero. Taking a further weak limit $\rho_s$ of the inner empirical measures gives (3).

It is essential that all paths have the same input. Fix a nonzero integer column $v$. If the input could depend on $G$, we could take uniform measure on the circle subgroup generated by $\operatorname{adj}(G)v$. The image would then always be uniform on the subgroup generated by $v$, however the matrices varied. Below, a row vector multiplies the matrices on the right in exactly the order in which we read signs from the outer end inward.

## 4. What each complement contributes

Write $G=M_1\cdots M_s$ in the order of right multiplication by a row. At step $i$ choose independently and uniformly between $A_{a_i},B_{a_i}$, with $a_i=\pm2$ prescribed in advance. Let $n_j$ count the indices among the first $j$ steps for which $a_i=-2$. The row evolves by

$$
(x,y)\longmapsto (a_i x,x+y)\quad\text{or}\quad(x+y,a_i y).
$$

### 4.1 Norm estimates and parity

After one step the expected $\ell^1$ norm of the row is $|x+y|+|x|+|y|$, at most twice its original norm. If the first sign is negative, the two-step expectation is $|x-y|+|x+y|+|x|+|y|$, at most three times the original norm. Greedily form disjoint pairs of consecutive steps beginning with a minus sign. This gives at least $\lfloor n_s/2\rfloor$ pairs. With $\theta=\sqrt{3/4}<1$ we obtain

$$
\mathbb E\|hG\|_1\le C2^s\theta^{n_s}\|h\|_1,\qquad
\mathbb E\|G^{-1}\|_\infty\le C\theta^{n_s}. \tag{6}
$$

The second bound follows from the two coordinate rows and the adjugate formula with $|\det G|=2^s$. Each one-step inverse has maximum absolute row sum one, so the inverse prefix norm is nonincreasing along every path. More precisely, for $t=\lfloor n_s/2\rfloor$ we have $\mathbb E\|hG\|_1\le 2^s(3/4)^t\|h\|_1$ and $\mathbb E\|G^{-1}\|_\infty\le 2(3/4)^t$.

Call a row *mixed parity* if its coordinates sum to an odd number. Both updates preserve this property. For any nonzero integer row, first divide out the largest common power of two. If both remaining entries are odd, take one step and divide by two. At least one entry is then odd. If after $s$ steps the reduced row has never reached mixed parity, the nonzero unreduced output is divisible by at least $2^s$. By (6) this event has probability at most $C_h\theta^{n_s}$.

### 4.2 Doubly stochastic transitions

On a finite space of $N$ states suppose each step is a doubly stochastic transition with two equally likely branches. Suppose also that every segment with sufficiently many minus signs allows each initial state to reach at least $N/4$ endpoints. After sufficiently many minus signs the largest point probability is at most $8/N$. The required number may depend on the finite graph.

We need a lower bound independent of the lengths of copy runs. Starting from one state, the support size never decreases. If it stays constant, the outgoing channels of the old support fill the columns of the new support, so the smallest positive probability cannot decrease. If the support grows, the smallest positive probability drops by at most a factor of two. Every positive entry of a transition product of any length is therefore at least $2^{-(N-1)}$. For the transition matrix $P$ of a segment and the probability row $q=pP$ we have

$$
\|p\|_2^2-\|q\|_2^2=\sum_{x,y}P_{xy}(p_x-q_y)^2 .
$$

If $p_x>8/N$, some reachable point has $q_y\le4/N$. Each such segment decreases the squared norm by at least $2^{-(N-1)}(4/N)^2$, while the largest probability cannot increase. The initial squared norm is at most one, so $2^N N^2$ segments suffice.

The Lean proof obtains the same sufficient number of segments by finite counting. Mark the states of probability greater than $4/N$. At each step mark an output only if both its predecessors were marked. The number of marks cannot increase. If it stays constant, all outgoing channels from marked states lead to marked states. Initially there are fewer than $N/4$ marks. As long as any remain, each interval satisfying the reachability condition must reduce their number. After at most $N$ intervals none remain.

Let the maximum probability at the start of a round be $B>8/N$. If there are currently $l$ marks, each unmarked state has probability at most $B-2^{l-N}/N$. This holds initially. If the number of marks stays constant, both predecessors of an unmarked state are unmarked. If it drops, at least one predecessor is unmarked. Averaging then preserves at least half the deficit, which suffices. Thus every $N$ intervals the maximum falls by at least $2^{-N}/N$ or has already reached the desired bound. Mark afresh and repeat.

### 4.3 Controlling two moduli simultaneously

Write $b^m=2^e q$ with $q$ odd. Track a mixed-parity row modulo $2^e$ and the entire matrix product modulo $q$ simultaneously. Put $H_i=A_{a_1}\cdots A_{a_i}$ and $H_0=I$. In the odd component, multiply the actual product on the right by $H_i^{-1}$. The resulting matrix belongs to $\mathrm{SL}_2(\mathbb Z/q\mathbb Z)$. In these coordinates choosing $A$ does nothing, while choosing $B$ multiplies on the right by

$$
C_i=H_{i-1}(B_{a_i}A_{a_i}^{-1})H_{i-1}^{-1}.
$$

For a nontrivial power-of-two component, an (even, odd) output forces the last step to be $A$ and has two preimages. The (odd, even) case is symmetric. The same branch is a permutation on the odd component. Thus the product transition is doubly stochastic. Treat a factor of modulus one as a singleton. The number of states satisfies

$$
N=\max(1,2^{2e-1})\,q^3\prod_{p\mid q}(1-p^{-2})\asymp_b 2^{2e}q^3,
$$

since there are $q^2\prod_{p\mid q}(1-p^{-2})$ primitive first rows and each admits $q$ second rows giving determinant one. At each fixed time the actual and transformed matrix products correspond bijectively.

**Repeatable local operations.** For $e\ge1$, start the power-of-two component with $e$ choices of $A$. This gives $(0,u)$ with $u$ odd. Further choices of $A$ leave it fixed. Switch once at position $i$ to $B$ and then choose branch $A$ for $e$ more steps. The row returns to the vertical axis with its scalar multiplied by

$$
\lambda_i=a_i+1+a_{i+1}+a_{i+1}a_{i+2}+\cdots\pmod{2^e},
$$

Terms containing products of length at least $e$ can be dropped. If $e\ge4$, a start of $(-2,2)$ gives $\lambda_i\equiv5\pmod8$ and a start of $(-2,-2,-2)$ gives $\lambda_i\equiv9\pmod{16}$. Both orders are at least $2^{e-3}$, since for a number congruent to one modulo four, each squaring raises the 2-adic valuation of its difference from one by one.

Put $D_0=2^e q^4$. Reserve $e$ steps at each end. In the middle, find the next minus sign and inspect the two following steps. For a triple $(-2,-2,2)$ take the second position as $i$. Otherwise take the minus sign itself. This always gives one of the two starts above. Use positions $i,i+1$ and the following $e$ steps before seeking the next window. Each window, including the search, consumes at most $e+3$ minus signs, so $2e+(e+3)D_0^3$ minus signs suffice to obtain $D_0^3$ windows. In $\Sigma_R$ we can instead use $2e+(R+2+e)D_0^3$ steps and split the middle into equal windows.

Within each window either do nothing or choose exactly one of the positions $i,i+1$ and switch there to $B$, realizing one of the two elements

$$
(\lambda_i,C_i),\qquad (\lambda_{i+1},C_{i+1}).
$$

The group containing them has size at most $D_0$. There are at most $D_0^2$ ordered pairs, so at least $D_0$ windows give the same ordered pair. Insert a word in the two generators, of length at most $D_0$, in order into these windows. Choose $A$ everywhere else. The total time remains fixed.

**Changing the odd component independently.** For either sign we have

$$
(B_a A_a^{-1})^2=U=\begin{pmatrix}0&-1\\1&2\end{pmatrix}.
$$

Removing the common conjugation by $H_{i-1}$ leaves the odd components of the two consecutive squares equal to $U,A_{-2}UA_{-2}^{-1}$. With $J=\left(\begin{smallmatrix}1&-3\\-1&-1\end{smallmatrix}\right)$, of determinant $-4$, we have

$$
J^{-1}UJ=I+4E_{12},\qquad J^{-1}A_{-2}UA_{-2}^{-1}J=I+2E_{21}.
$$

Raise each square to the power $2^e$. The scalar becomes one and both off-diagonal parameters remain units modulo $q$. Integer powers now realize arbitrary upper and lower shears.

The following factorization works over any finite commutative ring with identity and bounds the number of required windows. Write $E_+(z)=I+zE_{12}$ and $E_-(z)=I+zE_{21}$. Let $X=\left(\begin{smallmatrix}a&b'\\c&d\end{smallmatrix}\right)$ with $ad-b'c=1$. We can choose $t$ so that $p=a+tb'$ is a unit. Indeed, finiteness of the power sequence gives $m\ge1,k\ge0$ with $a^m=a^{2m+k}$. Put $e_0=a^{m+k}=a r$ and $f=1-e_0$. Then $fa^m=fe_0=0$, and $e_0,f$ are complementary idempotents. Also $f(1-(ad)^m)=f$ and $1-ad=-b'c$, so $f=b's_0$ for some $s_0$. Taking $t=(1-a)s_0$ gives $p=ae_0+f$ with inverse $e_0r+f$.

Put $v=(b'-1)p^{-1}$ and $y=c+td+(1-p)(d-v(c+td))$. Direct multiplication gives

$$
X=E_-(y)E_+(1)E_-(p-1)E_+(v)E_-(-t).
$$

Returning to modulus $q$, the common change of basis preserves the whole special linear group. Each shear costs at most $(q-1)2^{e+1}$ slots without changing the scalar in the power-of-two component. First use the first generator to produce the desired scalar, then correct the odd component with at most five shears. For the scalars used below the first stage needs at most $2^e-1$ slots. The total is at most $D_0=2^e q^4$ since either $q=1$ or $q\ge3$. In particular, one path realizes both components.

**Block indices and determinants.** Fix $r$ signs from inside to outside. For $0\le i,j<2^r$, use the bits of the block index $i$ from least to most significant, choosing $A$ for zero and $B$ for one. Put later factors on the left and denote the product by $G_i$. When a row multiplies this product on the right, the low bit therefore determines the last step. For any two mixed-parity rows $p,q$ and any $0\le t\le r$ we have

$$
2^t\mid\det\!\begin{pmatrix}pG_i\\qG_j\end{pmatrix}
\quad\Longleftrightarrow\quad 2^t\mid i-j.
$$

Strip off common choices from the low bit onward. When the bits differ, the output rows modulo two are $(0,1)$ and $(1,0)$ in some order, so the determinant is odd. When they agree, the common right factor multiplies the determinant by exactly $\pm2$, while the difference of block indices is twice the difference after deleting the low bit. Induction proves the assertion. In particular, when $i\ne j$ the determinant has the same 2-adic valuation as $i-j$. The starting rows $p,q$ may differ.

**Recovering directions.** Powers of the first generator give at least $\max(1,2^{e-3})$ scalars on the vertical axis. Define the direction of a mixed-parity row $(x,y)$ to be $x/(x+y)\bmod 2^e$. Two directions agree exactly when $2^e$ divides the determinant of the two rows. Applying the block-index lemma to the last $e$ steps gives $2^e$ distinct directions. Each output has an odd coordinate, so it still distinguishes the different scalars. The odd component undergoes only permutations. Thus at least a quarter of the states are reachable, and all are reachable when $e=0$. With complements at every step and $e\ge3$, the quantity $x+3y\bmod8$ is invariant. The four odd residue classes have equal size, so the uniform constant $1/4$ is optimal.

**Joint atom bound.** Let $M_0=2e+(e+3)D_0^3$. For $e\ge4$ each group of $M_0$ minus signs yields an interval satisfying the reachability condition. Thus once there are at least $2^N N^2 M_0$ minus signs, the probability of reaching any specified joint state from any starting point is at most $8/N$. The order formula for the special linear group is unnecessary here. The number of distinct endpoints constructed above is at least

$$
2^{e-3}\,2^e\,|\mathrm{SL}_2(\mathbb Z/q\mathbb Z)|=N/4.
$$

The finite statement is verified in `TMDiffusion.joint_atom`. The threshold on the number of minus signs is only sufficient. For $e<4$ we can first lift a starting row to modulus $16$, preserving mixed parity, and project back down. Every mixed-parity row modulo $2^e$ has the same number of lifts. For $e=0$ the entire even component projects to one point. Reduction commutes with the transitions, so the $8/N$ bound holds for small moduli as well, with a possibly larger threshold.

**Projecting a matrix to one row.** Again we can avoid the order formula. Let $q\mid b^m$ be odd, put $S=\mathrm{SL}_2(\mathbb Z/q\mathbb Z)$, let $u$ be a nonzero integer row and set $c=\gcd(|u_1|,|u_2|)$. For every $y$ we claim

$$
q^2\#\{X\in S:uX=y\}\le bc^2 |S|.
$$

By Bézout's identity a determinant-one right multiplier takes $u$ to $(c,0)$. Since $b^m=0\bmod q$, each $1+bi$ is a unit. Use matrices with first row $(1+bi,j)$ and second row $(0,(1+bi)^{-1})$, where

$$
0\le i<\left\lceil q/(bc)\right\rceil,\qquad
0\le j<\left\lceil q/c\right\rceil .
$$

The rows $(c+cbi,cj)$ are pairwise distinct modulo $q$ because the absolute differences in each coordinate are less than $q$. The orbit has at least $q^2/(bc^2)$ points. All nonempty fibers have equal size since right multiplication by a group element bijects any two of them. Summing gives the claim.

**The row-frequency bound.** Put $M=b^m$. First enlarge the modulus to $16M=2^e q$ so that $e\ge4$. A prescribed output of a mixed-parity row $u$ fixes the even component and selects just one fiber as above in the odd component, since the reference matrix $H_s$ is invertible. Combining this with the $8/N$ bound gives an atom bound of $16bc^2/(16M)^2$.

Suppose a retained prefix gives $v=au$, where $a$ is a positive integer and $u$ has mixed parity. Specifying $auG\bmod M$ leaves each coordinate of $uG\bmod16M$ with at most $16\gcd(a,M)\le16a$ possibilities. Hence each atom of $vG\bmod M$ has mass at most $16b\|v\|_1^2/M^2$. Here $G$ refers only to the remaining independent choices.

Fix a backward sequence with infinitely many minus signs. Given a frequency bound $A\ge1$ and an integer $H\ge1$, first choose a prefix of length $i$ containing at least $6HA$ minus signs. Retain only outputs of the form $au$ above. By Section 4.1 the discarded mass is at most $A(3/4)^{3HA}\le 1/H$. On retained paths $\|v\|_1\le3^iA$. Thus for each $m$, once the total path length is sufficiently large, the atom masses for retained paths are simultaneously bounded for all $0<\|h\|_1\le A$, modulo $b^m$, by

$$
16b(3^i A)^2 b^{-2m}.
$$

The selection uses only the first $i$ steps. It may depend on $h$ but is independent of the modulus level $m$. The retained paths are not renormalized. Choosing $H$ large enough that $1/H\le\eta$ gives the two-dimensional frequency estimate required by condition 3 of Section 2.

## 5. Collision estimates for arbitrary gaps between complements

We prove that even when $\epsilon\in K$ varies, every weak limit $\rho$ satisfies

$$
\sum_{Q\text{ at depth }m}\rho(Q)^2\ll_b (m+1)b^{-m}. \tag{7}
$$

This excludes atoms and ensures that every stationary probability dominated by a finite multiple of $\rho$ has entropy rate at least one. Indeed, $H_m\ge-\log_b\sum_Q\rho(Q)^2$, and the same sum-of-squares bound holds up to a constant for the dominated probability.

### 5.1 An arithmetic starting point

**Claim.** Fix a nonzero integer $h$. Write $hL_M^2\bmod b^M$ using exactly $M$ digits, padding with leading zeros. The longest run consisting entirely of zeros or entirely of the digit $b-1$ has length $o(M)$, uniformly on $K$.

**Remainder in the product formula.** Write $X_k=b^{2^k}$, $a_k=L_{2^k}/X_k$ and $R_k=a_k/(X_k-1)$. Since $a_{k+1}=a_k(1+\epsilon_k/X_k)$,

$$
|a_{k+1}-a_k|+R_{k+1}
\le\frac{a_k}{X_k}+\frac{a_k(1+1/X_k)}{X_k^2-1}=R_k .
$$

Thus the intervals $[a_k-R_k,a_k+R_k]$ are nested, their radii tend uniformly to zero and their intersection is the value $\tau$ of the series in Section 3. This gives both continuity and a relative error bound. Since $X_1\ge4$ and $a_1\ge(b-1)/b^2$, from level 1 onward $a_k$ is uniformly bounded away from zero.

**Irrationality of the square.** For infinitely many $l$ we have $\epsilon_{l+1}=-1$. Set $H=2^l$, $X=b^H$, $z=1/X$, $u=\epsilon_l,v=\epsilon_{l+2}$ and $F=f_{S^l\epsilon}^2$. The relative error bound at level $l+3$ gives $\tau^2=(L_H/X)^2F(z)$ and

$$
F(z)=(1+uz)^2(1-z^2)^2(1+vz^4)^2(1+wz^8),\qquad |w|\le8.
$$

Expanding gives $F(z)=1+2uz-z^2-4uz^3+(2v-1)z^4+(2+4v)uz^5+O(z^6)$.

The following local polynomials $P_0,Q_0$ satisfy $Q_0 F-P_0=c z^5+O(z^6)$.

| $v$ | $Q_0(z)$ | $P_0(z)$ | $c$ |
|---|---|---|---|
| $-1$ | $9-10uz+13z^2$ | $9+8uz-16z^2$ | $-40u$ |
| $+1$ | $9-2uz+17z^2$ | $9+16uz+4z^2$ | $-16u$ |

The remainder is uniform over all rules. Take the integers $B=X^4Q_0(1/X)$ and $A=L_H^2X^2P_0(1/X)$. Since $|c|\ge16$, the first nonzero term already gives $|B\tau^2-A|\asymp_b X^{-1}$. For $X\ge4096$ a termwise estimate gives

$$
0<B\le32X^4,\qquad
\frac{8}{X}\left(\frac{L_H}{X}\right)^2
\le |B\tau^2-A|\le\frac{48}{X}. \tag{8}
$$

If $\tau^2$ had a fixed denominator, the nonzero difference in (8) could not tend to zero.

**Two adjacent observations from a long run.** Fix $0<\delta\le1$. We show that for every sufficiently large $M$ and every $\epsilon\in K$ there are no nonnegative integers $j,\ell$ and integer $a$ satisfying

$$
j+\ell\le M,\qquad \ell\ge\delta M,\qquad
|hL_M^2-a b^{j+\ell}|\le b^j .
$$

Starting at position $j$ counted from the low end, a run of $\ell$ zeros or of digits equal to $b-1$ implies this condition. In the latter case use the multiple immediately above. Only this implication is needed, and equality at the endpoints is allowed.

Suppose the inequalities hold at infinitely many scales. Fix $r$ with $2^r>3/\delta$ and put $H=M/2^r$. Two adjacent complete aligned blocks of length $H$ fit in the indicated interval, counting from the low end. For either zero-based block index $i$ start at index $H$ and follow the bits of $i$ from low to high for $r$ choices, reaching index $(i+1)H$. Denote the second row of the product by $u_i$. The distance from $hL_M^2/b^{(i+1)H}$ to an integer is at most $b^{-H}$, so Section 3 and (4) give

$$
\|hu_i z_{H,H}\|\le C_b|h|3^r b^{-H},
$$

where $\|\cdot\|$ denotes distance to the nearest integer. Apply the block-index lemma of Section 4.3 with $p=q=(0,1)$. The block indices differ by one, so the matrix $W$ formed by the two rows has odd determinant. Each absolute row sum is at most $3^r$. Multiplying on the left by the adjugate and taking the first coordinate gives

$$
\|h\det(W)\tau^2\|\ll_b |h|3^{2r}b^{-H}. \tag{9}
$$

For fixed $h,r$ only finitely many nonzero integer multipliers occur on the left. By continuity of $\tau$ and compactness of $K$, these distances have a common positive lower bound, a contradiction. Appendix B gives a stronger logarithmic bound on $\Sigma_R$.

### 5.2 Tracing a collision backward

Fix a large integer $L$. Let $n$ count the minus signs among the first $k$ levels. Fix $D_1>4$ and let $J$ be the smallest power of two at least $D_1n$. Use inner length $J$ and $s=k-\log_2J$ outer steps. By compactness of $K$ and the infinitely many minus signs in each rule, $n\to\infty$ uniformly. The number of outer minus signs satisfies $n_s\ge n-\log_2 J\sim n$. The number of steps $s$ may be much larger than $n$.

Start at two inner indices $i,i'\in I=\{3n,\ldots,J\}$ and use the same random choices for both. Put $x_s=z_{J,i}-z_{J,i'}$. Let $x_0$ be the actual final output difference and $x_j$ the actual difference when the outermost $j$ steps remain. Numbering from outside inward gives

$$
x_{j-1}=M_jx_j+\delta_j\pmod1,\qquad
\|\delta_j\|_\infty\le 16 b^{-3n}\mathbf1_{\{a_j=-2\}} .
$$

This follows directly from the integer identity in Section 3. The index never decreases as we move outward, and any number of copies introduces zero error. The value $x_j$ depends only on the part of the path to the right of step $j$.

**Finite formulation.** We use three facts. The value $x_j$ depends only on the suffix, a copy has zero error, and a complement has error at most $2^{-2n}$. In this construction the last bound follows from $16 b^{-3n}\le 2^{-2n}$. Take $V=L-4\ge0$ and assume $n\ge32(V+1)$ and $n/2\le n_s\le n$. For fixed $L,D_1$ these conditions hold for sufficiently large $n$. There are finitely many paths and all coordinates and errors are rational, so we can clear a common denominator to write the recursion as integer congruences. Starting from the base, rule, level counts and two indices, `TMPhysical.physical` proves (11) under $2\log_2 J\le n$ and the size conditions above. The proof derives suffix dependence, common denominators and error bounds internally.

Let $P_j=M_1\cdots M_j$ and $P_0=I_2$. Assign levels to prefixes by setting

$$
f_j=\left\lfloor\frac{(n_j-16V)_+}{16}\right\rfloor,\qquad
W_j=V+f_j=\max\{V,\lfloor n_j/16\rfloor\}.
$$

Outside a set of paths of probability at most $4\cdot2^{-V}$, the bounds $\|P_j^{-1}\|_\infty\le2^{-f_j}$ hold simultaneously. Indeed, the inverse norm never increases, so for each positive integer $r$ we need test only the first prefix reaching $f_j=r$. At that time $n_j\ge16(V+r)$. By the precise form of (6) and Markov's inequality, the exceptional probability is at most

$$
2^{r+1}(3/4)^{8(V+r)}\le 2^{1-V-r}.
$$

Sum over all $r$ attained. For $r=0$ there are no exceptions. We keep the looser constants of the formal proof.

If $d(x_0,0)\le2^{-L}$, choose $e_0$ with $x_0+e_0=0\bmod1$ and $\|e_0\|_\infty\le2^{-L}$. Define the corrections recursively as real vectors by

$$
e_j=M_j^{-1}(e_{j-1}+\delta_j),\qquad y_j=x_j+e_j\pmod1.
$$

Then $M_jy_j=y_{j-1}$ and $P_jy_j=0$. At step $j$ the initial error contributes exactly $P_j^{-1}e_0$. Every other error propagates through inverse matrices of norm at most one. Let $\Delta$ be the largest local error norm. Provided $2^{W_s+5}n_s\Delta\le1$, we have

$$
d(y_j,x_j)\le 2^{-L-f_j}+n_j\Delta
\le r_j:=3\cdot2^{-W_j-5}. \tag{10}
$$

The required condition follows from $\Delta\le 2^{-2n}$, $n_s\le n$, $W_s\le n/16$ and $n\ge32$. More generally, imposing $2^{W_s+5}n_s\Delta\le1$ directly yields the version with the finer radii used below.

Write $\Gamma_v=\ker(2^v:\mathbb T^2\to\mathbb T^2)$ and let $v(y)$ be the smallest nonnegative integer for which $y\in\Gamma_v$. Since the determinant has absolute value two, $v(y_j)\le v(y_{j-1})+1$.

**Exact grid-point counts.** Fix a point of depth $v>0$ and write it as a column with denominator $2^v$. If both numerators are odd, both updates preserve this property and the point can never reach zero. For an (odd, even) pair, only $A$ makes both numerators even. The difference of the new numerators is $\pm2$ times the original odd numerator. After division by two the parities are again opposite and the depth drops by exactly one. The other choice makes both numerators odd. The (even, odd) case is symmetric.

In the order in which the matrices actually act on a column, starting at the right, the first $v$ choices must all be correct. The others are free. Thus for any prescribed sign sequence we have the exact count

$$
\#\{\text{paths of length }j:P_jy=0\}
=\begin{cases}
2^{j-v},&j\ge v\text{ and the numerators have opposite parity},\\
0,&\text{otherwise}
\end{cases}
$$

In particular, for any nonzero point that can be sent to zero, the sum of its coordinates also has exact depth $v$.

**Grouping by the number of minus signs.** For each $t$ group the indices $0\le j\le s$ with $n_j=t$ into a single interval $[a,b']$, omitting empty intervals. If $t>0$, the interval starts at the $t$-th minus sign and all subsequent positions in it are plus signs. The threshold $W=W_j$ is constant throughout. Suppose the first index with $v(y_j)>W_j$ lies in this interval. Since $y_0=0$, the thresholds are nondecreasing and depth increases by at most one per step, we have $j\ge1$ and $v(y_j)=W+1$.

Put $H=2^{W+1}$ and $S_0(x)=x_1+x_2$. For $a\le i<b'$, step $i+1$ is a copy, so $S_0(x_i)=2S_0(x_{i+1})$. This is why we can include the first position even if it is a minus sign. The path after $b'$ determines the coordinate sums throughout the interval. From (10),

$$
H r_i\le3/16<1/4,\qquad 2H r_i\le3/8<1/2.
$$

Round to the nearest integer, breaking ties upward. Changing the torus representative changes $\lfloor H S_0(x_i)+1/2\rfloor$ by an even integer. A first crossing must have both of the following properties.

1. For $a\le i<j$ both entries of $Hy_i$ are even integers. At $j$ the depth is exactly $W+1$ and $P_jy_j=0$, so the numerators have opposite parity. The error bound above shows that $j$ is the first position in the interval, in increasing index order, at which the rounded scaled sum is odd.
2. The two integer entries of $Hy_j$ modulo $H$ are obtained by rounding the two coordinates of $Hx_j$ separately. Thus the choices to the right of $j$ determine a unique candidate point.

First fix the suffix after the interval to select the position, then fix the remaining choices after that position. Neither operation reveals the first $j$ choices. Write $I_j$ for the event that the suffix after the interval selects position $j$. These events are disjoint. By the exact count the probability of a first crossing in the entire interval is at most

$$
\sum_{j=a}^{b'}\Pr(I_j)2^{-W-1}\le 2^{-W-1}.
$$

We used only event inclusion, without conditioning on a successful collision or on success of the norm estimates. Sum over intervals. For $t<16V$ there are at most $16V$ intervals. Thereafter the probability bound halves every $16$ intervals. The total bound for first crossings is

$$
2^{-V-1}\left(16V+16\sum_{r\ge0}2^{-r}\right)
=(16V+32)2^{-V-1}.
$$

**Keeping the same threshold at the endpoint.** If there has been no crossing, $v(y_s)\le W_s$. If the final depth is $v\in[V+1,W_s]$, (10) allows at most one point in $\Gamma_v$ whose distance from the fixed input $x_s$ is at most $r_s$, since $2r_s<2^{-v}$. Count only a candidate of exact depth $v$. Its probability of being sent to zero is at most $2^{-v}$. Summing over all such $v$ costs at most $2^{-V}$.

In the remaining case $y_s\in\Gamma_V$, whence $d(x_s,\Gamma_V)\le r_s<2^{-W_s-3}$. Since $W_s\ge\lfloor n/32\rfloor$, combining the estimates for prefix norms, interval crossings and the endpoint gives

$$
\Pr\big(d(x_0,0)\le2^{-L}\big)
\le \frac{16V+42}{2^{V+1}}
+\mathbf1_{\{d(x_s,\Gamma_V)\le2^{-\lfloor n/32\rfloor}\}}. \tag{11}
$$

Crucially, the first term is uniform in the lengths of all copy runs. In the sharper version the radius in the indicator can be replaced by $2^{-W_s-3}$. The theorem `TMEquation11.finite_bound` uses this scale.

### 5.3 From collisions to entropy

First bound the number of exceptional grid points in (11) at finite scales. Fix an integer $U\ge1$ and put $R=\lfloor n/32\rfloor$. Choose a sufficiently large fixed $r$ and set $H=J/2^r$. Since $J<2D_1n$, for sufficiently large $n$ we can ensure $3H\le n$ and $8\cdot2^V b^{3H}\le2^R$.

Suppose that for two indices $i,i-u\in I$, subtracting the same translation $w\in\mathbb T^2$ from the corresponding points puts both within the neighborhood of $\Gamma_V$ of radius $2^{-R}$, with $1\le u\le U$. Taking their difference cancels $w$, and multiplying by $2^V$ eliminates the grid points. The second coordinate from Section 3 differs on the torus from $L_J^2/b^i$ by at most $b^{-i}$. Hence

$$
\left\|\frac{2^V(b^u-1)L_J^2}{b^i}\right\|
\le 2^V(2^{1-R}+b^{-i}+b^{-(i-u)})\le b^{-3H}.
$$

This is the integer approximation ruled out in Section 5.1 with $j=i-3H,\ell=3H$. There are only $U$ possible multipliers, so for sufficiently large $J$ no such pair of indices can exist. Each qualifying index together with the next $U$ positions forms an interval disjoint from all the others. There are at most $(J+U)/(U+1)$ qualifying indices.

Choose $1\le i,i'\le J$ independently and uniformly and use the same path. Apply (11) with the translation $w=z_{J,i'}$ in the preceding count. Allowing separately for each index falling outside $I$ gives

$$
\Pr\big(d(x_0,0)\le2^{-L}\big)
\le \frac{6n}{J}+\frac{16V+42}{2^{V+1}}+\frac{J+U}{J(U+1)} .
$$

Let $k\to\infty$ and then $U\to\infty$. The first two terms are at most $6/D_1+C(L+1)2^{-L}$. The estimates are uniform in $\epsilon\in K$.

Conditional on the path, the outputs are independent with the same law $\mu_p$, whose average is $\mu=\mu_{k,\epsilon}$. Put $\delta=b^{-m}$ and $L=\lfloor m\log_2 b\rfloor$. Points at distance less than $\delta$ belong to the same or neighboring cells, so

$$
(\mu\times\mu)\{d<\delta\}
\le9\sum_Q\mu(Q)^2
\le9\,\mathbb E\sum_Q\mu_p(Q)^2 .
$$

The last sum is the conditional probability of sharing a cell, controlled on average by the collision bound above. Along a weakly convergent subsequence the lower-limit inequality for open sets transfers the bound to $\rho\times\rho$. Now let $D_1\to\infty$. Points in a common cell satisfy $d<\delta$, giving (7) after absorbing small $m$ into the constant.

### 5.4 Preserving the first moment while decreasing the second

Here is the argument used in the formal proof of the main theorem. Start with an average of finitely many characters. Pulling it back along matrix paths preserves its mean. Averaging suitable dilations of its frequencies by powers of the base again preserves the mean while reducing the mean square. Together these facts force the original mean to vanish.

**Keep the collision bounds at finite scales.** Write $\mu=\mu_{k,\epsilon}$. For each $V\ge0$, for all sufficiently large $k$ and every $d\ge2^{V+4}$, the $d\times d$ grid satisfies

$$
\sum_Q\mu(Q)^2\le\frac{16V+50}{2^{V+1}},\qquad
(\mu\times\mu)\{\operatorname{dist}\le1/d\}\le
\frac{9(16V+50)}{2^{V+1}}.
$$

For $V=0,1$ the right sides exceed one. For $V\ge2$ take $U=D_1=2^{V+1}$ in Section 5.3, with $J$ the smallest power of two at least $D_1 n$. The first bound follows from the shared-path estimate for a common cell and Jensen's inequality. For the second, use the nine neighboring translations and Cauchy–Schwarz. These are the finite estimates in Lean, with half-open cells also at grid boundaries. Set $V=\lfloor\log_2 d\rfloor-4$, absorbing the finitely many cases below $16$ for the grid denominator $d$ into the constant. Thus for fixed $d$, once $k$ is sufficiently large, any $s$ cells have combined mass at most

$$
O\left(\sqrt{s(1+\log d)/d}\right).
$$

**Simultaneous limits.** Along any sequence of scales tending to infinity, allow $\epsilon$ to vary in $K$. Take limits along a common ultrafilter extending the tail filter, so the backward rules converge coordinatewise. After removing the outermost $t$ levels, denote the limiting Fourier coefficient at $p\in\mathbb Z^2$ by $\phi_t(p)$. Write $e(u)=\exp(2\pi i u)$ and use the characters $e(pz)$. Equivalently, use diagonal subsequence extraction for the countably many coefficients and signs. If the $t$-th backward sign corresponds to $a=\pm2$, Section 3 gives

$$
\phi_t(bp)=\phi_t(p),\qquad
\phi_t(p)=\tfrac12\big(\phi_{t+1}(pA_a)+\phi_{t+1}(pB_a)\big).
$$

Take any list of nonzero integer rows $h_i$, with repetitions allowed, and let $i$ be uniform on the finite nonempty index set. Write

$$
f(z)=\mathbb E_i e(h_i z),\qquad
m_t(f)=\mathbb E_i\phi_t(h_i),\qquad
E_t(f)=\mathbb E_{i,j}\operatorname{Re}\phi_t(h_i-h_j).
$$

In the last expression $i,j$ are independent. This expression is the limiting empirical average of $|f|^2$, so $|m_t(f)|^2\le E_t(f)\le1$. Over the next $s$ steps replace $f$ by $g(z)=\mathbb E_G f(Gz)$ and pass to level $t+s$. The recursion and Jensen's inequality give

$$
m_{t+s}(g)=m_t(f),\qquad E_{t+s}(g)\le E_t(f).
$$

**One contraction.** Suppose the backward rule contains infinitely many complements. This remains true after any finite prefix is removed. Fix $0<\delta\le1$. Section 4.3 gives a constant $C$ such that for every $M=b^m$ we can choose a common number of steps $s$ and delete terms from $g$ of total weight at most $\delta$. Denote the remaining function by $g_0$. Each frequency class modulo $M$ has total weight at most $C/M^2$. Thus $\|g-g_0\|_\infty\le\delta$ and, for each $x\in\mathbb R^2$,

$$
\sum_{a\in\{0,\ldots,M-1\}^2}|g_0((a+x)/M)|^2\le C .
$$

This follows by finite character orthogonality. Expanding the square leaves only congruent frequency pairs, giving at most $M^2$ times the sum of the squared class weights. Choose an integer $L$ with $L\delta^2\ge C$. Among each such set of $M^2$ preimages, at most $L$ satisfy $|g_0|\ge\delta$. Choose $L$ first, then $M\ge4(L+1)^4+4$, and finally the path length $s$.

Consider the $4q$ times $0\le j<4q$ and the grid of denominator $d=RM^{4q}$. Choose $R$ so that the oscillation of $g_0$ over distances at most $1/R$ is at most $\delta$. Mark a cell if its lower left corner $z$ satisfies the threshold at least $3q$ times, where the threshold is $|g_0(M^j z)|\ge\delta$. The number of marked cells is at most

$$
R^2\big((L+1)^4M^2\big)^q.
$$

Start with the grid of denominator $R$ and at each step take all preimages under multiplication by $M$. Assign weight $M^2$ for a threshold hit and one otherwise, multiplying weights along a path. Each step increases the total weight by a factor of at most $(L+1)M^2$, and each marked cell has weight at least $(M^2)^{3q}$. Division gives the bound. By the cell mass estimate at the start of this section, first fixing a sufficiently large $q$ and then taking the sample scale sufficiently large makes the total mass of marked cells at most $\delta$. Indeed, the cell count divided by $d$ is at most $R((L+1)^4/M^2)^q$, which decays faster than the logarithmic factor grows.

For any point $z$ in an unmarked cell, at most three quarters of the times satisfy $|g(M^jz)|\ge3\delta$. The deleted terms account for one error of $\delta$ and displacement inside the cell for another. Put

$$
F(z)=\frac1{4q}\sum_{j=0}^{4q-1}g(M^jz).
$$

On an unmarked cell, set the terms of modulus less than $3\delta$ to zero and apply Cauchy–Schwarz to obtain

$$
|F(z)|^2\le\frac34\,\frac1{4q}\sum_{j=0}^{4q-1}|g(M^jz)|^2+6\delta .
$$

The cost of restoring those terms follows because both averages have modulus at most one. Use $|F|\le1$ on marked cells. Average over the finite sample, pass to the limit and use $\phi_{t+s}(bp)=\phi_{t+s}(p)$ to obtain

$$
m_{t+s}(F)=m_t(f),\qquad
E_{t+s}(F)\le\tfrac34 E_t(f)+20\delta .
$$

We have allowed slack in the constant. The next round uses the full $F$. We delete terms only for the estimate. Every frequency in $F$ is still nonzero.

**Conclusion.** If the mean of a nontrivial character has squared modulus $r>0$, fix $\delta=r/160$. The mean stays constant, so every second moment is at least $r$. Yet the last inequality forces it to decrease by at least $r/8$ per round. This contradicts the initial upper bound of one. Thus every nonzero frequency vanishes when the limiting backward rule contains infinitely many minus signs. We may choose a new grid and path length in each round, with no restriction on the gaps between complements.

## 6. Which frequencies survive at the outer end?

Along any subsequence, pass to a further subsequence with a limiting sign sequence read backward from the outer end, as in Section 3. First consider the two coordinates of the signed square. We say $\rho$ is invariant under translations along the fibers of the sum if it is invariant under $(x,y)\mapsto(x+t,y-t)$ for every $t\in\mathbb T$. Equivalently, the Fourier coefficients at all off-diagonal frequencies $(p,q)$ with $p\ne q$ vanish.

### 6.1 Infinitely many minus signs in the backward limit

The descent argument in Section 5.4 applies to every nonzero integer row. All nonzero Fourier coefficients of such a limit therefore vanish. By uniqueness of Fourier coefficients, the limit is two-dimensional Haar measure. This already covers $\Sigma_R$ at power-of-two lengths in every base. The conditional entropy argument of Section 2 gives the same conclusion.

### 6.2 A final run of copies whose length tends to infinity

**Resonance of the coordinate sum is rare just after a complement.** Write $S_0(x,y)=x+y$ and $e(t)=\exp(2\pi it)$. Fix $h\in\mathbb Z\setminus\{0\}$. For every positive integer $T$ there is a $\delta>0$ such that, whenever $k$ is sufficiently large and level $k-1$ is a complement,

$$
\Pr_{1\le i\le 2^k}\bigl(|e(hS_0(z_{2^k,i}))-1|<\delta\bigr)\le1/T.
$$

This estimate is uniform on $K$. We prove it directly from the finite collision bound at the start of Section 5.4. Fix $l\ge 2$ with $2^l\ge12T$ and use inner length $J=2^{k-l}$. Decompose the final index into an inner index $i$ and $l$ choices. Put $A=3^l\|(h,h)\|_1$. Every possible output row $p=(h,h)G$ satisfies $\|p\|_1\le A$.

Take a large integer $R$ to be specified below. By continuity on the circle choose $\delta>0$ such that $|e(t)-1|<\delta$ implies $\|t\|\le1/R$. For $i\ge R$, (4) shows that resonance implies

$$
\|p z_{J,i}\|\le(1+8A)/R .
$$

First fix the two outermost choices. The first sign is negative, sending $(h,h)$ to $\pm 2h(1,-1)$. After the second step we have a coordinate row multiplied by $4h$ up to sign. By the block-index lemma of Section 4.3 any two distinct continuations give nonparallel rows $p,q$. If both paths resonate, multiplication by the adjugate shows that the input lies near a rational grid point of denominator at most $2A^2$, within distance $2A(1+8A)/R$.

There are finitely many such grid points, independently of $R,k$. For a ball of radius $r$, the square of the fraction of inputs in it is at most the probability that two independent inputs are at distance at most $2r$. By the nine-cell estimate at the start of Section 5.4, choosing $R$ sufficiently large and then $k$ sufficiently large bounds the total exceptional fraction near the grid points by $1/(3T)$. Ignoring $i<R$ costs at most another $1/(3T)$. For every remaining input, each of the four outer choices permits at most one resonant continuation, a fraction at most $4/2^l\le1/(3T)$. Adding the three bounds proves the claim.

**Cancellation along a run of copies.** Suppose the final run has $g\to\infty$ copies, and let $J$ be the word length just after the preceding complement. The complement count tends uniformly to infinity on the compact family, so $J\to\infty$. Fix $p\ne q$. By (5), for each inner index the phases as the copy-block index varies form a geometric progression with ratio $e((q-p)S_0(z_{J,i}))$. Take $h=q-p$ and use the preceding $\delta$ to exclude resonances. The normalized Fourier coefficient has modulus at most

$$
1/T + 2/(2^g\delta).
$$

Let the length tend to infinity, then let $T\to\infty$. Every off-diagonal frequency vanishes, giving invariance under fiber translations.

### 6.3 Finitely many minus signs in the backward limit

Remove a fixed number of outer levels so that the remaining word ends with a run of copies tending to infinity in length. If the backward limit is all plus, remove no levels. By (3) the target is an average of images of a fiber-translation-invariant input under finitely many fixed matrices.

Each coordinate row retains mixed parity along every path, so it can never reach the diagonal. Both marginal distributions are therefore uniform. Moreover, if the last step was a complement, $(1,1)$ first becomes $\pm2(1,-1)$ on every backward path. A further step, if present, gives four times a mixed-parity row, which remains off the diagonal thereafter. Thus **in every limit taken just after a complement, the sum of the coordinates is Haar distributed**. This includes Section 6.1.

If $b=2^a$, write $g=au+r$ with $0\le r<a$. The run of copies multiplies the coordinate sum by $2^g$, and before the run its empirical distribution is exactly invariant under multiplication by $b$. Only finitely many multipliers $2^r$ remain. Each preserves convergence of the pre-run sum to Haar measure. Fiber invariance from Section 6.2 eliminates all off-diagonal frequencies, giving the full Haar distribution. The fixed outer matrices preserve Haar measure. This removes every restriction on copy-run lengths in these bases.

### 6.4 An exact criterion for a general base

Let $g$ count the trailing plus signs among the first $k$ levels and put $J=2^{k-g}$. For all sufficiently large $k$ the inner word ends with a complement. Define a probability measure on the circle by

$$
\chi_{k,\epsilon}=\frac1J\sum_{i=1}^J
\delta_{\{2^g b^{J-i} L_J^2/(b^J-1)\}}. \tag{12}
$$

This is exactly the law of the coordinate sum under $\mu_{k,\epsilon}$. For any fixed nonempty subfamily $E\subseteq K$, **uniform joint convergence of the signed squares to Haar measure along the full sequence $k\to\infty$ is equivalent to uniform convergence of (12) to Haar measure on the circle**.

Necessity follows by taking the sum. For sufficiency, Section 6.2 settles subsequences where the final copy-run lengths tend to infinity. With finitely many minus signs in the backward limit, apply the same hypothesis after removing a fixed outer segment, then restore those levels. Section 6.1 covers the remaining case. We need the hypothesis along all $k$ because truncation changes $k$.

The criterion gives explicit examples with unbounded gaps. At length $J$ just after a complement, let $d_J$ be the reduced denominator of $L_J^2/(b^J-1)$. Suppose along a given observation subsequence that $2^g\equiv b^u v\pmod{d_J}$, where $u\ge0$ and the nonzero integer $v$ ranges over a fixed finite set. Then the coordinate sum tends to Haar measure by invariance under multiplication by $b$. If also $g\to\infty$, we have joint equidistribution along this subsequence. For example, after each complement take $g=J\operatorname{ord}_{d_J}(2)$ copies before complementing again. Here $J\ge4$ and we set the order modulo one equal to one. The denominator $d_J$ is necessarily odd, since

$$
\frac{L_J^2}{b^J-1}=L_{J/2}^2\frac{b^{J/2}-1}{b^{J/2}+1},
$$

and for odd $b$ the denominator on the right is two modulo eight while the numerator is even. Thus $2^g\equiv1\pmod{d_J}$. In every base this gives explicit unbounded copy runs with joint equidistribution at their endpoints. The example gives no control at arbitrary times inside a run.

## 7. Returning to digits and polynomials

### From the two coordinate axes to Theorem 1

We give the argument formalized in Lean. It requires vanishing only on the two coordinate axes. Section 7.1 gives an entropy-rate argument that also handles joint distributions.

**Reading the signed square.** Section 6 covers both types of backward rule. The first coordinate runs through $b^j\xi_M$ for $0\le j<M$. Replacing $\xi_M$ by $\tau^2$ introduces a normalized exponential-sum error of $O_b(1/M)$ for each fixed frequency. Indeed, the initial error is $O_b(b^{-M})$ and the factors $b^j$ sum geometrically. The starting value of the second coordinate differs from $L_M^2/b^M$ by at most $b^{-M}$. In the notation of Section 3,

$$
(D-2)\xi_M-\frac{L_M^2}{D}=-\frac{L_M^2}{D(D-1)^2}.
$$

Thus the same estimate holds for the finite windows in the second coordinate. By Weyl's criterion on the circle, both coordinates have the correct limiting word frequencies in windows of length $M=2^k$. A finite word corresponds to a half-open arc whose two endpoints have Haar measure zero. We allow the real number in the window to vary with $k$.

**An upper bound up to a constant suffices.** Suppose that for each fixed $m$, in all sufficiently long windows every $m$-digit word has frequency at most $Cb^{-m}$, where $C$ is independent of $m$. Fix a target word of length $\ell\ge1$. Subtract $b^{-\ell}$ from its indicator at each starting position, writing the result as $Y_j$. Sum $H$ nonoverlapping tests, for instance $Y_j,Y_{j+\ell},\ldots,Y_{j+(H-1)\ell}$. Under the uniform law on words of length $H\ell$ the second moment satisfies

$$
\mathbb E_{\mathrm{unif}}\left(\sum_{i=0}^{H-1}Y_{j+i\ell}\right)^2\le H.
$$

The cross terms vanish by independence and centering. The word-frequency bound gives an average of at most $CH$ for this square in the actual window. Averaging over starting positions and applying Cauchy–Schwarz bounds the original frequency error by $\sqrt{C/H}+o(1)$, since shifting starting positions costs only finitely many terms at the ends. Let the window length tend to infinity, then let $H\to\infty$.

Any prefix or suffix at least half as long as a power-of-two window inherits an upper bound of the same form. Using the smallest power of two covering the desired length recovers arbitrary prefixes. For a fixed progression step $d\ge1$, restricting to a residue class costs at most another factor depending only on $d$. Space the tests by $d\ell$ and repeat the argument to get the exact limiting frequency on this progression. These estimates are uniform in the particular real numbers in the windows under the stated bounds.

**The linear term leaves only finitely many candidates.** On the real side, clear denominators to write

$$
Dz=Ax+B\tau+C,\qquad z=P(c_b),\quad x=\tau^2,\quad A,B,C,D\in\mathbb Z,\quad AD\ne0 .
$$

Here $D$ is the integer used to clear denominators. Fix a word length $\ell$ and group starting positions by residue modulo $2^\ell$. Since $\ell\le2^\ell$, within any one residue class the signed word has at most four possible segments of length $\ell$. A segment meets at most two aligned blocks, each equal to the first block multiplied by $+1$ or $-1$. Denote the signed base-$b$ integer value of this segment by $S$. For $x,z$ denote the values of the corresponding length-$\ell$ words starting at the same position by $X,W$, respectively. Truncating the identity at the two endpoints gives

$$
AX=DW-BS+b^\ell n-e,\qquad |n|,|e|\le |A|+|B|+|D|.
$$

To see where the two integers come from, let $x_j,z_j$ be the fractional parts after shifting by $j$ places, and let $\tau_j$ be the signed tail after the first $j$ digits, rescaled to start at the radix point. Then $n_j=Ax_j+B\tau_j-Dz_j$ is an integer and $|n_j|\le |A|+|B|+|D|$. Taking $n=n_j$ and $e=n_{j+\ell}$ gives the displayed relation.

Once $W$ and the starting residue are fixed, $X$ therefore has at most $4(2(|A|+|B|+|D|)+1)^2$ possible values, independently of $\ell$. Apply the progression result to $x$ and recombine the residue classes to obtain the constant-factor bound for $z$. One more variance estimate gives normality. The bound is independent of the constant term $C$ and allows the sign of $B$ to change from window to window.

**Integrality and reversal on the low-digit side.** Write $Q(t)=(at^2+dt+c)/q$ with integer coefficients and $aq\ne0$. Put $u_n=\sum_{i<n}\omega_i b^i$. Represent the output by integers $z_n$, requiring for $n\le m$ that $z_m\equiv z_n\bmod b^n$ and that

$$
qz_n\equiv au_n^2+du_n+c\pmod{b^n}.
$$

This is precisely the equation in the inverse limit. A compatible family exists if and only if for every $n$ we have $\gcd(q,b^n)\mid au_n^2+du_n+c$. To prove sufficiency, solve at higher precision and reduce. Choose $v$ so that $\gcd(q,b^v)$ has stabilized. Solve the congruence at precision $n+v$. Any two solutions differ by a multiple of $b^n$, so the reduction to precision $n$ is unique and automatically compatible. This allows $q$ and $b$ to have common factors.

Put $M=2^k$ and $X=b^M$. Since $2(b-1)u_M=X-1-(b-1)t_{M-1}L_M$, clearing denominators gives fixed integers $A,B,C,D$ with $AD\ne0$ such that

$$
D z_M=A L_M^2+B t_{M-1} L_M+C+Xv_M,\qquad v_M\in\mathbb Z.
$$

Divide by $X$, replace $L_M/X$ by $\tau$ and absorb the full $O(1/X)$ error into $L_M^2/X$. This is possible since $A\ne0$. The Weyl estimate for the second coordinate tolerates this error, so the finite-candidate argument still applies to $z_M/X$. Reading the lowest $N$ digits amounts to taking a window of length $M$ and reading its final $N$ digits in reverse. Choose the least power of two $M\ge N$. The suffix estimate and the bijection reversing words give the desired frequencies. Starts whose words cross the window boundary affect the frequency by at most $(\ell-1)/N$.

**Uniformity.** If the error for some fixed word did not tend uniformly to zero on the compact family, we could choose a sequence of violating lengths and rules. The proof has allowed the rule to vary with the sample from the outset, so it applies to this sequence too, a contradiction. This proves both marginals in Theorem 1.

### 7.1 Using entropy rate to remove linear terms and denominators

Let $X$ denote the variable in (2) with the polynomial values replaced by $\tau^2,\zeta^2$. Let $Y$ correspond to $c_b,c_b^*$ and $Z$ to the original polynomial values. Choose $j$ uniformly and take any joint weak limit of the three variables, still denoted by $X,Y,Z$. Simultaneous multiplication by $b$ shifts the index by one, so the joint limit is stationary. By Section 3, for $M=2^k$ the variable $X$ has the same weak limits as the periodic coordinates.

**The linear term has zero entropy rate.** For a word length $l$ choose a power of two $m$ with $l\le m<2l$. Each aligned block of length $m$ is the first block or its complement. Across the entire family there are at most $m$ possible first blocks. A word of length $l$ lies in two consecutive blocks, giving at most $4m^2$ possibilities over the family after accounting for offsets. Reversing the word does not affect this count. Ignoring indices $j<l$, the two coordinates together occupy $O(l^4)$ cells. The closure meets at most the same order of cells, so $H_l(Y)=O(\log(l+1))$.

Clearing denominators yields nonsingular integer diagonal matrices $D,A$ and an integer diagonal matrix $B$ such that the joint limit satisfies

$$
DZ=AX+BY\quad\text{on the torus}.
$$

Indeed, $\tau,\zeta$ are rational affine functions of the respective linear variables. Integer constants disappear on the real side. On the low-digit side they vanish in probability by $\|\pi_j(r)\|\le|r|b^{-j}$. The map $\pi_j$ respects addition and integer multiplication on the torus.

If $X$ is Haar, so is $AX$. Given the cells containing $Z,Y$ at depth $l$, the expression $DZ-BY$ meets only a bounded number of cells at that depth. Hence

$$
2l=H_l(AX)\le H_l(Z)+H_l(Y)+O(1).
$$

Therefore $Z$ has full entropy rate and is Haar. The reverse implication follows in the same way from $DZ=AX+BY$. For a single coordinate replace $2l$ by $l$ throughout. To study the real side alone, take $Q(t)=t^2$ so that every rule meets the integrality requirement. Thus the criterion of Section 6.4 is necessary and sufficient for any fixed admissible polynomial pair as well. Uniformity in the criterion and in the joint distribution must refer to the same subfamily satisfying low-digit integrality.

This argument also allows translation on either side by a term whose stationary limits have entropy rate zero. In particular, we may add the number represented by any fixed digit sequence of subword complexity $\exp(o(l))$ in the corresponding base. The addition includes carries.

Independence can also be proved using only finite blocks. Let $U$ be a process of independent uniform digits with entropy $d$ per step and $V$ a zero-entropy process, jointly stationary with the first. For fixed block length $m$ and any $k$, the chain rule for conditional entropy and stationarity give

$$
dkm-H(V_1^{km})\le H(U_1^{km}\mid V_1^{km})
\le kH(U_1^m\mid V_1^m)\le kdm.
$$

Divide by $k$ and let $k\to\infty$. We obtain $H(U_1^m\mid V_1^m)=dm$. All pairs of equal-length prefixes are independent, hence so are the two processes.

### 7.2 Arbitrary prefixes and equal-length codes

Testing grid cells gives marginal word frequencies at power-of-two lengths. On the low-digit side read the reversed word, ignoring at most one word length of boundary positions. The empirical shift measure at length $N$ is dominated by twice that for the same rule at length $2^{\lceil\log_2N\rceil}$. Every prefix limit is stationary and dominated by twice the uniform Bernoulli measure. Ergodicity forces it to be the uniform Bernoulli measure. If uniform convergence failed, one could select rules and lengths with errors bounded away from zero and take a subsequence to get a contradiction. This argument is used only for the two marginals.

In base $b$ replace $0,1$ by distinct digit blocks of common length $t$ and values $u,v$. The real number becomes $u/(b^t-1)+(v-u)c_{b^t}$. On the low-digit side, evaluating each block from low to high gives $u/(1-b^t)+(v-u)c_{b^t}^*$. Composition still yields a rational quadratic polynomial. On each side normality in base $b^t$ implies normality in base $b$ by grouping starting positions modulo $t$.

### 7.3 Which directions are always safe?

For any two-dimensional limit of the signed squares, take a nonzero integer row and divide out its largest common power of two, writing the result as $(x,y)$. The projection is Haar in every base unless $x,y$ are both odd and $x\equiv y\pmod4$. Section 6 handles mixed parity. If both coordinates are odd but differ modulo four, one step followed by division by two gives mixed parity, and the initial direction itself is off the diagonal. For example, the difference of the coordinates is always uniform.

The exceptional condition characterizes exactly the directions that some finite path can send to the diagonal. When two odd coordinates agree modulo four but are unequal, retain the coordinate $w$ of smaller absolute value. One step and division by two give $\pm w$ and $(x+y)/2$ in the order determined by the branch. Choose the sign so that the two remain congruent modulo four. The maximum absolute value decreases strictly, so the diagonal is eventually reached. This establishes algebraic reachability only. It supplies no counterexample to normality.

For a nonzero row $h$ acting on the polynomial pair, let $d$ be the least common multiple of the two diagonal entries of $D$ and test the integer row $d h D^{-1}A$. If it is safe, the identity $d hZ=(d h D^{-1}A)X+(d h D^{-1}B)Y$ and the one-dimensional entropy argument of Section 7.1 imply that $hZ$ is uniform.

## Appendix A. Small shifts and more general lengths for joint equidistribution

In A.1 and A.2 fix $R$ and take rules in $\Sigma_R$. Section A.3 separately treats bounded shifts on arbitrary $K$. For $H=2^k$ and integer $u=o(H)$, choose $j$ uniformly in the overlap where both indices are valid. We first show that for fixed linearly independent integer rows $h_1,h_2$ the pair

$$
(h_1 z_{H,j},h_2 z_{H,j+u})
$$

converges in distribution to two-dimensional Haar measure. We cannot assume that the two torus points are independent. The assertion includes $u=0$.

### A.1 Spreading of the full matrix

Write $b^m=2^e q$ with $q$ odd. For any sufficiently long fixed admissible sign sequence we prove

$$
\max_C\Pr(G\equiv C\bmod b^m)
\ll_b 2^{-(2+1/R)e}q^{-3}
\le C_b b^{-(2+1/R)m}. \tag{13}
$$

Condition on the $e$ choices at each end. For the middle segment, Section 4.3 bounds the joint probability of any first row modulo $2^e$ and full matrix modulo $q$ by $O_b(2^{-2e}q^{-3})$. The starting row supplied by the left end has mixed parity. In the fixed $e$ steps on the right each step has at most two row preimages and the odd component is permuted. The conditional probability is therefore $O_b(2^{-e}q^{-3})$. When $e=0$ this proves the claim.

Hitting a given matrix forces the rightmost $e$ choices uniquely by the direction of the first row, at a cost of $2^{-e}$. The left end must satisfy a separate independent restriction. For the column $G(1,1)^{\mathsf T}$ take the ratio $r$ of its two odd coordinates modulo $2^e$. The two updates from right to left are

$$
F_a(r)=1+ar,\qquad L_a(r)=r/(r+a).
$$

Under the same update, the 2-adic valuation of a nonzero difference increases by one, so the final ratio depends only on the leftmost $e$ choices. Every odd input becomes three modulo four after one step, and after two steps it equals $1+3a$ modulo eight, with $a$ the parameter of the second step. Both assertions are branch-independent since every odd number is its own inverse modulo eight. If $a=-2$, then

$$
F_a(r)-L_a(r)=\frac{-2(r-1)^2}{r-2}
$$

has 2-adic valuation exactly three when $r\equiv3\pmod4$.

In the leftmost $e$ positions let only the choices at negative signs with $i\le e-3$ vary, fixing all others. If two choice sequences first differ from the left at $i$, there are at least two steps to its right. The two incoming ratios agree modulo eight. Applying the same branch to such inputs gives a difference divisible by $16$, so it cannot cancel the valuation-three difference between the branches. After the remaining $i-1$ steps to the left, the valuation is $i+2<e$. These choices thus produce distinct ratios. The probability of the required ratio is at most $2^{-\max(0,\lfloor(e-3)/R\rfloor)}$. Each endpoint condition uses only its own choices. Multiplying the uniform conditional bound for the middle segment by these two probabilities proves (13).

### A.2 Full-rank frequencies

Consider all the four-dimensional limits of $(z_{H,j},z_{H,j+u})$ described above. Both two-dimensional marginals are Haar. Fix the outer $s$ levels. Only $O(2^s|u|)$ indices put the two points in different subblocks. After removing these indices every subblock has the same overlap length. Passing to the limit in (4) gives the common input of (3) with matrices $\operatorname{diag}(G,G)$. The inner shift remains negligible relative to the block length.

Let $\mathcal F$ consist of frequencies for which the matrix $W$ formed by stacking the two rows has full rank. The action $W\mapsto WG$ preserves rank. For fixed $W$ the adjugate formula modulo $b^m$ gives at most $|\det W|^4$ preimages per image. Estimate (13) thus gives the parameters $d=4,\beta=2-1/R$ of Section 2. Any stationary probability dominated by a finite multiple of a limiting measure has both marginals dominated by finite multiples of Haar measure. Both marginals are therefore Haar and the entropy rate is at least two. With $\alpha=2$ the criterion gives vanishing at every full-rank frequency.

For any linearly independent $h_1,h_2$, when both Fourier parameters are nonzero the resulting frequency has full rank. When only one is nonzero, use the Haar marginal. This proves the desired two-dimensional assertion.

### A.3 Assembling fixed multiples from small shifts

**Pairwise equidistribution across distinct blocks.** Fix $r$, distinct block indices $0\le i,j<2^r$ and $H=2^k$. Take any two fixed mixed-parity rows $p,q$. Under the restrictions $1\le t\le H$ and $1\le t+u\le H$ choose $t$ uniformly. Then the pair

$$
\left(pz_{2^rH,iH+t},\ qz_{2^rH,jH+t+u}\right)
$$

converges to two-dimensional Haar measure, uniformly over the indicated family of rules, in either of the following cases.

- The rules belong to $\Sigma_R$ and $u=o(H)$.
- The rules belong to a subfamily of any $K$ as above, (12) converges uniformly to Haar along all $k$, and $u=O(1)$. This includes every case where $b$ is a power of two.

Indeed, (4) replaces the pair by $pG_i z_{H,t},qG_j z_{H,t+u}$ with mean error tending to zero. By the block-index lemma the two rows have nonzero determinant, and only finitely many pairs of rows occur. Apply A.2 in the first case. In the second case only Section 6 is needed. If $u\ge0$, then $z_{H,t}=b^u z_{H,t+u}$. Thus we have two integer linear images of the same asymptotically Haar point, with the first row multiplied by $b^u$ and the determinant still nonzero. For $u<0$ exchange the two points. Removing boundedly many endpoints does not affect the limit, and there are only finitely many multipliers. This second argument does not use A.1.

The conclusion is pairwise. Even at $u=0$, three outputs may come from the same two-dimensional point and satisfy a nontrivial integer linear relation.

**Assembly.** In the respective shift ranges above, let $N=nH+u$ with $n$ any fixed positive integer. Choose a fixed $r\ge1$ with $2^r>n$ and put $M=2^r H$ and $d=2^r-n>0$. Write $j=iH+t$ with $0\le i<n$. Retain terms satisfying $1\le t\le H$ and $1\le t-u\le H$, losing $O_n(|u|)$ indices. Then

$$
M-N+j=(i+d)H+t-u.
$$

In the large block of length $M$, take the first coordinate at index $M-N+j$ and the second at index $j$. Up to a mean error tending to zero, this gives the target signed-square pair at length $N$. The block indices $i+d$ and $i$ are distinct. Taking $p=(1,0),q=(0,1)$, the pairwise conclusion just proved gives convergence to Haar in each block. Mix the blocks and apply Section 7.1 to complete Theorem 2.

Likewise, for any length sequence for which joint equidistribution has been proved, one may restrict to any contiguous index interval occupying a proportion bounded away from zero. The interval limits remain stationary and dominated by a fixed multiple of Haar measure. The original pairing is kept unchanged.

## Appendix B. Quantitative arithmetic separation for bounded gaps

Suppose $\epsilon\in\Sigma_R$. For every nonzero integer $n$ we have

$$
\|n\tau^2\|\gg_{b,R}|n|^{1-5\cdot2^R}. \tag{14}
$$

Choose a sufficiently large constant $K_b>b$ and let $l_0$ be the smallest nonnegative integer with $b^{2^{l_0}}\ge K_b|n|$. In the interval $l_0,\ldots,l_0+R-1$ choose $l$ with $\epsilon_{l+1}=-1$. The quantity $X$ in (8) satisfies

$$
K_b|n|\le X<(K_b|n|)^{2^R}.
$$

Choose $K_b$ so that $|n(B\tau^2-A)|<1/2$. Since $A,B$ are integers,

$$
B\|n\tau^2\|\ge\|Bn\tau^2\|=|n|\,|B\tau^2-A|\gg_b |n|/X .
$$

Combining this with $B\ll_b X^4$ proves (14).

Let $\mathcal L_M(h,\epsilon)$ denote the longest run from Section 5.1. If its length is $L\ge3$, take the largest power of two at most $L/3$, denoting it by $H$. Then $L/6<H\le L/3$. Adjacent aligned blocks give (9) with $r=\log_2(M/H)$. Put $n=h\det W$ and $T_0=|h|3^{2r}$, so $1\le|n|\le T_0$. Comparing (9) and (14) yields $b^H\ll_{b,R}T_0^{5\cdot2^R}$ and hence

$$
\boxed{\mathcal L_M(h,\epsilon)\ll_{b,R}1+\log M+\log|h|.}
$$

This also controls arbitrary periodic segments. Suppose the lowest $M$ digits contain a segment of length $L>p$ and period $p$. Multiplication by $b^p-1$ subtracts the original number from a shifted copy. The overlapping $L-p$ digits agree position by position, so a borrow from below can only make the whole overlap consist of zeros or of the digit $b-1$. Thus $L\ll_{b,R}1+p+\log M+\log|h|$. These bounds give no rate of convergence for normality.

## Appendix C. Finite word counts in place of conditional entropy extraction

This appendix gives an alternative proof for both applications of Section 2. Keep conditions 2 and 3 and replace condition 1 by the following bound on the sum of squared cell masses. For each fixed $\rho\in\mathcal K$ assume

$$
\sum_{Q\text{ at depth }N}\rho(Q)^2\le b^{-\alpha N+o_\rho(N)}.
$$

In Section 5 we may take $\alpha=1$ by (7). The four-dimensional distributions of Appendix A have two-dimensional Haar marginals, so each cell has mass at most $b^{-2N}$ and we may take $\alpha=2$. The argument uses neither conditioning on an infinite tail nor optimization over stationary submeasures.

**Finite word lemma.** Let the alphabet have $B$ letters. Read $k$ letters from right to left. Given the external suffix and all letters already read, we may list at most $L$ candidates, where $1\le L\le B$. Let $M$ count the misses. For a fixed external suffix the number of words with $M\le u$ is at most

$$
(2L)^k (B/L)^u .
$$

Give a hit weight $B$ and a miss weight $L$. Extending any suffix by one letter increases the total weight by a factor of at most $BL+L(B-L)\le2BL$. A word with at most $u$ misses has weight at least $B^k(L/B)^u$. Division proves the bound. The prediction rule may adapt to the suffix already read.

**Increasing the mass by induction.** Let $P(a)$ be the following property. For any target $\rho$, finite $F\subset\mathcal F$ and $\delta>0$, there exists a submeasure $\gamma\le\rho$ of mass exactly $a$ whose Fourier coefficients on $F$ have modulus at most $\delta$. We do not require $\gamma$ to be stationary. Clearly $P(0)$ holds. Fix $\beta<r<\alpha$ and put $c=(\alpha-r)/(4(d-r))$. We will deduce from $P(a)$ the stronger assertion $P(a+(1-a)c)$ whenever $a<1$.

Choose $\eta,m$ and the common representation as in Section 2, choosing the finite tail length $l$ last so that the Fourier bound there is below $\delta/2$. Take $m$ large enough that $\log_b(2)/m<(\alpha-r)/4$. Put $B=b^{dm},L=\lfloor b^{rm}\rfloor$.

Regard a word of depth $km+l$ as $k$ letters of length $m$ and an external suffix of length $l$. For any prediction rule as above, the number of words with at most $\lfloor2ck\rfloor$ misses is at most

$$
b^{dl}(2L)^k(B/L)^{\lfloor2ck\rfloor}.
$$

Since $L\le b^{rm}$ and $2c<1$, taking the base-$b$ logarithm and dividing by $km+l$ gives an upper limit at most $r+2c(d-r)+\log_b(2)/m<\alpha$. By Cauchy–Schwarz and the squared cell mass bound for the input $\rho_s$, taking $k$ sufficiently large ensures that **simultaneously for every prediction rule** these words have total input mass at most $(1-a)/4$. Only one input has been fixed, so the remainder need not be uniform over the family.

Only now apply to $\rho_s$ the assertion $P(a)$, testing all frequencies $b^{jm}hG$ for $0\le j<k$, $h\in F$ and every $G$ in the support, with tolerance $\delta/2$. Denote the resulting submeasure by $\gamma_0$ and put $\nu_0=(\rho_s-\gamma_0)/(1-a)$. Average the pushforwards of each measure under $T^{jm}$ over the indicated indices, obtaining $\gamma,\nu$. We use only stationarity of the input $\rho_s$, which gives $\gamma+(1-a)\nu=\rho_s$. The Fourier coefficients of $\gamma$ at each $hG$ remain small.

Compute the conditional probabilities of Section 2 under $\nu$ and list as candidates the letters of conditional probability greater than $b^{-rm}$. Predicting each letter uses only the $l$ digits to its right, so this is a valid adaptive rule. Under $\nu_0$ the probability of at most $2ck$ misses is bounded by $1/4$. By the definition of the shift average, the probability under $\nu$ of missing the first block is exactly the expected fraction of misses under $\nu_0$, hence at least $(3/4)2c\ge c$.

Scale down the restriction to misses to mass $c$ and call it $\sigma$. The finite Fourier estimate in Section 2 uses only the conditional probability bound on the retained part, so it still applies. Indeed, first restrict $\nu$ to the miss event and then scale by a constant at most one. This can only decrease the terms in the bound. Thus $\mathbb E G_*(\gamma+(1-a)\sigma)\le\rho$ gives the desired mass and error. Iteration gives $a\to1$. The target's coefficients on $F$ then have modulus at most $\delta+1-a$, proving the claim.

## Open questions

For general bases and unbounded gaps, the multiplier $2^g$ in (12) may be arbitrarily large. Weak convergence alone does not control frequencies that grow with the scale. In this case we obtain the marginals and a criterion for the joint distribution. Appendix A also leaves arbitrary varying length ratios untreated.

For $d\ge3$ the section operators still act between modules spanned by $z^j f_\epsilon^d$ for $0\le j<d$, of rank $d$. Higher-dimensional substitutes are needed for the two-dimensional recovery of directions, the probabilities of hitting zero and the joint spreading estimates. Finite dimensionality alone does not establish normality of higher powers.

## Scope of the Lean verification

Theorem 1 has been verified with Lean 4.37.1 and Mathlib v4.37.1. The function `TMGenerator.stage` recursively concatenates the words in the introduction, with `true` denoting a complement. Both sides test every one of the first $N$ starting positions, allowing overlaps. Specifying both length and value preserves leading zeros.

| Lean declaration | Statement |
|---|---|
| `TMMain.generated` | For a rational polynomial of degree exactly two, the value is normal if and only if complements occur infinitely often. |
| `TMMain.square`, `TMMain.classical_square` | The equivalence for squares and the classical Thue–Morse special case. |
| `TMMain.uniform_iff`, `TMMain.count_iff` | Uniformity for arbitrary families on the real side, characterized by closure and by complement counts. |
| `TMFull.marginals` | Both uniform word-frequency statements of Theorem 1 and the low-digit integrality criterion. |
| `TMLowIntegral.criterion`, `TMLowIntegral.unique` | Existence of compatible low-digit solutions and uniqueness modulo each power of the base. |
| `TMFull.low_square` | An explicit representative for the low-digit square and its overlapping word frequencies. |

On the low-digit side we use compatible integer representatives modulo $b^n$ as in Section 7. The development verifies this inverse-limit formulation directly. It does not separately formalize the identification with the corresponding subring of the product of $p$-adic fields. The frequency projection in Section 4.3, the sublinear bound in Section 5.1, the deduction of the collision estimates from the actual periodic coordinates and the logarithmic bound in Appendix B all have corresponding formal proofs.

**Verification covers the stated Lean propositions.** The formal proof of Theorem 1 follows Section 5.4 and the beginning of Section 7. Theorem 2, the alternative conditional entropy argument and the full extension in Appendix A still require independent scrutiny. Verifying both marginals does not determine their joint distribution. The project includes a statement check (`Acceptance.lean`), a verification script (`verify.py`) and an audit log (`verification.log`).

## Reproducible finite checks

The accompanying scripts use the standard library of Python 3.10 or later and require no external data. They check the local polynomial identities, readings of adjacent blocks, reachability for 13 small moduli and the probabilities of sending grid points to zero through depth six. They also check (5) by clearing denominators in 95,550 cases, enumerate all 87,380 pairs of sign and choice sequences of lengths one through eight to check the two directional restrictions in Appendix A, and test the primitive rows of Section 7.3 with both coordinates of absolute value at most 63. A second script checks 288,672 determinant valuations over all sign sequences of lengths one through five, distinct block indices and ordered pairs chosen from four mixed-parity rows. These finite tests can reveal sign and indexing errors. They do not verify infinite limits.

---

Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please credit the [project contributors](../README.md#license).
