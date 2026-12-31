# Least pentagon denominators for the 16 values in $T_1$

Run `python3 denominators.py` in this directory (Python 3.10+, standard library).
The script reads [denominators.tsv](denominators.tsv), prints the table below
and ends with `Verified 48 minima.` It works offline and uses only integers.
These finite computations run independently of Lean. At $t=358$ a [separate Lean proof](../Verification/Grid358/README.md) establishes the JN and mirror minima and checks both witnesses.

A pentagon here is a simple five-cycle in the distance graph on $\mathbb Q^3$.
Its five vertices are distinct, with squared distance $t$ between cyclic neighbors.
Translate one vertex to zero. The **denominator** is the least positive integer
$D$ clearing all coordinates, equivalently all step coordinates. Changing the
anchor preserves it. We minimize over all placements, allowing cyclic relabeling.

* **free** imposes no symmetry.
* **JN** requires $P_2$ and the midpoint of $P_1,P_3$ to lie in the perpendicular
  bisector plane of $P_0,P_4$. This is [Joe and Noble, p. 10, Step 1 and Question 3](https://arxiv.org/pdf/2303.09513#page=10).
* **mirror** requires reflection in that plane to take every $P_i$ to $P_{4-i}$,
  as in [the construction in §2](../Paper/Pentagons.pdf#page=2).

| $t$ | free | JN | mirror |
|---:|---:|---:|---:|
| 22 | 3 | 3 | 3 |
| 58 | 3 | 17 | 17 |
| 70 | 3 | 15 | 15 |
| 82 | 3 | 5 | 5 |
| 142 | 3 | 15 | 15 |
| **190** | 3 | **11** | 85 |
| 298 | 3 | 21 | 21 |
| 330 | 3 | 45 | 45 |
| **358** | 3 | **3** | 33 |
| 382 | 3 | 23 | 23 |
| 478 | 3 | 21 | 21 |
| 658 | 3 | 21 | 21 |
| 742 | 3 | 75 | 75 |
| 862 | 3 | 15 | 15 |
| 1222 | 3 | 15 | 15 |
| **1978** | 3 | **15** | 105 |

The three highlighted rows are exactly where the two symmetry minima differ.
Each [TSV](denominators.tsv) row lists the minima it attains and five **integer numerators** in
cyclic order. For $t=22$ divide the following points by three.

```text
(0,0,0)   (-14,1,1)   (-9,3,14)   (-4,16,16)   (6,9,9)
```

The [earlier example](pentagons.tsv) with denominator 33 remains valid.
The checker verifies the anchor, distinctness, all ten point pairs (including
absence of chords), and the indicated symmetry equations. It checks that
the gcd of $D$ and all numerator entries is one.

## Seeing the difference

The [offline comparison](Grid.html) reads the same 33 witnesses from its embedded copy of the TSV. For each of the three highlighted rows, the JN witness has a half-turn about the line through $P_2$ and the midpoint of $P_0,P_4$. This line also contains the midpoint of $P_1,P_3$. The [lattice paper, §§12 and 14](https://isitsolved.com/journal/2612.02143/five-diagonals-and-the-symmetries-of-lattice-pentagons) explains the two kinds of symmetry.

For a direct check, let $c=(P_0+P_4)/2$, $a=P_2-c$ and $e=P_4-P_0$. Write $x=P_i-c$ and use the actual rational coordinates. The half-turn and plane reflection send $P_i$ respectively to

$$
c+2a\frac{a\cdot x}{a\cdot a}-x,\qquad
c+x-2e\frac{e\cdot x}{e\cdot e}.
$$

The first expression gives $P_{4-i}$ at all five indices in each of these three examples. For the second, the table gives the squared distance between the image of $P_1$ and $P_3$. A reflection in the designated plane would require zero. Checking all five choices of the distinguished edge rules out the other bisector planes as well.

| $t$ | JN witness denominator | Squared discrepancy |
|---:|---:|---:|
| 190 | 11 | $74649600/278179$ |
| 358 | 3 | $141376/14499$ |
| 1978 | 15 | $11587216/9675$ |

The calculation concerns these particular placements. The lower bounds below address all possible placements with a smaller denominator.

## Why the searches suffice

In numerator coordinates set $n=tD^2$, $P_0=0$, $P_4=e$, and write the four
steps from $0$ to $e$ as $f,g,l,k$. Each has squared norm $n$, as does $e$.
Only odd $D$ need testing. For even $D$, each step has squared norm divisible
by four, forcing its three coordinates even. We could then halve $D$.

**Free.** These $t$ form $T_1$ of [Brouwer, Joe and Noble, Theorem 3 and Table 3](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=8).
The authors [explicitly note on page 14](https://math.colgate.edu/~integers/a5Proc23/a5Proc23.pdf#page=14)
that $C_3(9t)=5$ throughout $T_1$. For $t=22$, their Theorem 4 gives
$C_3(22)=9$ by a parity and congruence argument. At $D=1$ our script
independently excludes all 16 cases. It lists all steps
by enumerating $0\le x\le y\le z$ with $x^2+y^2+z^2=t$, then restoring signs
and permutations. These symmetries let us keep $e$ sorted and nonnegative.
For each such $e$ the set of all two-step sums (including repeats) contains
no pair $w,e-w$. This excludes even a closed five-step walk.
The TSV supplies the upper bound three.

**Symmetries.** The exclusions below use the geometry of
[Five diagonals and the symmetries of lattice pentagons, Theorem C and §§9, 12, 14](https://isitsolved.com/journal/2612.02143/five-diagonals-and-the-symmetries-of-lattice-pentagons).
Only necessary tests are used. Existence always comes from the coordinates.
The JN equations say $e\cdot f=e\cdot k$ and $e\cdot g=e\cdot l$.
Thus a mirror occurs precisely when $f+k$ is parallel to $e$, by the reflection
formula $X\mapsto X+(1-2e\cdot X/n)e$.

**Shared residue test.** Both searches require perpendicular rational vectors
of squared norms $t,R$. The first is $e/D$. Fix an integral vector $E$ of
squared norm $t$ from the free search. If $e/D\ne E$, reflection in the plane
through zero normal to $e/D-E$ sends $e/D$ to $E$ rationally. For each odd prime $p\mid tR$,
choose a coordinate $i$ with $c=t-E_i^2$ nonzero modulo $p$. Otherwise
$2t\equiv0$ and all $E_i\equiv0$ modulo $p$, contradicting squarefreeness of $t$.
For the $i$th unit vector $w$, the vectors $E\times w$ and $E\times(E\times w)$
form an orthogonal basis of $E^\perp$ with squared norms $c,tc$. Hence
$R=c(x^2+ty^2)$ for rational $x,y$.

Write $R=p^j u$ with $p\nmid u$. If $p\nmid t$ and $j$ is odd, the two terms
must cancel at their lowest power of $p$, so $-t$ is a square modulo $p$.
If $p\mid t$, their nonzero terms have exponents of opposite parity and
$c\equiv-E_i^2$. The leading term requires $-u$ for even $j$, or
$-u(t/p)$ for odd $j$, to be a square modulo $p$.

**Mirror.** Put $m=t/2$ and $h=e\cdot f$. The reflection gives $f+k=2he/n$,
so $f\cdot k=h^2/(mD^2)-n$ is integral. First $D\mid h$, then $m\mid h/D$
by squarefreeness. The same holds for $g,l$. Thus with $a=h/(mD)$ we have

$$
f,k=\frac{a}{2D}e\pm u,\qquad g,l=\frac{b}{2D}e\pm v,\qquad
u,v\perp e,\quad a+b=D.
$$

Name the odd numerator $a$ by exchanging pairs if needed. The bounds
$|a|,|b|\le 2D$ give $-D\le a<2D$. Set $A=4D^2-a^2$, $B=4D^2-b^2$.
Then $|u|^2=mA/2$, $|v|^2=mB/2$ and $e\times u/(mD)$ has squared norm
$R=A$. Also $c=u\cdot v=f\cdot g-mab/2$ is integral and

$$
\det(e,f,g)^2=n(m^2AB/4-c^2).
$$

Any prime dividing $m$ but not $c$ would occur to odd exponent on the
right. Thus $c=mq$. Removing the square $(mD)^2$ leaves $t(AB/4-q^2)$
a square. As $t$ is squarefree, $AB/4=q^2+tz^2$ for integers $q,z$.
Test every $z\ge0$ with $tz^2\le AB/4$, including zero. No coprimality is
assumed. At $t=358$ the mirror has $D=33$ and, after exchanging pairs,
$a=55$, so $\gcd(a,D)=11$.

**JN without a mirror.** Put $A=f+k$, $B=g+l=e-A$. Now $e,A$ are independent.
By equal lengths and the JN equations, $f-k$ and $g-l$ are perpendicular to
both. For a primitive integral vector $h$ along $e\times A$ write

$$
f-k=ah,\quad g-l=bh,\quad e\times A=ch,\qquad a,b,c\in\mathbb Z,\quad c\ne0.
$$

Since $e\equiv(a+b)h$ modulo two and $e$ has two odd coordinates, $a+b$ is
odd and $R=|h|^2=2d$ with $d$ odd. We have $|A|^2=4n-2da^2>0$ and likewise
for $B,b$. Using $2e\cdot A=n+|A|^2-|B|^2$ in
$|e\times A|^2=n|A|^2-(e\cdot A)^2$ gives

$$
2dc^2=4n^2-2nda^2-\big(n/2+d(b^2-a^2)\big)^2.
$$

Thus $d\mid15(n/2)^2$. Exchanging $A,B$ and taking absolute values allows
$0\le a<b$ with opposite parity and $db^2<2n$. The script tests every such
divisor and pair for a positive integral square $c^2$ after the residue test.
For each $t$ the script first finds the least odd $D$ passing the mirror tests
up to the mirror witness. It then tests the nonmirror case for smaller odd $D$
until a candidate survives or the range is exhausted. In all 16 cases the
resulting lower bounds match the verified witnesses.
