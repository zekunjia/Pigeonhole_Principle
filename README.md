# Definable colorings and injections in arithmetic

These Lean 4 proofs compare finite Ramsey principles, pigeonhole principles, and the first-order consequences of relative 2-randomness in models of arithmetic.

## Notation and principles

Let $`m,r\in\mathbb N_{>0}`$ and let $`M`$ be a model of arithmetic. In $`\mathsf{FRT}^r_k`$, $`k\in M`$ and $`k>0`$. Formula classes are strictly prenex, and parameters are finite tuples from $`M`$.

| Notation | Meaning in $`M`$ |
| --- | --- |
| $`\mathsf{WPHP}(\Sigma_m)`$ (weak pigeonhole principle for $`\Sigma_m`$ formulas) | For every $`b\in M`$ with $`b>0`$, no $`\Sigma_m`$ formula with parameters defines an injection $`[0,2b)_M\to[0,b)_M`$. |
| $`\mathsf{GPHP}(\Sigma_m)`$ (generalized pigeonhole principle for $`\Sigma_m`$ formulas) | For every $`\Sigma_m`$ formula $`\theta`$ and every $`c\in M`$, there is $`b\in M`$ such that no parameter instance of $`\theta`$ defines an injection $`[0,b)_M\to[0,c)_M`$. |
| $`\mathsf{CARD}(\Sigma_m)`$ (cardinality principle for $`\Sigma_m`$ formulas) | For every $`c\in M`$, no $`\Sigma_m`$ formula with parameters defines an injection from all of $`M`$ into $`[0,c)_M`$. |
| $`\mathsf{FRT}^{r}_{k}(\Sigma_m)`$ (finite Ramsey principle for $`\Sigma_m`$ formulas, arity $`r`$, and $`k`$ colors) | For every $`\Sigma_m`$ formula $`\theta`$ and every $`a\in M`$, there is $`b\in M`$ such that every parameter instance of $`\theta`$ defining a $`k`$-coloring of the $`r`$-element subsets of $`[0,b)_M`$ has a coded homogeneous set of size $`a`$. |
| $`\mathsf{FRT}^{r}(\Sigma_m)`$ | $`\mathsf{FRT}^{r}_{k}(\Sigma_m)`$ for every positive $`k\in M`$. |
| $`I\Sigma_m`$ | Induction for $`\Sigma_m`$ formulas with parameters. |
| $`B\Sigma_m`$ | Collection for $`\Sigma_m`$ formulas with parameters. |

The main Ramsey table and the results on concentration and colorings use the language $`\lbrace 0,1,+,\cdot,x\mapsto2^x,\leq\rbrace`$. The ordinary-language Ramsey variants below use $`\lbrace 0,1,+,\cdot,\lt \rbrace`$. The declarations in “First-order consequences of randomness” use $`\lbrace 0,1,+,\cdot,\leq\rbrace`$.

## Finite Ramsey results

Fix $`n\in\mathbb N_{>0}`$.

| Statement | Lean declaration |
| --- | --- |
| There is a countable $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ with $`K\models\neg\mathsf{FRT}^{2}_{2}(\Sigma_{n+1})`$. There are a $`\Sigma_{n+1}`$ formula $`\theta`$ and a nonstandard $`a\in K`$ such that, for every $`b\in K`$, there is $`p\in K`$ for which $`\theta_p`$ defines a transitive two-coloring of the pairs from $`[0,b)_K`$ with no coded homogeneous set of size $`a`$. | `Pigeonhole_Principle.exists_weakPigeonhole_without_pairRamsey_fixed_sequence` |
| There is a countable $`K\models I\Sigma_n+\mathsf{FRT}^{2}(\Sigma_{n+1})`$ with $`K\models\neg\mathsf{FRT}^{3}_{2}(\Sigma_{n+1})`$. There are a $`\Sigma_{n+1}`$ formula $`\theta`$ and $`a\in K`$ such that, for every $`b\in K`$, there is $`p\in K`$ for which $`\theta_p`$ defines a two-coloring of the triples from $`[0,b)_K`$ with no coded homogeneous set of size $`a`$. | `Pigeonhole_Principle.exists_pairRamsey_without_tripleRamsey_fixed_formula` |
| For every $`r\in\mathbb N_{>0}`$, $`I\Sigma_n\vdash\mathsf{FRT}^{r}(\Sigma_n)`$. | `Pigeonhole_Principle.FoundationBridge.induction_proves_finiteRamsey` |

### Ordinary-language versions

| Statement | Lean declaration |
| --- | --- |
| There is a countable $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ such that $`\mathsf{FRT}^{r}_{k}(\Sigma_{n+1})`$ fails for every $`r\in\mathbb N`$ with $`r\geq2`$ and every $`k\in K`$ with $`k\geq2`$. | `Pigeonhole_Principle.OrdinaryArithmetic.exists_weakPigeonhole_without_higherRamsey_ordinary` |
| There is a countable $`K\models I\Sigma_n+\mathsf{FRT}^{2}(\Sigma_{n+1})`$ with $`K\models\neg\mathsf{FRT}^{3}_{2}(\Sigma_{n+1})`$. | `Pigeonhole_Principle.OrdinaryArithmetic.exists_pairRamsey_without_tripleRamsey_ordinary` |

## Concentration and elementary extensions

Fix $`n\in\mathbb N_{>0}`$ and $`M\models I\Sigma_n`$.

### Witness systems and concentration

A **witness system** consists of a formula $`\rho(x,z,\bar{p})\in\Pi_n`$, a coded set $`X\subseteq M`$, and parameters $`\bar{p}\in M^q`$, where $`q\in\mathbb N`$. It is **total** when

```math
(\forall x\in X)(\exists z\in M)\quad M\models\rho(x,z,\bar{p}).
```

For $`B\in M`$, let

```math
X_{\lt B}=\lbrace x\in X\mid M\models\exists z\lt B\quad \rho(x,z,\bar{p})\rbrace.
```

A **weight** is a coded function $`\mu:X\to M`$ with $`\mu(X)=\sum_{x\in X}\mu(x)>0`$, the sum being computed in $`M`$. The system is **concentrated** if, for every weight $`\mu`$ and every $`k\in\mathbb N_{>0}`$, there is $`B\in M`$ such that

```math
k\mu(X\setminus X_{\lt B})\lt \mu(X).
```

**Half-concentration** requires this inequality for every weight $`\mu`$ with $`k=2`$.

### Preservation and unfilled cuts

For an extension $`K\supseteq M`$, a witness system from $`M`$ is interpreted using the same formula, parameters, and domain code. Concentration is **preserved** if the interpreted system is concentrated in $`K`$, with its domain and weights coded in $`K`$.

For a proper cut $`I\subsetneq M`$, the extension $`K`$ **leaves $`I`$ unfilled** if, for every $`y\in K`$, either $`y\leq a`$ for some $`a\in I`$, or $`b\leq y`$ for some $`b\in M\setminus I`$.

### Simultaneous preservation and universality

Suppose $`M`$ is countable, and let $`\mathcal I\subseteq\mathcal P(M)`$ be a countable family of proper cuts of $`M`$. There is a countable cofinal $`\Sigma_{n+1}`$-elementary extension

```math
K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})
```

of $`M`$ that preserves every concentrated witness system from $`M`$ and leaves every $`I\in\mathcal I`$ unfilled. For every $`q\in\mathbb N`$, every $`\Pi_{n+2}`$ formula $`\alpha`$ with $`q`$ free variables, and every $`\bar{a}\in M^q`$,

```math
K\models\alpha(\bar{a})
```

if and only if there is a model $`L\supseteq M`$ satisfying

```math
M\preccurlyeq_{\Sigma_{n+1}}L,
```

```math
L\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1}),
```

and

```math
L\models\alpha(\bar{a}).
```

Here $`L`$ ranges over models of arbitrary cardinality.

The declaration also proves the following equivalences:

- $`M\models\mathsf{WPHP}(\Sigma_{n+1})`$ if and only if every total $`\Pi_n`$ witness system in $`M`$ is concentrated.
- A $`\Pi_n`$ witness system in $`M`$ is concentrated if and only if its interpretation is total in some $`\Sigma_{n+1}`$-elementary extension of $`M`$ satisfying $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$.

`Pigeonhole_Principle.concentration_and_universal_weakPigeonhole_extension`

### A uniform injection from failure of half-concentration

For each witness formula $`\rho\in\Pi_n`$, there is a formula $`\theta\in\Sigma_{n+1}`$ such that the following holds in every model $`M\models I\Sigma_n`$. If a total system based on $`\rho`$ has a weight $`\mu`$ with $`V=\mu(X)\in M`$, $`V>0`$, and, for every $`B\in M`$,

```math
2\mu(X\setminus X_{\lt B})\geq V,
```

then $`h=\lfloor V/2\rfloor\in M`$ satisfies $`h\geq1`$, and an instance of $`\theta`$ with parameters from $`M`$ defines an injection $`[0,2h)_M\to[0,h)_M`$.

`Pigeonhole_Principle.exists_uniform_injection_of_half_concentration_failure`

## Characterizations by colorings

Fix $`n\in\mathbb N_{>0}`$ and $`M\models I\Sigma_n`$.

### Comparison colorings

A **partition system** is a witness system on the unordered pairs from $`[0,s)_M`$, where $`s\in M`$ and $`s\geq2`$. For $`B\in M`$ and $`u,v\in[0,s)_M`$, put $`u\sim_B v`$ if $`u=v`$ or the pair $`\lbrace u,v\rbrace`$ has no witness in $`[0,B)_M`$. The relation $`\sim_B`$ must be an equivalence relation for every $`B\in M`$. For $`b\in M`$, the system's **width is at most $`b+1`$** if every $`\sim_B`$ has at most $`b+1`$ classes.

For a total partition system and $`u,v\in[0,s)_M`$ with $`u\lt v`$, let $`z\in M`$ be the least witness for $`\lbrace u,v\rbrace`$. The **comparison coloring** assigns color $`0`$ to $`\lbrace u,v\rbrace`$ if the least element of the $`\sim_{z+1}`$-class of $`u`$ is smaller than that of the $`\sim_{z+1}`$-class of $`v`$, and color $`1`$ otherwise. A **homogeneous comparison sequence** is a coded strictly increasing sequence in $`[0,s)_M`$ whose pairs have the same comparison color.

For each $`c\in\mathbb N_{>0}`$, $`\mathsf{WPHP}(\Sigma_{n+1})`$ is equivalent over $`I\Sigma_n`$ to the assertion that, for every $`b\in M`$ with $`b\geq1`$, every total $`\Pi_n`$ partition system of width at most $`b+1`$ has no coded homogeneous comparison sequence of length $`b+\lceil b/c\rceil+1`$. For half-concentrated partition systems, $`I\Sigma_n`$ proves this exclusion outright.

The scheme $`B\Sigma_{n+1}`$ is equivalent over $`I\Sigma_n`$ to the corresponding exclusion of length $`b+2`$. It is also equivalent to the exclusion of length $`b+2`$ restricted to half-concentrated partition systems.

### Star and block conditions

Fix $`q\in\mathbb N`$ and a formula $`\rho(x,y,i,z,\bar{p})\in\Pi_n`$. A **coloring instance** consists of a coded set $`S\subseteq M`$ and parameters $`\bar{p}\in M^q`$ for which the following rule defines a two-coloring of $`[S]^2`$. For $`x,y\in S`$ with $`x\lt y`$ and $`i\in\lbrace 0,1\rbrace`$, the pair $`\lbrace x,y\rbrace`$ has color $`i`$ if and only if

```math
(\exists z\in M)\quad M\models\rho(x,y,i,z,\bar{p}).
```

For $`B\in M`$, an edge is **unresolved at $`B`$** if it has no color witness in $`[0,B)_M`$.

**Star condition.** For every $`a\in M`$ with $`a\geq2`$, there is $`N\in M`$ such that every coloring instance with no coded homogeneous set of size $`a`$ satisfies the following. For every coded $`R\subseteq S`$ with $`|R|\geq N`$ and every coded orientation of $`[R]^2`$, there are $`x\in R`$ and $`i\in\lbrace 0,1\rbrace`$ such that, for every $`B\in M`$, there is an out-neighbor $`y\in R`$ of $`x`$ for which $`\lbrace x,y\rbrace`$ has color $`i`$ and is unresolved at $`B`$.

**Block condition.** For every $`a,t,k,\ell\in M`$ with $`a\geq2`$ and $`t,k,\ell>0`$, there is $`D\in M`$ such that every coloring instance with no coded homogeneous set of size $`a`$ satisfies the following. For every coded $`R\subseteq S`$, every coded orientation of $`[R]^2`$, and every coded sequence $`(A_j)_{j\in[0,D)_M}`$ of pairwise disjoint subsets of $`R`$ of size $`\ell`$, there is $`j\in[0,D)_M`$ such that every $`x\in A_j`$ has these properties:

- For every $`B\in M`$, there is a coded set of $`t`$ out-neighbors in $`R`$ joined to $`x`$ by edges unresolved at $`B`$.
- There is $`i\in\lbrace 0,1\rbrace`$ such that, for every $`B\in M`$, there is a coded set of $`k`$ out-neighbors in $`R`$ joined to $`x`$ by edges of color $`i`$ unresolved at $`B`$, together with a coded list of their color witnesses.

Each condition, required for every $`q\in\mathbb N`$ and every such $`\rho`$, is equivalent over $`I\Sigma_n`$ to $`\mathsf{GPHP}(\Sigma_{n+1})`$. The quantifiers over $`N,D\in M`$ precede those over $`S`$ and $`\bar{p}\in M^q`$.

The schemes `Pigeonhole_Principle.ModelsRestrictedStar` and `Pigeonhole_Principle.ModelsRestrictedBlock` also each characterize $`\mathsf{GPHP}(\Sigma_{n+1})`$. They restrict the coloring instances to those satisfying the following conditions:

- The coloring is transitive.
- The witness system assigning to each pair its color and a witness for that color is half-concentrated.
- The witness system assigning to each coded $`a`$-element set $`A\subseteq S`$ and each $`i\in\lbrace 0,1\rbrace`$ a pair in $`A`$ of color $`1-i`$ and a witness for that color is half-concentrated.
- For every $`B\in M`$, the relation $`u=v`$ or $`\lbrace u,v\rbrace`$ unresolved at $`B`$, for $`u,v\in S`$, is an equivalence relation with at most $`\lfloor(a+1)/2\rfloor`$ classes.

`Pigeonhole_Principle.pigeonhole_characterizations_by_colorings`

## First-order consequences of randomness

Let $`\operatorname{Cn}`$ denote deductive closure and $`\operatorname{Th}_1`$ the provable first-order consequences of a second-order theory. Define

```math
C=\operatorname{Cn}\bigl(I\Sigma_1+\mathsf{CARD}(\Sigma_2)\bigr).
```

```math
G=\operatorname{Cn}\bigl(I\Sigma_1+\mathsf{GPHP}(\Sigma_2)\bigr).
```

```math
H=\operatorname{Th}_1\bigl(\mathsf{RCA}_0+2\text{-}\mathsf{RAN}\bigr).
```

```math
W=\operatorname{Cn}\bigl(I\Sigma_1+\mathsf{WPHP}(\Sigma_2)\bigr).
```

The theories $`G`$ and $`H`$ are incomparable.

`Pigeonhole_Principle.FirstOrderComparison.Ordinary.generalizedPigeonhole_randomness_incomparable_diagonal`

The strict inclusions are

```math
C\subsetneq G\subsetneq W.
```

```math
C\subsetneq H\subsetneq W.
```

Furthermore,

```math
\operatorname{Th}_1\bigl(2\text{-}\mathsf{WWKL}_0(1/2)\bigr)=W.
```

Here $`2\text{-}\mathsf{WWKL}_0(1/2)`$ is $`\mathsf{RCA}_0`$ plus the following assertion in a second-order model $`(M,\mathcal S)`$, where $`\mathcal S\subseteq\mathcal P(M)`$. For every $`Z\in\mathcal S`$ and every $`\Delta^0_2(Z)`$ binary tree $`T`$, if, for every $`\ell\in M`$, there is a coded set $`A_\ell`$ of nodes of $`T`$ of length $`\ell`$ with $`2|A_\ell|\geq2^\ell`$, then $`T`$ has a path $`Y\in\mathcal S`$.

`Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences`

## Build and verify

With Git and elan installed, run the following commands from the repository root. The toolchain file selects Lean 4.36.0.

~~~sh
lake exe cache get
lake build
lake env lean Verify.lean
~~~

The cache command downloads available compiled Mathlib dependencies. If no cache is available, `lake build` compiles the dependencies.

The verification command checks the axiom dependencies of the declarations. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

To use all the results, import the root module.

~~~lean
import Pigeonhole_Principle
~~~
