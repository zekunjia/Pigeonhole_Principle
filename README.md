# Definable colorings and injections in arithmetic

These Lean 4 proofs compare finite Ramsey principles, pigeonhole principles, and the first-order consequences of relative 2-randomness in models of arithmetic.

## Main results

The tables give the results and their Lean declarations. The [notation](#notation-and-principles) and the definitions linked below specify the principles, witness systems, colorings, and theories.

### Finite Ramsey principles


Fix $`n\in\mathbb N`$ with $`n\geq1`$.

| Statement | Lean declaration |
| --- | --- |
| There is a countable $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})+\neg\mathsf{FRT}^{2}_{2}(\Sigma_{n+1})`$. There are a $`\Sigma_{n+1}`$ formula $`\theta`$ and a nonstandard $`a\in K`$ such that, for every $`b\in K`$, there is $`p\in K`$ for which $`\theta_p`$ defines a transitive two-coloring of the pairs from $`[0,b)_K`$ with no coded homogeneous set of size $`a`$. | `Pigeonhole_Principle.exists_weakPigeonhole_without_pairRamsey_fixed_sequence` |
| There is a countable $`K\models I\Sigma_n+\mathsf{FRT}^{2}(\Sigma_{n+1})+\neg\mathsf{FRT}^{3}_{2}(\Sigma_{n+1})`$. There are a $`\Sigma_{n+1}`$ formula $`\theta`$ and $`a\in K`$ such that, for every $`b\in K`$, there is $`p\in K`$ for which $`\theta_p`$ defines a two-coloring of the triples from $`[0,b)_K`$ with no coded homogeneous set of size $`a`$. | `Pigeonhole_Principle.exists_pairRamsey_without_tripleRamsey_fixed_formula` |
| For every $`r\in\mathbb N`$ with $`r\geq1`$, $`I\Sigma_n\vdash\mathsf{FRT}^{r}(\Sigma_n)`$. | `Pigeonhole_Principle.FoundationBridge.induction_proves_finiteRamsey` |
| In every $`M\models I\Sigma_n`$, for $`a,k\in M`$ with $`a,k\geq1`$ and $`r\in\mathbb N`$ with $`r\geq1`$, the [Erdős–Rado bound](#explicit-ramsey-bounds) $`E_r(a,k)`$ suffices for every $`\Sigma_n`$-definable $`k`$-coloring of $`r`$-element subsets. For two-colorings of pairs, the bound $`\binom{2a-2}{a-1}`$ suffices. | `Pigeonhole_Principle.FoundationBridge.induction_proves_erdosRado_bound`; `Pigeonhole_Principle.FoundationBridge.induction_proves_binomial_pair_bound` |

#### Ordinary-language versions

| Statement | Lean declaration |
| --- | --- |
| There is a countable $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ such that $`\mathsf{FRT}^{r}_{k}(\Sigma_{n+1})`$ fails for every $`r\in\mathbb N`$ with $`r\geq2`$ and every $`k\in K`$ with $`k\geq2`$. | `Pigeonhole_Principle.OrdinaryArithmetic.exists_weakPigeonhole_without_higherRamsey_ordinary` |
| There is a countable $`K\models I\Sigma_n+\mathsf{FRT}^{2}(\Sigma_{n+1})+\neg\mathsf{FRT}^{3}_{2}(\Sigma_{n+1})`$. | `Pigeonhole_Principle.OrdinaryArithmetic.exists_pairRamsey_without_tripleRamsey_ordinary` |

### Concentration and extensions

Fix $`n\in\mathbb N`$ with $`n\geq1`$ and $`M\models I\Sigma_n`$. See [witness systems and concentration](#witness-systems-and-concentration).

| Result | Lean declaration |
| --- | --- |
| $`M\models\mathsf{WPHP}(\Sigma_{n+1})`$ if and only if every total $`\Pi_n`$ witness system is concentrated. Equivalently, each nonempty total system has a witness bound covering more than half its coded domain. | `Pigeonhole_Principle.weakPigeonhole_iff_weighted_and_unit_concentration` |
| If $`M`$ is countable, a $`\Pi_n`$ witness system is concentrated if and only if it remains total in some $`\Sigma_{n+1}`$-elementary extension satisfying $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$. | `Pigeonhole_Principle.concentration_iff_preservable_in_weakPigeonhole_extension` |
| If $`M`$ is countable, one countable cofinal $`\Sigma_{n+1}`$-elementary extension $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ preserves every concentrated system and leaves any prescribed countable family of cuts unfilled. A $`\Pi_{n+2}`$ sentence with parameters in $`M`$ holds in $`K`$ exactly when it holds in some $`\Sigma_{n+1}`$-elementary extension satisfying $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$. See [simultaneous preservation and universality](#simultaneous-preservation-and-universality). | `Pigeonhole_Principle.concentration_and_universal_weakPigeonhole_extension` |
| For each $`\rho\in\Pi_n`$, one formula $`\theta\in\Sigma_{n+1}`$ works in every $`M\models I\Sigma_n`$: if every witness bound leaves at least half of a positive weight $`V\in M`$ unwitnessed in a total system based on $`\rho`$, then an instance of $`\theta`$ defines $`[0,2h)_M\to[0,h)_M`$ injectively, where $`h=\lfloor V/2\rfloor\in M`$ and $`h\geq1`$. See [the uniform injection](#a-uniform-injection-from-failure-of-half-concentration). | `Pigeonhole_Principle.exists_uniform_injection_of_half_concentration_failure` |
| If $`M`$ is countable, a $`\Pi_n`$-presented two-coloring of pairs and an excluded homogeneous size $`a\in M`$, $`a\geq2`$, are [preservable](#preservation-of-colorings) in a $`\Sigma_{n+1}`$-elementary $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ extension if and only if the color and opposite-color witness systems are concentrated. | `Pigeonhole_Principle.concentrated_iff_coloring_preservable` |
| For countable $`M`$, any family of such colorings with concentrated witness systems can be preserved in one countable cofinal $`\Sigma_{n+1}`$-elementary $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ extension, leaving any prescribed countable family of cuts unfilled. | `Pigeonhole_Principle.exists_extension_preserving_colorings` |
| If $`M`$ is countable, it has a countable cofinal $`\Sigma_{n+1}`$-elementary extension $`K\models I\Sigma_n+B\Sigma_{n+1}`$. This $`K`$ also satisfies $`\mathsf{WPHP}(\Sigma_{n+1})`$ and $`\mathsf{FRT}^{r}(\Sigma_{n+1})`$ for every $`r\in\mathbb N`$, $`r\geq1`$. A witness system from $`M`$ is total in $`K`$ exactly when all its inputs have witnesses below one bound in $`M`$. See [collection extensions](#collection-extensions). | `Pigeonhole_Principle.exists_collection_extension_with_bounded_witness_criterion` |

### Pigeonhole and collection characterizations

Fix $`n\in\mathbb N`$ with $`n\geq1`$ and $`M\models I\Sigma_n`$. In the rows involving $`c`$, fix $`c\in\mathbb N`$ with $`c\geq1`$. Each bound $`b\in M`$ satisfies $`b\geq1`$.

| Result | Lean declaration |
| --- | --- |
| $`\mathsf{WPHP}(\Sigma_{n+1})`$ is equivalent to excluding homogeneous comparison sequences of length $`b+\lceil b/c\rceil+1`$ in every total $`\Pi_n`$ [partition system](#comparison-colorings) of width at most $`b+1`$, for every $`b\in M`$, $`b\geq1`$. | `Pigeonhole_Principle.pigeonhole_characterizations_by_colorings` |
| $`I\Sigma_n`$ excludes homogeneous comparison sequences of length $`b+\lceil b/c\rceil+1`$ in every half-concentrated $`\Pi_n`$ partition system of width at most $`b+1`$, for every $`b\in M`$, $`b\geq1`$. | `Pigeonhole_Principle.pigeonhole_characterizations_by_colorings` |
| $`B\Sigma_{n+1}`$ is equivalent to excluding homogeneous comparison sequences of length $`b+2`$ in every total $`\Pi_n`$ partition system of width at most $`b+1`$, for every $`b\in M`$, $`b\geq1`$. The equivalence also holds when restricted to half-concentrated systems. | `Pigeonhole_Principle.pigeonhole_characterizations_by_colorings` |
| $`\mathsf{WPHP}(\Sigma_{n+1})`$ is equivalent to excluding $`\Sigma_{n+1}`$-definable injections $`[0,b+\lceil b/c\rceil)_M\to[0,b)_M`$ for every $`b\in M`$, $`b\geq1`$. | `Pigeonhole_Principle.weakPigeonhole_iff_relative_injection_exclusion` |
| $`B\Sigma_{n+1}`$ is equivalent to excluding injections $`[0,b+1)_M\to[0,b)_M`$ whose $`\Pi_n`$ [graph witness systems](#injection-characterizations) are half-concentrated, for every $`b\in M`$, $`b\geq1`$. | `Pigeonhole_Principle.collection_iff_half_concentrated_injection_exclusion` |
| Each of the [star, block, restricted-star, and restricted-block conditions](#star-and-block-conditions) is equivalent to $`\mathsf{GPHP}(\Sigma_{n+1})`$. | `Pigeonhole_Principle.pigeonhole_characterizations_by_colorings` |

### Relative 2-randomness and first-order theories

The theories $`C,G,H,W`$ and the separator sentences $`\mathrm{Sep}_\varphi`$ are defined in [first-order consequences of randomness](#first-order-consequences-of-randomness). Inclusions here compare provable first-order consequences.

| Result | Lean declaration |
| --- | --- |
| There is a countable $`(M,\mathcal S)\models\mathsf{RCA}_0+2\text{-}\mathsf{RAN}+\neg\mathsf{GPHP}(\Sigma_2)`$. One fixed $`\Sigma_2`$ formula $`\theta`$ and $`c\in M`$ satisfy: for every $`b\in M`$, some $`p\in M`$ makes $`\theta_p`$ define an injection $`[0,b)_M\to[0,c)_M`$. | `Pigeonhole_Principle.Randomness.exists_randomness_model_without_generalizedPigeonhole` |
| $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ proves $`\mathrm{Sep}_\varphi`$ for every $`\Sigma_2`$ formula $`\varphi(u,a,j,z)`$. | `Pigeonhole_Principle.OrdinaryHenkinBridge.randomness_proves_separator_sentence` |
| For a fixed $`\Sigma_2`$ formula $`\varphi(u,a,j,z)`$, there is a countable $`M\models I\Sigma_1+\mathsf{GPHP}(\Sigma_2)+\neg\mathrm{Sep}_\varphi`$. | `Pigeonhole_Principle.SeparatorDiagonal.exists_generalizedPigeonhole_model_without_diagonal_separator` |
| $`G`$ and $`H`$ are incomparable. Explicit arithmetic sentences belong to $`G\setminus H`$ and $`H\setminus G`$. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.generalizedPigeonhole_randomness_incomparable_diagonal` |
| $`C\subsetneq H\subsetneq W`$ and $`C\subsetneq G\subsetneq W`$. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences` |
| $`\mathrm{Th}_1(2\text{-}\mathsf{WWKL}_0(1/2))=W`$. In particular, $`H\subsetneq\mathrm{Th}_1(2\text{-}\mathsf{WWKL}_0(1/2))`$. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences` |
| $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ does not prove $`\mathsf{WPHP}(\Sigma_2)`$; a fixed instance is unprovable. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.rca0_ran_does_not_prove_wphp`; `Pigeonhole_Principle.FirstOrderComparison.Ordinary.fixed_wphp_not_mem_h` |
| Over $`I\Sigma_1`$, the separator scheme is equivalent to one fixed separator sentence and implies $`\mathsf{CARD}(\Sigma_2)`$. | `Pigeonhole_Principle.OrdinaryHenkinBridge.universal_separator_theory_closure_eq_separator_theory`; `Pigeonhole_Principle.OrdinaryHenkinBridge.separator_theory_proves_cardinality` |
| If $`M\models I\Sigma_1`$ admits an [amenable](#amenable-random-sets) 2-random set $`R\subseteq M`$, there is $`\mathcal S\subseteq\mathcal P(M)`$ with $`(M,\mathcal S)\models\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$. If $`M`$ is countable, $`\mathcal S`$ can be countable. | `Pigeonhole_Principle.OracleMultitape.exists_randomness_expansion_of_amenable_random`; `Pigeonhole_Principle.OracleMultitape.exists_countable_randomness_expansion_of_amenable_random` |

### Further constructions

| Result | Lean declaration |
| --- | --- |
| One program with a halting oracle computes the entries of a sequence by index, and $`\mathsf{PA}`$ proves that the sequence is finite. In every $`M\models\mathsf{PA}`$, every coded extension of that sequence is realized in a $`\Sigma_1`$-elementary end extension $`N\models\mathsf{PA}`$. | `Pigeonhole_Principle.UniversalSequence.OrderedMachine.exists_universal_finite_sequence_program` |
| In the [coded product-thinning theorem](#coded-product-thinning), restricting each of $`h`$ factors by $`12h`$ tower iterations bounds every coded clique in the combined images of $`k`$ maps by $`3\cdot6^h k`$, for $`h,k\in\mathbb N`$ with $`k\geq1`$. | `Pigeonhole_Principle.exists_product_thinning_with_clique_bound` |

## Notation and principles

Let $`m,r\in\mathbb N`$ with $`m,r\geq1`$, and let $`M`$ be a model of arithmetic. For second-order principles, use $`(M,\mathcal S)`$ with $`\mathcal S\subseteq\mathcal P(M)`$. In $`\mathsf{FRT}^r_k`$, $`k\in M`$ and $`k>0`$. Formula classes are strictly prenex, and parameters are finite tuples from $`M`$.

| Notation | Meaning |
| --- | --- |
| $`\mathsf{WPHP}(\Sigma_m)`$ (weak pigeonhole principle for $`\Sigma_m`$ formulas) | For every $`b\in M`$ with $`b>0`$, no $`\Sigma_m`$ formula with parameters defines an injection $`[0,2b)_M\to[0,b)_M`$. |
| $`\mathsf{GPHP}(\Sigma_m)`$ (generalized pigeonhole principle for $`\Sigma_m`$ formulas) | For every $`\Sigma_m`$ formula $`\theta`$ and every $`c\in M`$, there is $`b\in M`$ such that no parameter instance of $`\theta`$ defines an injection $`[0,b)_M\to[0,c)_M`$. |
| $`\mathsf{CARD}(\Sigma_m)`$ (cardinality principle for $`\Sigma_m`$ formulas) | For every $`c\in M`$, no $`\Sigma_m`$ formula with parameters defines an injection from all of $`M`$ into $`[0,c)_M`$. |
| $`\mathsf{FRT}^{r}_{k}(\Sigma_m)`$ (finite Ramsey principle for $`\Sigma_m`$ formulas, arity $`r`$, and $`k`$ colors) | For every $`\Sigma_m`$ formula $`\theta`$ and every $`a\in M`$, there is $`b\in M`$ such that every parameter instance of $`\theta`$ defining a $`k`$-coloring of the $`r`$-element subsets of $`[0,b)_M`$ has a coded homogeneous set of size $`a`$. |
| $`\mathsf{FRT}^{r}(\Sigma_m)`$ | $`\mathsf{FRT}^{r}_{k}(\Sigma_m)`$ for every positive $`k\in M`$. |
| $`I\Sigma_m`$ | Induction for $`\Sigma_m`$ formulas with parameters. |
| $`B\Sigma_m`$ | Collection for $`\Sigma_m`$ formulas with parameters. |
| $`2\text{-}\mathsf{RAN}`$ (relative 2-randomness principle) | For every $`Z\in\mathcal S`$, there is $`Y\in\mathcal S`$ that is 2-random relative to $`Z`$, with the randomness tests interpreted in $`M`$. |
| $`2\text{-}\mathsf{WWKL}_0(1/2)`$ | $`\mathsf{RCA}_0`$ plus the assertion that, for every $`Z\in\mathcal S`$, every $`\Delta^0_2(Z)`$ binary tree satisfying the [half-measure condition](#half-measure-trees) has a path in $`\mathcal S`$. |

The underlying development uses the language $`\lbrace 0,1,+,\cdot,x\mapsto2^x,\leq\rbrace`$. The ordinary-language Ramsey variants use $`\lbrace 0,1,+,\cdot,\lt\rbrace`$. The comparisons of $`C,G,H,W`$, the separator consequences of $`2\text{-}\mathsf{RAN}`$, and the stated nonprovability results also have ordinary-language formalizations in $`\lbrace 0,1,+,\cdot,\leq\rbrace`$.

## Explicit Ramsey bounds

Let $`n,r\in\mathbb N`$ with $`n,r\geq1`$, let $`M\models I\Sigma_n`$, and let $`a,k\in M`$ with $`a,k\geq1`$. Define

```math
E_1(a,k)=k(a-1)+1.
```

```math
E_{r+1}(a,k)=(E_r(a,k)+1)k^{\binom{E_r(a,k)}{r}}.
```

Every $`\Sigma_n`$-definable $`k`$-coloring of the $`r`$-element subsets of $`[0,E_r(a,k))_M`$ has a coded homogeneous set of size $`a`$. For two-colorings of pairs, $`I\Sigma_n`$ also proves the bound $`b\in M`$ given by

```math
b=\binom{2a-2}{a-1}.
```

Thus every $`\Sigma_n`$-definable two-coloring of the pairs from $`[0,b)_M`$ has a coded homogeneous set of size $`a`$. Arithmetic in these bounds is interpreted in $`M`$.

## Concentration and elementary extensions

Fix $`n\in\mathbb N`$ with $`n\geq1`$ and $`M\models I\Sigma_n`$.

### Witness systems and concentration

A **witness system** consists of a formula $`\rho(x,z,\bar{p})\in\Pi_n`$, a coded set $`X\subseteq M`$, and parameters $`\bar{p}\in M^q`$, where $`q\in\mathbb N`$. It is **total** when

```math
(\forall x\in X)(\exists z\in M)\quad M\models\rho(x,z,\bar{p}).
```

For $`B\in M`$, let

```math
X_{\lt B}=\lbrace x\in X\mid M\models\exists z\lt B\quad \rho(x,z,\bar{p})\rbrace.
```

A **weight** is a coded function $`\mu:X\to M`$ with $`\mu(X)=\sum_{x\in X}\mu(x)>0`$, the sum being computed in $`M`$. The system is **concentrated** if, for every weight $`\mu`$ and every $`k\in\mathbb N`$ with $`k\geq1`$, there is $`B\in M`$ such that

```math
k\mu(X\setminus X_{\lt B})\lt \mu(X).
```

**Half-concentration** requires this inequality for every weight $`\mu`$ with $`k=2`$.

For nonempty $`X`$ and the unit weight $`\mu(x)=1`$ for $`x\in X`$, this says that more than half the elements of $`X`$ belong to $`X_{\lt B}`$. Requiring this unit-weight condition for every nonempty total $`\Pi_n`$ system is also equivalent to $`\mathsf{WPHP}(\Sigma_{n+1})`$.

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

### Collection extensions

For countable $`M\models I\Sigma_n`$, the collection extension in the table can be chosen so that a witness system $`(\rho,X,\bar{p})`$ from $`M`$ is total in $`K`$ if and only if some $`B\in M`$ satisfies

```math
(\forall x\in X)(\exists z\in[0,B)_M)\quad M\models\rho(x,z,\bar{p}).
```

The formula, parameters, and domain code are interpreted in $`K`$ as in [preservation](#preservation-and-unfilled-cuts).

## Characterizations by colorings

Fix $`n\in\mathbb N`$ with $`n\geq1`$ and $`M\models I\Sigma_n`$.

### Comparison colorings

A **partition system** is a witness system on the unordered pairs from $`[0,s)_M`$, where $`s\in M`$ and $`s\geq2`$. For $`B\in M`$ and $`u,v\in[0,s)_M`$, put $`u\sim_B v`$ if $`u=v`$ or the pair $`\lbrace u,v\rbrace`$ has no witness in $`[0,B)_M`$. The relation $`\sim_B`$ must be an equivalence relation for every $`B\in M`$. For $`b\in M`$, the system's **width is at most $`b+1`$** if every $`\sim_B`$ has at most $`b+1`$ classes.

For a total partition system and $`u,v\in[0,s)_M`$ with $`u\lt v`$, let $`z\in M`$ be the least witness for $`\lbrace u,v\rbrace`$. The **comparison coloring** assigns color $`0`$ to $`\lbrace u,v\rbrace`$ if the least element of the $`\sim_{z+1}`$-class of $`u`$ is smaller than that of the $`\sim_{z+1}`$-class of $`v`$, and color $`1`$ otherwise. A **homogeneous comparison sequence** is a coded strictly increasing sequence in $`[0,s)_M`$ whose pairs have the same comparison color.

For each $`c\in\mathbb N`$ with $`c\geq1`$, $`\mathsf{WPHP}(\Sigma_{n+1})`$ is equivalent over $`I\Sigma_n`$ to the assertion that, for every $`b\in M`$ with $`b\geq1`$, every total $`\Pi_n`$ partition system of width at most $`b+1`$ has no coded homogeneous comparison sequence of length $`b+\lceil b/c\rceil+1`$. For half-concentrated partition systems, $`I\Sigma_n`$ proves this exclusion outright.

The scheme $`B\Sigma_{n+1}`$ is equivalent over $`I\Sigma_n`$ to the corresponding exclusion of length $`b+2`$. It is also equivalent to the exclusion of length $`b+2`$ restricted to half-concentrated partition systems.

### Injection characterizations

For $`q\in\mathbb N`$, $`\eta(x,y,z,\bar{p})\in\Pi_n`$, $`\bar{p}\in M^q`$, and $`b\in M`$ with $`b\geq1`$, suppose $`f:[0,b+1)_M\to[0,b)_M`$ is an injection satisfying

```math
f(x)=y\quad\Longleftrightarrow\quad M\models\exists z\quad \eta(x,y,z,\bar{p})
```

for $`x\in[0,b+1)_M`$ and $`y\in[0,b)_M`$. Its **graph witness system** has inputs $`x\in[0,b+1)_M`$ and witnesses $`(y,z)\in[0,b)_M\times M`$ satisfying $`M\models\eta(x,y,z,\bar{p})`$. Pairs are coded in $`M`$. Half-concentration of this system is the additional condition in the collection characterization.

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

### Preservation of colorings

Let $`M\models I\Sigma_n`$ be countable. Fix a $`\Pi_n`$-presented two-coloring on a coded set $`S\subseteq M`$, parameters $`\bar{p}\in M^q`$ with $`q\in\mathbb N`$, and $`a\in M`$ with $`a\geq2`$. **Preservation** means that the same presentation and codes define a two-coloring in the extension and still have no coded homogeneous set of size $`a`$.

The two witness systems in the restricted star and block conditions describe color witnesses and opposite-color witnesses in coded $`a`$-element subsets. Preservation in a $`\Sigma_{n+1}`$-elementary extension satisfying $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ is equivalent to concentration of these two systems. An entire family satisfying this criterion can be preserved in one cofinal extension, while leaving any prescribed countable family of cuts unfilled.

## First-order consequences of randomness

Let $`\mathrm{Cn}`$ denote deductive closure and $`\mathrm{Th}_1`$ the provable first-order consequences of a second-order theory. Define

```math
C=\mathrm{Cn}\bigl(I\Sigma_1+\mathsf{CARD}(\Sigma_2)\bigr).
```

```math
G=\mathrm{Cn}\bigl(I\Sigma_1+\mathsf{GPHP}(\Sigma_2)\bigr).
```

```math
H=\mathrm{Th}_1\bigl(\mathsf{RCA}_0+2\text{-}\mathsf{RAN}\bigr).
```

```math
W=\mathrm{Cn}\bigl(I\Sigma_1+\mathsf{WPHP}(\Sigma_2)\bigr).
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
\mathrm{Th}_1\bigl(2\text{-}\mathsf{WWKL}_0(1/2)\bigr)=W.
```

### Half-measure trees

The theory $`2\text{-}\mathsf{WWKL}_0(1/2)`$ is $`\mathsf{RCA}_0`$ plus the following assertion in a second-order model $`(M,\mathcal S)`$, where $`\mathcal S\subseteq\mathcal P(M)`$. For every $`Z\in\mathcal S`$ and every $`\Delta^0_2(Z)`$ binary tree $`T`$, if, for every $`\ell\in M`$, there is a coded set $`A_\ell`$ of nodes of $`T`$ of length $`\ell`$ with $`2|A_\ell|\geq2^\ell`$, then $`T`$ has a path $`Y\in\mathcal S`$.

`Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences`

### Separator sentences

For a formula $`\varphi(u,a,j,z)\in\Sigma_2`$, the sentence $`\mathrm{Sep}_\varphi`$ states that there is no parameter $`z\in M`$ for which $`\varphi(u,a,j,z)`$ defines a partial injection

```math
[0,2^{2j+1})_M\rightharpoonup[0,2^j)_M
```

for every $`j\in M`$, with totality for cofinally many $`j\in M`$. Thus the same $`z`$ is used for all $`j`$, and for every $`i\in M`$ there would be some $`j\in M`$, $`j\geq i`$, at which the partial injection is total. Here $`u\in[0,2^{2j+1})_M`$ and $`a\in[0,2^j)_M`$.

The separator scheme consists of these sentences for all $`\varphi\in\Sigma_2`$. It is implied by $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$. Over $`I\Sigma_1`$, it is equivalent to one fixed instance and implies $`\mathsf{CARD}(\Sigma_2)`$.

### Amenable random sets

A set $`R\subseteq M`$ is **amenable** if $`R\cap[0,b)_M`$ is coded in $`M`$ for every $`b\in M`$. The expansion result in the table assumes that $`R`$ is amenable and 2-random, with the tests interpreted in $`M`$, and concludes the existence of a second-order domain $`\mathcal S\subseteq\mathcal P(M)`$ satisfying $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$.

## Coded product thinning

Let $`M\models I\Sigma_1`$, let $`h,k\in\mathbb N`$ with $`k\geq1`$, and let $`\eta\in M`$ be nonstandard. The internal tower function is defined by

```math
T_0(x)=x.
```

```math
T_{g+1}(x)=2^{4T_g(x)}\qquad(g,x\in M).
```

Fix $`d\in M`$ with $`d\geq3`$. For each $`j\in\mathbb N`$ with $`j\lt h`$, let $`\ell_j\in M`$ and let $`V_j\subseteq M`$ be coded with size $`T_\eta(\ell_j)`$. Given a coded family of $`k`$ maps from the product of the pair sets $`[V_j]^2`$ into the 3-element subsets of $`[0,d)_M`$, there are coded $`W_j\subseteq V_j`$ of size $`T_{\eta-12h}(\ell_j)`$ such that every coded clique in the union of the images of the restricted maps has size at most $`3\cdot6^h k`$. The sequences of sets and maps are coded in $`M`$.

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
