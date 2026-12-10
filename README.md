# Definable colorings and injections in arithmetic

These Lean 4 proofs compare versions of the finite Ramsey theorem, pigeonhole principles, and the first-order consequences of relative 2-randomness in models of arithmetic. The formalization uses the [Nies–Shafer tree-test formulation](#randomness-tests) of $`2\text{-}\mathsf{RAN}`$ and proves its equivalence over $`\mathsf{RCA}_0`$ with the Avigad–Dean–Rute (ADR) formulation.

## Comparison results and published questions

The main separation theorems address comparison questions posed by Wei Wang in the [Tianyuan 2025 problem collection, Problems 12–13][tianyuan-problems], and in [§7 of *Finite Combinatorics and Fragments of Arithmetic*][wang-questions].

- **The weak pigeonhole principle versus the finite Ramsey theorem for pairs.** For every $`n\in\mathbb N`$ with $`n\geq1`$, $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})\nvdash\mathsf{FRT}^{2}_{2}(\Sigma_{n+1})`$.[^wang-ramsey-arrow] This gives a negative answer to the $`I\Sigma_n`$ version of the first question in [Problem 12][tianyuan-problems].[^problem12-base]
- **The finite Ramsey theorem for pairs versus triples.** For every $`n\in\mathbb N`$ with $`n\geq1`$, $`I\Sigma_n+\mathsf{FRT}^{2}(\Sigma_{n+1})\nvdash\mathsf{FRT}^{3}_{2}(\Sigma_{n+1})`$. Thus even the finite Ramsey theorem for pairs with every positive number of colors in the model does not imply the two-color finite Ramsey theorem for triples. This answers the second question in [Problem 12][tianyuan-problems] negatively and establishes the nonimplication from pairs to two-color triples in the broader comparison problem in [Wang, §7][wang-questions].
- **The generalized pigeonhole principle versus relative 2-randomness.** The first-order consequences of $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ and $`I\Sigma_1+\mathsf{GPHP}(\Sigma_2)`$ are incomparable for both the [tree-test formulation](#randomness-tests) from [Nies–Shafer, Definitions 3.5–3.7][nies-shafer] and the equivalent [ADR formulation][adr]. This answers [Problem 13][tianyuan-problems]; in particular, it answers negatively [Wang's question in §7][wang-questions] whether $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ implies $`\mathsf{GPHP}(\Sigma_2)`$. The upper bound given by the weak pigeonhole principle, established by [BCWWY, Corollary 3.15 and Theorem 4.1][bcwwy], is strict.

The [ADR comparison theorems](Pigeonhole_Principle/ADRProblem13.lean) give a countable model of $`\mathsf{RCA}_0`$ with ADR relative 2-randomness in which both $`\mathsf{GPHP}(\Sigma_2)`$ and $`\mathsf{WPHP}(\Sigma_2)`$ fail. In the other direction, ADR $`2\text{-}\mathsf{RAN}`$ proves the fixed [diagonal separator sentence](#separator-sentences) $`\mathrm{Sep}_{\varphi_{\mathrm d}}`$, which is unprovable in $`I\Sigma_1+\mathsf{GPHP}(\Sigma_2)`$.

The [main results](#main-results) give the precise statements and Lean declarations. A paper presenting these results and their proofs is in preparation.

[^wang-ramsey-arrow]: [Wang, §7][wang-questions] displays the implication $`\mathsf{WPHP}(\Sigma_{n+1})\to\mathsf{FRT}^{e}_{k}(\Sigma_{n+1})`$ over $`I\Sigma_n`$. This arrow is a typographical error, as confirmed by Wei Wang (personal communication). The nonimplication formalized here already holds for $`e=k=2`$.

[^problem12-base]: The first question in Problem 12 has $`I\Sigma_{n+1}`$, whereas its surrounding discussion is over $`I\Sigma_n`$. The separation here uses $`I\Sigma_n`$; with $`I\Sigma_{n+1}`$, $`\mathsf{FRT}^{2}_{2}(\Sigma_{n+1})`$ already follows from induction, as in the [finite Ramsey results](#finite-ramsey-theorem).

## Diagrams of standard principles

The diagrams use the principles in the [notation table](#notation-and-principles). Solid arrows show implications, and red dashed arrows show nonimplications. An omitted edge carries no assertion.

### Arithmetic implications and separations

Fix $`n\in\mathbb N`$ with $`n\geq1`$. Comparisons are over $`I\Sigma_n`$ in the language $`\lbrace0,1,+,\cdot,x\mapsto2^x,\leq\rbrace`$, with strictly prenex formula classes. For principles $`P,Q`$ displayed below, a solid arrow from $`P`$ to $`Q`$ means $`I\Sigma_n+P\vdash Q`$. A red dashed arrow means that a countable model of $`I\Sigma_n+P+\neg Q`$ exists.

![Arithmetic implications and separations over I Sigma n, with solid implication arrows and red dashed nonimplication arrows.](docs/diagrams/arithmetic_implications.svg)

In $`\mathsf{FRT}^{2}(\Sigma_{n+1})`$, the number of colors ranges over every positive element of the model. The arrows from $`B\Sigma_{n+1}`$ to the displayed versions of the finite Ramsey theorem also hold for $`\mathsf{FRT}^{r}(\Sigma_{n+1})`$ for every $`r\in\mathbb N`$ with $`r\geq1`$. The two separations are stated in the [finite Ramsey results](#finite-ramsey-theorem).

<details>
<summary>Sources and Lean declarations for the implications</summary>

- Induction implies collection: `FFL.FirstOrder.Arithmetic.BSigma_weakerThan_ISigma`, for the bundled Foundation library's `FFL.FirstOrder.Arithmetic.ISigma` and `FFL.FirstOrder.Arithmetic.BSigma` theories. The remaining implication declarations use this project's arithmetic syntax and schemes. See [Paris–Kirby][paris-kirby] for the induction–collection hierarchy.
- Collection implies the finite Ramsey theorem and the weak pigeonhole principle: `Pigeonhole_Principle.modelsFRT_of_collection` and `Pigeonhole_Principle.modelsWPHP_of_collection`. For the finite Ramsey theorem, see [Wang, Proposition 3.1(5)][wang-basics]. For the weak pigeonhole principle, use the equivalence between collection and the usual pigeonhole principle proved by [Dimitracopoulos–Paris][dimitracopoulos-paris], restated in [BCWWY, Theorem 2.3][bcwwy].
- The finite Ramsey theorem with every positive number of colors implies its two-color version: `Pigeonhole_Principle.ModelsFRT.fixedColors`. This follows directly from the definition; see [Wang, §2][wang-formalizations].
- The two-color finite Ramsey theorem for triples implies the two-color finite Ramsey theorem for pairs: `Pigeonhole_Principle.modelsFRTFixedColors_two_two_of_three_two`. See [Wang, Proposition 3.1(3)][wang-basics].
- The weak pigeonhole principle implies the generalized pigeonhole principle, which implies the cardinality principle: `Pigeonhole_Principle.modelsGPHP_of_wphp` and `Pigeonhole_Principle.modelsCARD_of_gphp`. See [Wang, Proposition 3.1(2)][wang-basics]. [Kaye, §3.2, p. 551][kaye] also gives the implication from the generalized pigeonhole principle to the cardinality principle.

</details>

### First-order consequence diagram

Each node is a set of provable sentences in the ordinary first-order language $`\lbrace0,1,+,\cdot,\leq\rbrace`$. The notation $`\mathrm{Cn}`$ denotes deductive closure, and $`\mathrm{Th}_1`$ denotes the first-order consequences of a second-order theory, as in [first-order theories](#first-order-theories). The randomness node $`H`$ is the same for the tree-test and ADR formulations of $`2\text{-}\mathsf{RAN}`$.

For the displayed sets of sentences $`T,U`$, a solid arrow from $`T`$ to $`U`$ means $`U\subsetneq T`$; a red dashed arrow means $`\neg(U\subseteq T)`$. Thus all four downward inclusions are strict, and the two middle sets are incomparable.

![The first-order consequence sets form a diamond: the weak pigeonhole principle is at the top, the generalized pigeonhole principle and relative 2-randomness, in either the tree-test or ADR formulation, are incomparable in the middle, and the cardinality principle is at the bottom.](docs/diagrams/randomness_consequences.svg)

`Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences`

[BCWWY, Corollary 3.15][bcwwy] proves that $`2\text{-}\mathsf{WWKL}_0(1/2)`$ implies the ADR randomness principle, formalized by `Pigeonhole_Principle.HalfMeasureTrees.ADR.halfWWKL_implies_RAN`. Its converse fails: the first-order consequences of $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$, in either formulation, are strictly below those of $`2\text{-}\mathsf{WWKL}_0(1/2)`$ by `Pigeonhole_Principle.HalfMeasureTrees.ADR.strictly_below_halfWWKL`.

In every model $`(M,\mathcal S)\models\mathsf{RCA}_0`$ and for $`Y,Z\in\mathcal S`$, the two definitions of relative 2-randomness are equivalent. The theorem `Pigeonhole_Principle.HalfMeasureTrees.ADR.random_implies_source` in [MeasureConventions.lean](Pigeonhole_Principle/MeasureConventions.lean) proves that ADR randomness implies tree-test randomness; `Pigeonhole_Principle.HalfMeasureTrees.ADR.source_implies_random` in [ADRTreeMeasure.lean](Pigeonhole_Principle/ADRTreeMeasure.lean) proves the converse. The equivalence of the corresponding existence principles is `Pigeonhole_Principle.HalfMeasureTrees.ADR.modelsRAN_iff_source`.


## Main results

The tables give the results and their Lean declarations. Source notes identify results from the literature that are also proved in Lean; full bibliographic details appear in [References](#references). The [notation](#notation-and-principles) and the definitions linked below specify the principles, witness systems, colorings, and theories.

### Finite Ramsey theorem

Fix $`n\in\mathbb N`$ with $`n\geq1`$.

| Statement | Lean declaration |
| --- | --- |
| There is a countable $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})+\neg\mathsf{FRT}^{2}_{2}(\Sigma_{n+1})`$. There are a $`\Sigma_{n+1}`$ formula $`\theta`$ and a nonstandard $`a\in K`$ such that, for every $`b\in K`$, there is $`p\in K`$ for which $`\theta_p`$ defines a transitive two-coloring of the pairs from $`[0,b)_K`$ with no coded homogeneous set of size $`a`$.[^ramsey-formulations] | `Pigeonhole_Principle.exists_weakPigeonhole_without_pairRamsey_fixed_sequence` |
| There is a countable $`K\models I\Sigma_n+\mathsf{FRT}^{2}(\Sigma_{n+1})+\neg\mathsf{FRT}^{3}_{2}(\Sigma_{n+1})`$. There are a $`\Sigma_{n+1}`$ formula $`\theta`$ and $`a\in K`$ such that, for every $`b\in K`$, there is $`p\in K`$ for which $`\theta_p`$ defines a two-coloring of the triples from $`[0,b)_K`$ with no coded homogeneous set of size $`a`$.[^ramsey-formulations] | `Pigeonhole_Principle.exists_pairRamsey_without_tripleRamsey_fixed_formula` |
| For every $`r\in\mathbb N`$ with $`r\geq1`$, $`I\Sigma_n\vdash\mathsf{FRT}^{r}(\Sigma_n)`$.[^ramsey-formulations] | `Pigeonhole_Principle.FoundationBridge.induction_proves_finiteRamsey` |
| For every $`r\in\mathbb N`$ with $`r\geq1`$, $`I\Sigma_n`$ proves that the [Erdős–Rado-type bound](#explicit-ramsey-bounds) $`E_r(a,k)`$ suffices for every $`\Sigma_n`$-definable $`k`$-coloring of $`r`$-element subsets, for all positive $`a,k`$. It also proves that $`\binom{2a-2}{a-1}`$ suffices for two-colorings of pairs.[^ramsey-formulations] **Classical sources:** [Erdős–Rado, Theorem 1 and its proof][erdos-rado] for the recursive method; [Erdős–Szekeres, p. 466, equation (3)][erdos-szekeres] for the binomial bound. | `Pigeonhole_Principle.FoundationBridge.induction_proves_erdosRado_bound`; `Pigeonhole_Principle.FoundationBridge.induction_proves_binomial_pair_bound` |

[^ramsey-formulations]: Coded homogeneous sets and coded increasing homogeneous sequences give equivalent formulations of the finite Ramsey theorem. Coded sets admit such enumerations by `Pigeonhole_Principle.exists_coded_enumeration`; for pairs, see `Pigeonhole_Principle.PairFormulaHomogeneousMask.exists_sequence`. Conversely, `Pigeonhole_Principle.exists_bitmask_of_sigma0` codes the range of a bounded coded increasing sequence, and `Pigeonhole_Principle.cardMask_coded_image` shows that this set has the same size as the sequence; for pairs, see `Pigeonhole_Principle.PairFormulaHomogeneousSequence.exists_mask`. The pairs-specific formulation of the finite Ramsey theorem agrees with the sequence and general fixed-color formulations by `Pigeonhole_Principle.modelsFRTTwoPairs_iff_sequence`, `Pigeonhole_Principle.modelsFRTFixedColors_two_of_twoPairs`, and `Pigeonhole_Principle.modelsFRTTwoPairs_of_fixedColors` (with `r = 0` and `k = 2` in the last lemma).

#### Ordinary-language versions

| Statement | Lean declaration |
| --- | --- |
| There is a countable $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ such that $`\mathsf{FRT}^{r}_{k}(\Sigma_{n+1})`$ fails for every $`r\in\mathbb N`$ with $`r\geq2`$ and every $`k\in K`$ with $`k\geq2`$. | `Pigeonhole_Principle.OrdinaryArithmetic.exists_weakPigeonhole_without_higherRamsey_ordinary` |
| There is a countable $`K\models I\Sigma_n+\mathsf{FRT}^{2}(\Sigma_{n+1})+\neg\mathsf{FRT}^{3}_{2}(\Sigma_{n+1})`$. | `Pigeonhole_Principle.OrdinaryArithmetic.exists_pairRamsey_without_tripleRamsey_ordinary` |

### Concentration and extensions

Fix $`n\in\mathbb N`$ with $`n\geq1`$ and $`M\models I\Sigma_n`$. See [witness systems and concentration](#witness-systems-and-concentration).

| Result | Lean declaration |
| --- | --- |
| $`M\models\mathsf{WPHP}(\Sigma_{n+1})`$ if and only if every total $`\Pi_n`$ witness system is concentrated. Equivalently, each nonempty total system has a witness bound covering more than half its coded domain. | `Pigeonhole_Principle.weakPigeonhole_iff_weighted_and_unit_concentration`; `Pigeonhole_Principle.allTotalConcentrated_iff_allTotalRowConcentrated` |
| If $`M`$ is countable, a $`\Pi_n`$ witness system is concentrated if and only if it remains total in some $`\Sigma_{n+1}`$-elementary extension satisfying $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$.[^concentration-formulation] | `Pigeonhole_Principle.concentration_iff_preservable_in_weakPigeonhole_extension` |
| For countable $`M`$, there is a [chain](#chains-preserving-concentration) of countable cofinal $`\Sigma_{n+1}`$-elementary extensions whose union satisfies $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ and leaves any prescribed countable family of cuts of $`M`$ unfilled. Every concentrated system in any stage stays concentrated in every later stage and in the union. | `Pigeonhole_Principle.concentration_iff_preservable_in_weakPigeonhole_extension` |
| If $`M`$ is countable, one countable cofinal $`\Sigma_{n+1}`$-elementary extension $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ preserves every concentrated system and leaves any prescribed countable family of cuts unfilled. A $`\Pi_{n+2}`$ sentence with parameters in $`M`$ holds in $`K`$ exactly when it holds in some $`\Sigma_{n+1}`$-elementary extension satisfying $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$. See [simultaneous preservation and universality](#simultaneous-preservation-and-universality). | `Pigeonhole_Principle.concentration_and_universal_weakPigeonhole_extension` |
| For countable $`M`$, there is a countable cofinal $`\Sigma_{n+1}`$-elementary extension $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ with the [definable criterion and dual universality](#definable-criterion-and-dual-universality) described below: $`\mathrm{HC}_{\rho}\in\Pi_{n+2}`$, evaluated in $`M`$, characterizes totality of each $`\Pi_n`$ witness relation in $`K`$. A $`\Sigma_{n+2}`$ formula with parameters in $`M`$ holds in $`K`$ exactly when it holds in every $`\Sigma_{n+1}`$-elementary $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ extension. Failure of $`\mathrm{HC}_{\rho}`$ in $`M`$ gives one positive bound in $`M`$ below which every such extension has an unwitnessed input. Prescribed countably many cuts can be left unfilled. | `Pigeonhole_Principle.exists_pi_universal_weakPigeonhole_extension` |
| For each $`\rho\in\Pi_n`$, one formula $`\theta\in\Sigma_{n+1}`$ works in every $`M\models I\Sigma_n`$: if every witness bound leaves at least half of a positive weight $`V\in M`$ unwitnessed in a total system based on $`\rho`$, then an instance of $`\theta`$ defines $`[0,2h)_M\to[0,h)_M`$ injectively, where $`h=\lfloor V/2\rfloor\in M`$ and $`h\geq1`$. See [the uniform injection](#a-uniform-injection-from-failure-of-half-concentration). | `Pigeonhole_Principle.exists_uniform_injection_of_half_concentration_failure` |
| If $`M`$ is countable, a $`\Pi_n`$-presented two-coloring of pairs and an excluded homogeneous size $`a\in M`$, $`a\geq2`$, are [preservable](#preservation-of-colorings) in a $`\Sigma_{n+1}`$-elementary $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ extension if and only if the color and opposite-color witness systems are concentrated. | `Pigeonhole_Principle.concentrated_iff_coloring_preservable` |
| For countable $`M`$, any family of such colorings with concentrated witness systems can be preserved in one countable cofinal $`\Sigma_{n+1}`$-elementary $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ extension, leaving any prescribed countable family of cuts unfilled. | `Pigeonhole_Principle.exists_extension_preserving_colorings` |
| If $`M`$ is countable, it has a countable cofinal $`\Sigma_{n+1}`$-elementary extension $`K\models I\Sigma_n+B\Sigma_{n+1}`$. This $`K`$ also satisfies $`\mathsf{WPHP}(\Sigma_{n+1})`$ and $`\mathsf{FRT}^{r}(\Sigma_{n+1})`$ for every $`r\in\mathbb N`$, $`r\geq1`$. A witness system from $`M`$ is total in $`K`$ exactly when all its inputs have witnesses below one bound in $`M`$. See [collection extensions](#collection-extensions). | `Pigeonhole_Principle.exists_collection_extension_with_bounded_witness_criterion` |

[^concentration-formulation]: The one-system equivalence is the singleton-family case of the cited theorem, using `Pigeonhole_Principle.WitnessSystem.halfConcentrated_iff_concentrated` to pass from half-concentration to concentration.

### Characterizations of pigeonhole principles and collection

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

The [randomness tests](#randomness-tests), the [sentence for the generalized pigeonhole principle](#one-sentence-for-the-generalized-pigeonhole-principle) $`\Gamma`$, the theories $`C,G,H,W`$, and the separator sentences $`\mathrm{Sep}_\varphi`$ are defined in [first-order consequences of randomness](#first-order-consequences-of-randomness). Inclusions here compare provable first-order consequences. The tree-test and ADR formulations give the same $`2\text{-}\mathsf{RAN}`$ models over $`\mathsf{RCA}_0`$ and the same consequence set $`H`$.

| Result | Lean declaration |
| --- | --- |
| There is a countable $`(M,\mathcal S)\models\mathsf{RCA}_0+2\text{-}\mathsf{RAN}+\neg\mathsf{GPHP}(\Sigma_2)+\neg\mathsf{WPHP}(\Sigma_2)`$, with randomness in both the tree-test and ADR formulations. One fixed $`\Sigma_2`$ formula $`\theta`$ and $`c\in M`$ satisfy: for every $`b\in M`$, some $`p\in M`$ makes $`\theta_p`$ define an injection $`[0,b)_M\to[0,c)_M`$. | `Pigeonhole_Principle.HalfMeasureTrees.ADR.exists_model_without_generalizedPigeonhole_and_weakPigeonhole`; `Pigeonhole_Principle.Randomness.universalGraphFormula_sigma2`; `Pigeonhole_Principle.HalfMeasureTrees.ADR.modelsRAN_iff_source` |
| $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ proves $`\mathrm{Sep}_\varphi`$ for every $`\Sigma_2`$ formula $`\varphi(u,a,j,z)`$. | `Pigeonhole_Principle.OrdinaryHenkinBridge.randomness_proves_separator_sentence` |
| There is a $`\Sigma_2`$ formula $`\varphi_{\mathrm d}(u,a,j,z)`$ and a countable $`M\models I\Sigma_1+\mathsf{GPHP}(\Sigma_2)+\neg\mathrm{Sep}_{\varphi_{\mathrm d}}`$. | `Pigeonhole_Principle.SeparatorDiagonal.exists_generalizedPigeonhole_model_without_diagonal_separator`; `Pigeonhole_Principle.SeparatorDiagonal.diagonalFormula_sigma` |
| $`G`$ and $`H`$ are incomparable: $`\Gamma\in G\setminus H`$ and $`\mathrm{Sep}_{\varphi_{\mathrm d}}\in H\setminus G`$, for the diagonal formula $`\varphi_{\mathrm d}`$ above. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.generalizedPigeonhole_randomness_incomparable_diagonal` |
| The ordinary first-order sentences valid in every $`\mathsf{RCA}_0`$ model with ADR relative 2-randomness are exactly $`H`$. They are incomparable with $`G`$, with the same fixed witnesses. | `Pigeonhole_Principle.HalfMeasureTrees.ADR.firstOrderConsequences_eq`; `Pigeonhole_Principle.HalfMeasureTrees.ADR.generalizedPigeonhole_randomness_incomparable` |
| $`C\subsetneq H\subsetneq W`$. **Source for $`C\subseteq H`$:** [Conidis–Slaman, §2 and Theorem 3.3][conidis-slaman], for their formalization of 2-randomness.[^conidis-slaman-formulation] | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences` |
| $`C\subsetneq G\subsetneq W`$. **Source:** [Wang, Corollary 5.4][wang], specialized to $`n=1`$. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences` |
| $`\mathrm{Th}_1(2\text{-}\mathsf{WWKL}_0(1/2))=W`$. In particular, $`H\subsetneq\mathrm{Th}_1(2\text{-}\mathsf{WWKL}_0(1/2))`$. **Source for the equality:** [BCWWY, Theorem 4.1][bcwwy]. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences` |
| $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ does not prove $`\mathsf{WPHP}(\Sigma_2)`$; a fixed instance is unprovable. | `Pigeonhole_Principle.FirstOrderComparison.Ordinary.rca0_ran_does_not_prove_wphp`; `Pigeonhole_Principle.FirstOrderComparison.Ordinary.fixed_wphp_not_mem_h` |
| Over $`I\Sigma_1`$, the separator scheme is equivalent to one fixed separator sentence and implies $`\mathsf{CARD}(\Sigma_2)`$. | `Pigeonhole_Principle.OrdinaryHenkinBridge.universal_separator_theory_closure_eq_separator_theory`; `Pigeonhole_Principle.OrdinaryHenkinBridge.separator_theory_proves_cardinality` |
| Over $`I\Sigma_1`$, the single sentence $`\Gamma`$, an instance of the generalized pigeonhole principle for a universal $`\Sigma_2`$ formula, is equivalent to the full scheme $`\mathsf{GPHP}(\Sigma_2)`$. | `Pigeonhole_Principle.OrdinaryHenkinBridge.gamma_theory_closure_eq_generalizedPigeonhole` |
| In every $`(M,\mathcal S)\models\mathsf{RCA}_0`$, for $`Y,Z\in\mathcal S`$, the tree-test and certificate-test definitions of 2-randomness relative to $`Z`$ are equivalent. | `Pigeonhole_Principle.certificate_random_iff_tree_random`; `Pigeonhole_Principle.certificate_random_iff_multitape_tree_random` |
| In every $`(M,\mathcal S)\models\mathsf{RCA}_0`$, for $`Y,Z\in\mathcal S`$, the tree-test and ADR definitions of 2-randomness relative to $`Z`$ are equivalent. | `Pigeonhole_Principle.HalfMeasureTrees.ADR.random_iff_source` |
| If $`M\models I\Sigma_1`$ admits an [amenable](#amenable-random-sets) set $`R\subseteq M`$ that is tree-test 2-random relative to $`\varnothing`$, there is $`\mathcal S\subseteq\mathcal P(M)`$ with $`(M,\mathcal S)\models\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ in both the tree-test and ADR formulations. If $`M`$ is countable, $`\mathcal S`$ can be countable. | `Pigeonhole_Principle.OracleMultitape.exists_randomness_expansion_of_amenable_random`; `Pigeonhole_Principle.OracleMultitape.exists_countable_randomness_expansion_of_amenable_random`; `Pigeonhole_Principle.HalfMeasureTrees.ADR.modelsRAN_iff_source` |

[^conidis-slaman-formulation]: Conidis–Slaman's Definition 1.1 uses limit-computable trees, and §1.3.1 places its interpretation in the context of $`B\Sigma_2`$. For the tree-test and ADR formulations used here, the lower inclusion is proved over $`\mathsf{RCA}_0`$ directly through the [separator scheme](#separator-sentences).

### Further constructions

| Result | Lean declaration |
| --- | --- |
| There are a fixed [halting-oracle program](#programs-and-universal-finite-sequences) and a parameter-free $`\Sigma_2`$ formula $`\chi(x)`$ such that, in every $`M\models\mathsf{PA}`$, the program enumerates a coded finite sequence $`s`$ and $`\chi(x)`$ holds exactly for the values occurring in $`s`$. The theory $`\mathsf{PA}`$ proves finiteness. For every coded sequence $`t`$ in $`M`$ extending $`s`$, there is a $`\Sigma_1`$-elementary end extension $`N\models\mathsf{PA}`$ in which the program's sequence is exactly $`t`$ and $`\chi(x)`$ holds exactly for its values. **Source:** [Hamkins, Theorem 18][hamkins], the $`n=1`$ case of the higher-complexity universal algorithm; Hamkins notes that the theorem was independently observed by Rasmus Blanck. | `Pigeonhole_Principle.UniversalSequence.OrderedMachine.exists_universal_finite_sequence_program` |
| In the [coded product-thinning theorem](#coded-product-thinning), restricting each of $`h`$ factors by $`12h`$ tower iterations bounds every coded clique in the combined images of $`k`$ maps by $`3\cdot6^h k`$, for $`h,k\in\mathbb N`$ with $`k\geq1`$. | `Pigeonhole_Principle.exists_product_thinning_with_clique_bound` |

## Notation and principles

Let $`M`$ be a model of arithmetic. Indices in $`\mathbb N`$ are standard natural numbers; elements of $`M`$ may be nonstandard. For $`b\in M`$, write $`[0,b)_M=\lbrace x\in M\mid x\lt b\rbrace`$. For $`q\in\mathbb N`$ and $`\bar p\in M^q`$, $`\theta_{\bar p}`$ denotes the instance of $`\theta`$ obtained by fixing its parameter variables to $`\bar p`$. For $`S\subseteq M`$ and $`r\in\mathbb N`$, $`[S]^r`$ denotes the $`r`$-element subsets of $`S`$.

For $`m\in\mathbb N`$, the formula classes are **strictly prenex**. The classes $`\Sigma_0=\Pi_0=\Delta_0`$ consist of bounded formulas. Recursively, $`\Sigma_{m+1}`$ consists of formulas $`\exists\bar u\,\psi`$ with $`\psi\in\Pi_m`$, and $`\Pi_{m+1}`$ consists of formulas $`\forall\bar u\,\psi`$ with $`\psi\in\Sigma_m`$. The tuple $`\bar u`$ may be empty. Arbitrary bounded quantification outside the bounded matrix is not included in these classes.

A **coded set** $`X\subseteq[0,b)_M`$, where $`b\in M`$, is represented by the binary digits of a code $`c\in M`$ with $`c\lt2^b`$. Coded sequences and functions are represented by numerical tables in $`M`$. Their lengths and cardinalities are computed in $`M`$ and may be nonstandard.

In the following table, $`m,r\in\mathbb N`$ satisfy $`m,r\geq1`$. For second-order principles, use $`(M,\mathcal S)`$ with $`\mathcal S\subseteq\mathcal P(M)`$. In $`\mathsf{FRT}^r_k`$, $`k\in M`$ and $`k\gt0`$.

| Notation | Meaning |
| --- | --- |
| $`\mathsf{WPHP}(\Sigma_m)`$ (weak pigeonhole principle for $`\Sigma_m`$ formulas) | For every $`b\in M`$ with $`b\gt0`$, no $`\Sigma_m`$ formula with parameters defines an injection $`[0,2b)_M\to[0,b)_M`$. |
| $`\mathsf{GPHP}(\Sigma_m)`$ (generalized pigeonhole principle for $`\Sigma_m`$ formulas) | For every $`\Sigma_m`$ formula $`\theta`$ and every $`c\in M`$, there is $`b\in M`$ such that no parameter instance of $`\theta`$ defines an injection $`[0,b)_M\to[0,c)_M`$. |
| $`\mathsf{CARD}(\Sigma_m)`$ (cardinality principle for $`\Sigma_m`$ formulas) | For every $`c\in M`$, no $`\Sigma_m`$ formula with parameters defines an injection from all of $`M`$ into $`[0,c)_M`$. |
| $`\mathsf{FRT}^{r}_{k}(\Sigma_m)`$ (finite Ramsey theorem for $`\Sigma_m`$ formulas, arity $`r`$, and $`k`$ colors) | For every $`\Sigma_m`$ formula $`\theta`$ and every $`a\in M`$, there is $`b\in M`$ such that every parameter instance of $`\theta`$ defining a $`k`$-coloring of the $`r`$-element subsets of $`[0,b)_M`$ has a coded homogeneous set of size $`a`$. |
| $`\mathsf{FRT}^{r}(\Sigma_m)`$ | $`\mathsf{FRT}^{r}_{k}(\Sigma_m)`$ for every positive $`k\in M`$. |
| $`I\Sigma_m`$ | Induction for $`\Sigma_m`$ formulas with parameters. |
| $`B\Sigma_m`$ | Collection for $`\Sigma_m`$ formulas with parameters. |
| $`2\text{-}\mathsf{RAN}`$ (relative 2-randomness principle) | For every $`Z\in\mathcal S`$, there is $`Y\in\mathcal S`$ that is [2-random](#randomness-tests) relative to $`Z`$: every relative tree test has a level $`i\in M`$ such that $`Y`$ is a path through none of its trees $`T_{i,j}`$, $`j\in M`$. The ADR formulation is equivalent over $`\mathsf{RCA}_0`$. |
| $`2\text{-}\mathsf{WWKL}_0(1/2)`$ | $`\mathsf{RCA}_0`$ plus the assertion that, for every $`Z\in\mathcal S`$, every $`\Delta^0_2(Z)`$ binary tree satisfying the [half-measure condition](#half-measure-trees) has a path in $`\mathcal S`$. |

The formulations of the weak pigeonhole principle and the half-measure tree principle follow [BCWWY, Definitions 2.5 and 3.1][bcwwy]. The cardinality and generalized pigeonhole principles originate in [Kaye, §§3.1–3.2][kaye]; their restrictions by formula complexity and the notation for definable versions of the finite Ramsey theorem follow [Wang, §2][wang-formalizations].

The underlying development uses the language $`\lbrace 0,1,+,\cdot,x\mapsto2^x,\leq\rbrace`$. The ordinary-language versions of the finite Ramsey theorem use $`\lbrace 0,1,+,\cdot,\lt\rbrace`$. The comparisons of $`C,G,H,W`$, the separator consequences of $`2\text{-}\mathsf{RAN}`$, and the stated nonprovability results also have ordinary-language formalizations in $`\lbrace 0,1,+,\cdot,\leq\rbrace`$.

A two-coloring $`c:[S]^2\to\lbrace0,1\rbrace`$, where $`S\subseteq M`$, is **transitive** if, for every $`x,y,z\in S`$ with $`x\lt y\lt z`$, equality of the colors of $`\lbrace x,y\rbrace`$ and $`\lbrace y,z\rbrace`$ implies that $`\lbrace x,z\rbrace`$ has that same color.

## Explicit Ramsey bounds

Fix standard $`n,r\in\mathbb N`$ with $`n,r\geq1`$. For positive number variables $`a,k`$, define

```math
E_1(a,k)=k(a-1)+1.
```

```math
E_{r+1}(a,k)=(E_r(a,k)+1)k^{\binom{E_r(a,k)}{r}}.
```

This is an **Erdős–Rado-type bound**, obtained from the successive refinement argument in [Erdős–Rado, Theorem 1 and its proof, pp. 420–423][erdos-rado]. For each strictly prenex $`\Sigma_n`$ coloring formula, $`I\Sigma_n`$ proves that every $`k`$-coloring it defines on the $`r`$-element subsets of $`[0,E_r(a,k))`$ has a coded homogeneous set of size $`a`$, uniformly in positive $`a,k`$ and the formula's number parameters.

For two-colorings of pairs, $`I\Sigma_n`$ also proves the classical [Erdős–Szekeres binomial bound, p. 466, equation (3)][erdos-szekeres]: every such $`\Sigma_n`$-definable coloring of the pairs from $`[0,b)`$ has a coded homogeneous set of size $`a`$ when

```math
b=\binom{2a-2}{a-1}.
```

Consequently, both bounds hold in every $`M\models I\Sigma_n`$, with the intervals, arithmetic, parameters, and coded homogeneous sets interpreted in $`M`$; the positive values $`a,k\in M`$ may be nonstandard.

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

A **weight** is a coded function $`\mu:X\to M`$ with $`\mu(X)=\sum_{x\in X}\mu(x)\gt0`$, the sum being computed in $`M`$. The system is **concentrated** if, for every weight $`\mu`$ and every $`k\in\mathbb N`$ with $`k\geq1`$, there is $`B\in M`$ such that

```math
k\mu(X\setminus X_{\lt B})\lt \mu(X).
```

**Half-concentration** requires this inequality for every weight $`\mu`$ with $`k=2`$.

In every model of $`I\Sigma_0`$, half-concentration is equivalent to concentration.

`Pigeonhole_Principle.WitnessSystem.halfConcentrated_iff_concentrated`

For nonempty $`X`$, the half-concentration inequality with unit weight $`\mu(x)=1`$ for $`x\in X`$ says that more than half the elements of $`X`$ belong to $`X_{\lt B}`$. Requiring this unit-weight condition for every nonempty total $`\Pi_n`$ system is also equivalent to $`\mathsf{WPHP}(\Sigma_{n+1})`$.

### Preservation and unfilled cuts

For $`m\in\mathbb N`$, an extension $`K\supseteq M`$ is $`\Sigma_m`$-elementary, written $`M\preccurlyeq_{\Sigma_m}K`$, if every strictly prenex $`\Sigma_m`$ formula with parameters from $`M`$ has the same truth value in $`M`$ and $`K`$.

An extension $`K\supseteq M`$ is an **end extension** if, for every $`x\in M`$ and $`y\in K`$, $`y\leq x`$ implies $`y\in M`$.

An extension $`K\supseteq M`$ is **cofinal** if, for every $`y\in K`$, there is $`x\in M`$ with $`y\leq x`$.

For an extension $`K\supseteq M`$, a witness system from $`M`$ is interpreted using the same formula, parameters, and domain code. Concentration is **preserved** if the interpreted system is concentrated in $`K`$, with its domain and weights coded in $`K`$.

A **cut** $`I\subseteq M`$ is nonempty, proper, downward closed, and closed under successor. The extension $`K`$ **leaves $`I`$ unfilled** if, for every $`y\in K`$, either $`y\leq a`$ for some $`a\in I`$, or $`b\leq y`$ for some $`b\in M\setminus I`$.

### Chains preserving concentration

Suppose $`M`$ is countable, and let $`\mathcal I\subseteq\mathcal P(M)`$ be a countable family of cuts. There is a chain of countable models of $`I\Sigma_n`$,

```math
M=M_0\preccurlyeq_{\Sigma_{n+1}}M_1
\preccurlyeq_{\Sigma_{n+1}}M_2\preccurlyeq_{\Sigma_{n+1}}\cdots,
```

with cofinal inclusions. Its union $`K=\bigcup_{i\in\mathbb N}M_i`$ is countable and satisfies $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$. Each $`M_i`$ is cofinal and $`\Sigma_{n+1}`$-elementary in $`K`$. For every $`i,j\in\mathbb N`$ with $`i\leq j`$, every concentrated $`\Pi_n`$ witness system in $`M_i`$ stays concentrated in $`M_j`$ and in $`K`$. The model $`K`$ leaves every $`I\in\mathcal I`$ unfilled.

`Pigeonhole_Principle.concentration_iff_preservable_in_weakPigeonhole_extension`

### Simultaneous preservation and universality

Suppose $`M`$ is countable, and let $`\mathcal I\subseteq\mathcal P(M)`$ be a countable family of cuts of $`M`$. There is a countable cofinal $`\Sigma_{n+1}`$-elementary extension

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

### Definable criterion and dual universality

For $`q\in\mathbb N`$ and each $`\Pi_n`$ formula $`\rho(x,z,\bar p)`$ with $`q`$ parameter variables, there is a $`\Pi_{n+2}`$ formula $`\mathrm{HC}_{\rho}(\bar p)`$ chosen independently of the model. For $`\bar p\in M^q`$, the assertion $`M\models\mathrm{HC}_{\rho}(\bar p)`$ means that the system $`(\rho,[0,b)_M,\bar p)`$ is half-concentrated for every $`b\in M`$ with $`b\gt0`$. This uses all coded weights with positive total weight, as in [half-concentration](#witness-systems-and-concentration).

`Pigeonhole_Principle.universalHCFormula_iff`

For countable $`M`$ and a prescribed countable family of cuts, there is one countable cofinal $`\Sigma_{n+1}`$-elementary extension $`K\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ leaving those cuts unfilled and satisfying the following equivalences simultaneously for every $`q`$, $`\rho`$, and $`\bar p`$ as above:

```math
K\models\forall x\,\exists z\,\rho(x,z,\bar p)
\quad\Longleftrightarrow\quad
M\models\mathrm{HC}_{\rho}(\bar p).
```

These conditions are also equivalent to the existence of an extension $`L\supseteq M`$ satisfying

```math
M\preccurlyeq_{\Sigma_{n+1}}L,\qquad
L\models I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1}),
```

and $`L\models\forall x\,\exists z\,\rho(x,z,\bar p)`$. Number quantifiers in these sentences range over the model in which the sentence is evaluated.

For every $`q\in\mathbb N`$ and $`\bar a\in M^q`$, this same $`K`$ satisfies a $`\Pi_{n+2}`$ formula $`\alpha(\bar a)`$ exactly when some such $`L`$ satisfies it. It satisfies a $`\Sigma_{n+2}`$ formula $`\beta(\bar a)`$ exactly when every such $`L`$ satisfies it. Here $`L`$ has arbitrary cardinality and need not be cofinal over $`M`$.

If $`M\models\neg\mathrm{HC}_{\rho}(\bar p)`$, there is one $`b\in M`$ with $`b\gt0`$ such that every such $`L`$ contains $`x\in[0,b)_L`$ with

```math
L\models\forall z\,\neg\rho(x,z,\bar p).
```

The bound $`b`$ is chosen before $`L`$; the input $`x`$ may depend on $`L`$.

`Pigeonhole_Principle.exists_pi_universal_weakPigeonhole_extension`

### A uniform injection from failure of half-concentration

For each witness formula $`\rho\in\Pi_n`$, there is a formula $`\theta\in\Sigma_{n+1}`$ such that the following holds in every model $`M\models I\Sigma_n`$. If a total system based on $`\rho`$ has a weight $`\mu`$ with $`V=\mu(X)\in M`$, $`V\gt0`$, and, for every $`B\in M`$,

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

For a coded set $`R\subseteq M`$, a **coded orientation** of $`[R]^2`$ chooses exactly one of $`x\to y`$ and $`y\to x`$ for each pair of distinct $`x,y\in R`$, with the directed edges represented by a code in $`M`$. An **out-neighbor** of $`x\in R`$ is a vertex $`y\in R`$ for which $`x\to y`$.

**Star condition.** For every $`a\in M`$ with $`a\geq2`$, there is $`N\in M`$ such that every coloring instance with no coded homogeneous set of size $`a`$ satisfies the following. For every coded $`R\subseteq S`$ with $`|R|\geq N`$ and every coded orientation of $`[R]^2`$, there are $`x\in R`$ and $`i\in\lbrace 0,1\rbrace`$ such that, for every $`B\in M`$, there is an out-neighbor $`y\in R`$ of $`x`$ for which $`\lbrace x,y\rbrace`$ has color $`i`$ and is unresolved at $`B`$.

**Block condition.** For every $`a,t,k,\ell\in M`$ with $`a\geq2`$ and $`t,k,\ell\gt0`$, there is $`D\in M`$ such that every coloring instance with no coded homogeneous set of size $`a`$ satisfies the following. For every coded $`R\subseteq S`$, every coded orientation of $`[R]^2`$, and every coded sequence $`(A_j)_{j\in[0,D)_M}`$ of pairwise disjoint subsets of $`R`$ of size $`\ell`$, there is $`j\in[0,D)_M`$ such that every $`x\in A_j`$ has these properties:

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

Let $`M\models I\Sigma_n`$ be countable. Fix a [coloring instance](#star-and-block-conditions) on a coded set $`S\subseteq M`$, given by a $`\Pi_n`$ presentation with parameters $`\bar{p}\in M^q`$, where $`q\in\mathbb N`$, and fix $`a\in M`$ with $`a\geq2`$. **Preservation** means that the same presentation and codes define a two-coloring in the extension and still have no coded homogeneous set of size $`a`$.

The two witness systems in the restricted star and block conditions describe color witnesses and opposite-color witnesses in coded $`a`$-element subsets. Preservation in a $`\Sigma_{n+1}`$-elementary extension satisfying $`I\Sigma_n+\mathsf{WPHP}(\Sigma_{n+1})`$ is equivalent to concentration of these two systems. An entire family satisfying this criterion can be preserved in one cofinal extension, while leaving any prescribed countable family of cuts unfilled.

## First-order consequences of randomness

### Randomness tests

The tree-test definition follows [Nies–Shafer, Definitions 3.5–3.7][nies-shafer]. They call the relative 2-randomness existence principle $`2\text{-}\mathsf{MLR}`$; it is denoted $`2\text{-}\mathsf{RAN}`$ here.

Let $`M\models I\Sigma_1`$, and let $`Y,Z\subseteq M`$ be [amenable](#amenable-random-sets). Write $`2^\ell_M`$ for the coded binary strings of length $`\ell\in M`$, and $`2^{\lt M}=\bigcup_{\ell\in M}2^\ell_M`$. A binary tree $`T\subseteq2^{\lt M}`$ is closed under initial segments. Write $`Y\in[T]`$ when every coded initial segment of $`Y`$ belongs to $`T`$.

A **tree test relative to $`Z`$** is a program $`e\in M`$, total with oracle $`Z`$, defining trees $`T_{i,j}\subseteq2^{\lt M}`$ for $`i,j\in M`$ by

```math
\sigma\in T_{i,j}
\quad\Longleftrightarrow\quad
e^Z(i,j,\sigma)\downarrow=1
\qquad(\sigma\in M).
```

For every $`i,d\in M`$, there must be $`\ell\in M`$ such that the set

```math
A=\bigcup_{j\in[0,d+1)_M}(T_{i,j}\cap2^\ell_M)
```

is coded in $`M`$ and satisfies

```math
2^i|A|\leq2^\ell.
```

The set $`Y`$ is **tree-test 2-random relative to $`Z`$** if, for every such test, there is $`i\in M`$ with

```math
(\forall j\in M)\quad\neg(Y\in[T_{i,j}]).
```

All programs, indices, computation witnesses, and lengths in this definition range over $`M`$. Programs use the formalized oracle-program numbering; [uniform translations to and from oracle multitape Turing machines](#programs-and-universal-finite-sequences) preserve computations. “2-random” without an oracle means relative to $`\varnothing`$.

Following [Avigad–Dean–Rute (ADR), §3, immediately before Proposition 3.6][adr], $`Y`$ is **ADR 2-random relative to $`Z`$** if every sequence $`(A_i)_{i\in M}`$ of $`\Sigma^0_2(Z)`$ classes with uniformly $`Z`$-computable presentations and $`\mu(A_i)\leq2^{-i}`$ has some $`i\in M`$ with $`Y\notin A_i`$, where measure is interpreted through strict $`\Pi^0_2(Z)`$ presentations of the complements (Lean: `Pigeonhole_Principle.HalfMeasureTrees.ADR.Random`). A complement presentation $`A_i^{\mathrm c}=\bigcap_d\bigcup_j B_{i,d,j}`$ is **strict** when, for every $`d\leq d'`$, each nonempty listed cylinder $`B_{i,d',j'}`$ is contained in some listed cylinder $`B_{i,d,j}`$.

For $`Z\in\mathcal S`$ in a model $`(M,\mathcal S)\models\mathsf{RCA}_0`$, `Pigeonhole_Principle.HalfMeasureTrees.ADR.Presentation.exists_shifted_treeTest` matches the tree component $`\bigcup_j[T_{i,j}]`$ with the ADR component $`A_{i+1}`$, leaving slack in the measure bound. Strictness transports finite covers across the bounded family of rows, and synchronizing their computation witnesses uses only $`\Sigma^0_1(Z)`$-collection, available in $`\mathsf{RCA}_0`$.

The **certificate-test definition** uses a program $`e\in M`$ with oracle $`Z`$. A certificate $`(\sigma,w)`$, with $`\sigma\in2^{\lt M}`$ and $`w\in M`$, is accepted at level $`i\in M`$ if the program never outputs $`0`$ on input $`(i,\sigma,w,s)`$, for any $`s\in M`$. For every $`i,k\in M`$ and every coded prefix-free list $`(\sigma_h)_{h\in[0,k)_M}`$ with coded witnesses $`(w_h)_{h\in[0,k)_M}`$ accepted at level $`i`$, the test must satisfy

```math
2^i\sum_{h\in[0,k)_M}2^{\ell-|\sigma_h|}\leq2^\ell
```

for every $`\ell\in M`$ at least as large as the lengths of the listed strings. All lists, sums, and lengths are computed in $`M`$. A set passes the test if some level $`i\in M`$ has no accepted certificate whose string is an initial segment of the set.

For $`(M,\mathcal S)\models\mathsf{RCA}_0`$ and $`Y,Z\in\mathcal S`$, the certificate-test, tree-test, and ADR definitions of 2-randomness relative to $`Z`$ are equivalent. Passing the certificate tests is equivalent to tree-test randomness for both oracle programs and oracle multitape Turing machines, by `Pigeonhole_Principle.certificate_random_iff_tree_random` and `Pigeonhole_Principle.certificate_random_iff_multitape_tree_random`; `Pigeonhole_Principle.HalfMeasureTrees.ADR.random_iff_source` gives the ADR equivalence.

### First-order theories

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

The syntax defining $`H`$ uses the [tree-test formulation](#randomness-tests) of $`2\text{-}\mathsf{RAN}`$. The theorem `Pigeonhole_Principle.HalfMeasureTrees.ADR.holds_ordinaryRanSentence` proves that this same checked sentence expresses the ADR existence principle over $`\mathsf{RCA}_0`$. Independently defining the ADR first-order consequences by truth in all its $`\mathsf{RCA}_0`$ models, `Pigeonhole_Principle.HalfMeasureTrees.ADR.firstOrderConsequences_eq` identifies them with $`H`$ by soundness and completeness. Thus both formulations have the displayed provable first-order consequences.

In these definitions, the schemes for $`C,G,W`$ use strictly prenex $`\Sigma_2`$ formulas in the language with $`2^x`$. Lean translates the displayed theories into $`\lbrace0,1,+,\cdot,\leq\rbrace`$, with the ordinary $`I\Sigma_1`$ base, using `Pigeonhole_Principle.OrdinaryRelative.ordinaryFirstOrderTheory`, and takes their ordinary first-order consequences. The translation preserves provability by `Pigeonhole_Principle.OrdinaryHenkinBridge.calculusProvable_firstOrder_iff`.

The theories $`G`$ and $`H`$ are incomparable. The witnesses are $`\Gamma\in G\setminus H`$, defined below, and $`\mathrm{Sep}_{\varphi_{\mathrm d}}\in H\setminus G`$, for the [diagonal separator formula](#separator-sentences).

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

### One sentence for the generalized pigeonhole principle

Fix the universal $`\Sigma_2`$ formula $`U(p,x,y)`$ used in the formalization. In every $`M\models I\Sigma_1`$, each $`\Sigma_2`$-definable binary relation with number parameters is represented by $`U(p,x,y)`$ for a suitable $`p\in M`$.

The sentence $`\Gamma`$ is the instance of the generalized pigeonhole principle for $`U`$: for every $`c\in M`$, there is $`b\in M`$ such that, for every $`p\in M`$, the relation $`U(p,x,y)`$ does not define an injection $`[0,b)_M\to[0,c)_M`$. The bound $`b`$ is chosen before $`p`$. Over $`I\Sigma_1`$, this one sentence is equivalent to the full scheme $`\mathsf{GPHP}(\Sigma_2)`$.

### Half-measure trees

The theory $`2\text{-}\mathsf{WWKL}_0(1/2)`$ is $`\mathsf{RCA}_0`$ plus the following assertion in a second-order model $`(M,\mathcal S)`$, where $`\mathcal S\subseteq\mathcal P(M)`$. For every $`Z\in\mathcal S`$ and every $`\Delta^0_2(Z)`$ binary tree $`T`$, if, for every $`\ell\in M`$, there is a coded set $`A_\ell`$ of nodes of $`T`$ of length $`\ell`$ with $`2|A_\ell|\geq2^\ell`$, then $`T`$ has a path $`Y\in\mathcal S`$.

Here $`\Delta^0_2(Z)`$ means definable in $`M`$, with number parameters and the predicate $`Z`$, by both a strictly prenex $`\Sigma^0_2(Z)`$ formula and a strictly prenex $`\Pi^0_2(Z)`$ formula.

`Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences`

### Separator sentences

For a strictly prenex $`\Sigma_2`$ formula $`\varphi(u,a,j,z)`$ in the language with $`2^x`$, the sentence $`\mathrm{Sep}_\varphi`$ states that there is no parameter $`z\in M`$ for which $`\varphi(u,a,j,z)`$ defines a partial injection

```math
[0,2^{2j+1})_M\rightharpoonup[0,2^j)_M
```

for every $`j\in M`$, with totality for cofinally many $`j\in M`$. Thus the same $`z`$ is used for all $`j`$, and for every $`i\in M`$ there would be some $`j\in M`$, $`j\geq i`$, at which the partial injection is total. Here $`u\in[0,2^{2j+1})_M`$ and $`a\in[0,2^j)_M`$.

`Pigeonhole_Principle.Randomness.SeparatorSyntax.sentence_iff` identifies the formal separator sentence with this condition.

In ordinary-language consequence statements, $`\mathrm{Sep}_\varphi`$ denotes the translation of the complete separator sentence, `Pigeonhole_Principle.OrdinaryRelative.ordinarySeparatorSentence φ`; its interpretation over $`I\Sigma_1`$ is given by `Pigeonhole_Principle.OrdinaryRelative.holds_ordinarySeparatorSentence`.

The separator scheme consists of these sentences for all $`\varphi\in\Sigma_2`$. It is implied by $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$. Over $`I\Sigma_1`$, it is equivalent to one fixed instance and implies $`\mathsf{CARD}(\Sigma_2)`$. The ADR implication is `Pigeonhole_Principle.HalfMeasureTrees.ADR.separator_sentence_of_randomness`; `Pigeonhole_Principle.HalfMeasureTrees.ADR.diagonal_separator_consequence_and_not_provable` states explicitly that the diagonal separator is an ADR first-order consequence unprovable from $`I\Sigma_1+\mathsf{GPHP}(\Sigma_2)`$.

The countermodel construction supplies one fixed diagonal formula $`\varphi_{\mathrm d}(u,a,j,z)\in\Sigma_2`$ for which $`\mathrm{Sep}_{\varphi_{\mathrm d}}`$ fails in a countable model of $`I\Sigma_1+\mathsf{GPHP}(\Sigma_2)`$. This is the sentence in $`H\setminus G`$ named in the result table.

The formula $`\varphi_{\mathrm d}`$ is obtained from the fixed parameter-free $`\Sigma_2`$ occurrence formula $`\chi`$ of a [universal finite sequence](#programs-and-universal-finite-sequences). In every $`M\models I\Sigma_1`$, for $`u,a,j,z\in M`$, $`\varphi_{\mathrm d}(u,a,j,z)`$ holds exactly when $`\chi(\langle z,\langle j,\langle u,a\rangle\rangle\rangle)`$ holds, where the brackets denote the arithmetic pairing function.

`Pigeonhole_Principle.SeparatorDiagonal.formula_iff`; `Pigeonhole_Principle.SeparatorDiagonal.diagonalOccurrence_program`

### Amenable random sets

A set $`R\subseteq M`$ is **amenable** if $`R\cap[0,b)_M`$ is coded in $`M`$ for every $`b\in M`$. Every member of the second-order domain of a model of $`\mathsf{RCA}_0`$ is amenable. The expansion result in the table assumes that $`M\models I\Sigma_1`$ and that $`R`$ is amenable and tree-test 2-random relative to $`\varnothing`$, using the [tree tests above](#randomness-tests). It concludes the existence of $`\mathcal S\subseteq\mathcal P(M)`$ satisfying $`\mathsf{RCA}_0+2\text{-}\mathsf{RAN}`$ in both the tree-test and ADR formulations.

The cited expansion theorems use oracle multitape tree tests. For the empty oracle, `Pigeonhole_Principle.OracleMultitape.sourceRandom_iff_certificate` and `Pigeonhole_Principle.Randomness.rand_iff_sourceRandom` identify their randomness hypothesis with the program-numbered tree-test definition above. The conclusions use `Pigeonhole_Principle.OracleMultitape.modelsRAN_iff_arithmetic` to pass to the tree-test principle and `Pigeonhole_Principle.HalfMeasureTrees.ADR.modelsRAN_iff_source` to pass to the equivalent ADR principle.

## Programs and universal finite sequences

The formalized oracle-program numbering has uniform translations to and from oracle multitape Turing machines with a fixed standard number of tapes. These translations preserve computations in every model of $`I\Sigma_1(Z)`$, where induction formulas may use the oracle predicate $`Z\subseteq M`$.

`Pigeonhole_Principle.OracleMultitape.uniform_numbering_equivalence`

The universal finite-sequence result uses this multitape-machine model. In $`M\models\mathsf{PA}`$, the oracle is the internally interpreted halting set

```math
J_M=\lbrace e\in M\mid e^\varnothing(0)\downarrow=0\rbrace.
```

Here $`e^\varnothing`$ uses the oracle-program numbering from the randomness tests; the sequence itself is computed by a multitape Turing machine with oracle $`J_M`$.

The program and the parameter-free $`\Sigma_2`$ occurrence formula $`\chi(x)`$ are fixed independently of $`M`$. If its sequence in $`M`$ is $`s`$ and a coded sequence $`t`$ in $`M`$ extends $`s`$, the asserted $`\Sigma_1`$-elementary end extension $`N\models\mathsf{PA}`$ has program sequence exactly $`t`$, computed using $`J_N`$. In $`N`$, $`\chi(x)`$ holds exactly for the values appearing in $`t`$, for $`x\in N`$.

## Coded product thinning

Let $`M\models I\Sigma_1`$, let $`h,k\in\mathbb N`$ with $`k\geq1`$, and let $`\eta\in M`$ be nonstandard. The internal tower function is defined by

```math
T_0(x)=x.
```

```math
T_{g+1}(x)=2^{4T_g(x)}\qquad(g,x\in M).
```

Fix $`d\in M`$ with $`d\geq3`$. For each $`j\in\mathbb N`$ with $`j\lt h`$, let $`\ell_j\in M`$ and let $`V_j\subseteq M`$ be coded with size $`T_\eta(\ell_j)`$. The product $`\prod_{j\lt h}[V_j]^2`$ consists of tuples $`(e_0,\ldots,e_{h-1})`$ with $`e_j\in[V_j]^2`$ for every $`j\lt h`$.

Given a coded family of $`k`$ maps from this product into $`[[0,d)_M]^3`$, there are coded $`W_j\subseteq V_j`$ of size $`T_{\eta-12h}(\ell_j)`$ with the following property. Let $`\mathcal E\subseteq[[0,d)_M]^3`$ be the union of the images of the maps restricted to $`\prod_{j\lt h}[W_j]^2`$. Every **coded clique**, meaning a coded set $`A\subseteq[0,d)_M`$ with $`[A]^3\subseteq\mathcal E`$, has size at most $`3\cdot6^h k`$. The sequences of sets and maps are coded in $`M`$.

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

## Source acknowledgments

[Third-party source adaptations](THIRD_PARTY_NOTICES.md) records the upstream sources, adapted declarations, and modification notices for code adapted from PaperLib and Foundation. The [vendor documentation](vendor/README.md) lists the bundled dependencies and their licenses.

## References

- **Avigad–Dean–Rute (ADR).** Jeremy Avigad, Edward T. Dean, and Jason Rute. “Algorithmic randomness, reverse mathematics, and the dominated convergence theorem.” *Annals of Pure and Applied Logic* 163(12) (2012), 1854–1864. [doi:10.1016/j.apal.2012.05.010](https://doi.org/10.1016/j.apal.2012.05.010). [arXiv:1106.0775v3](https://arxiv.org/abs/1106.0775v3). See §3, the definition immediately before Proposition 3.6.
- **Barmpalias et al. (Tianyuan problems).** George Barmpalias et al. “Open Problems in Computability Theory and Descriptive Set Theory.” Problems presented at the Tianyuan Workshop on Computability Theory and Descriptive Set Theory, 16–20 June 2025. [arXiv:2507.03972v1](https://arxiv.org/abs/2507.03972v1), submitted 5 July 2025. See §5 (Wei Wang), Problems 12–13.
- **BCWWY.** David Belanger, C. T. Chong, Wei Wang, Tin Lok Wong, and Yue Yang. “Where pigeonhole principles meet König lemmas.” *Transactions of the American Mathematical Society* 374(11) (2021), 8275–8303. [arXiv:1912.03487v1](https://arxiv.org/abs/1912.03487v1), submitted 7 December 2019. Numbered results and definitions cited here follow arXiv v1; see Definitions 2.5 and 3.1, Theorem 2.3, Corollary 3.15, and Theorem 4.1.
- **Conidis–Slaman.** Chris J. Conidis and Theodore A. Slaman. “Random reals, the rainbow Ramsey theorem, and arithmetic conservation.” *The Journal of Symbolic Logic* 78(1) (2013), 195–206. [doi:10.2178/jsl.7801130](https://doi.org/10.2178/jsl.7801130). See §2 and Theorem 3.3 for the cardinality lower bound in their formalization of relative 2-randomness.[^conidis-slaman-formulation]
- **Dimitracopoulos–Paris.** C. Dimitracopoulos and J. Paris. “The Pigeonhole Principle and Fragments of Arithmetic.” *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 32 (1986), 73–80. [doi:10.1002/malq.19860320109](https://doi.org/10.1002/malq.19860320109).
- **Erdős–Rado.** P. Erdős and R. Rado. “Combinatorial Theorems on Classifications of Subsets of a Given Set.” *Proceedings of the London Mathematical Society*, Series 3, 2(1) (1952), 417–439. [doi:10.1112/plms/s3-2.1.417](https://doi.org/10.1112/plms/s3-2.1.417). See Theorem 1 and its proof, pp. 420–423.
- **Erdős–Szekeres.** P. Erdős and G. Szekeres. “A combinatorial problem in geometry.” *Compositio Mathematica* 2 (1935), 463–470. [Original article](https://numdam.org/item/CM_1935__2__463_0/). See p. 466, equation (3).
- **Hamkins.** Joel David Hamkins. “The Modal Logic of Arithmetic Potentialism and the Universal Algorithm.” *Philosophia Mathematica* 34(1) (2026), 137–182. [doi:10.1093/philmat/nkag001](https://doi.org/10.1093/philmat/nkag001). [arXiv:1801.04599v5](https://arxiv.org/abs/1801.04599v5), first posted 2018; see §4.1, Theorem 18, p. 16 of the [v5 PDF](https://arxiv.org/pdf/1801.04599v5#page=16).
- **Kaye.** Richard Kaye. “The Theory of κ-like Models of Arithmetic.” *Notre Dame Journal of Formal Logic* 36(4) (1995), 547–559. [doi:10.1305/ndjfl/1040136915](https://doi.org/10.1305/ndjfl/1040136915). See §§3.1–3.2, pp. 550–551.
- **Nies–Shafer.** André Nies and Paul Shafer. “Randomness notions and reverse mathematics.” *The Journal of Symbolic Logic* 85(1) (2020), 271–299. [doi:10.1017/jsl.2019.50](https://doi.org/10.1017/jsl.2019.50). [arXiv:1808.02746](https://arxiv.org/abs/1808.02746). See Definitions 3.5–3.7.
- **Paris–Kirby.** J. B. Paris and L. A. S. Kirby. “Σₙ-Collection Schemas in Arithmetic.” In *Logic Colloquium ’77*, *Studies in Logic and the Foundations of Mathematics* 96, North-Holland, 1978, 199–209. [doi:10.1016/S0049-237X(08)72003-2](https://doi.org/10.1016/S0049-237X(08)72003-2).
- **Wang.** Wei Wang. “Finite Combinatorics and Fragments of Arithmetic.” [arXiv:2506.17943v2](https://arxiv.org/abs/2506.17943v2), first posted 2025; revised 2026. See §2, Proposition 3.1(2), (3), (5), Corollary 5.4, and §7.

[adr]: https://arxiv.org/html/1106.0775v3#S3
[bcwwy]: https://arxiv.org/html/1912.03487v1
[conidis-slaman]: https://doi.org/10.2178/jsl.7801130
[erdos-rado]: https://www.cs.umd.edu/~gasarch/TOPICS/canramsey/ErdosRado2.pdf
[erdos-szekeres]: https://www.numdam.org/article/CM_1935__2__463_0.pdf
[hamkins]: https://arxiv.org/html/1801.04599v5#S4.SS1
[nies-shafer]: https://peshafer.github.io/NiesShaferRMofRandomness.pdf
[wang]: https://arxiv.org/html/2506.17943v2#S5
[dimitracopoulos-paris]: https://doi.org/10.1002/malq.19860320109
[kaye]: https://projecteuclid.org/journals/notre-dame-journal-of-formal-logic/volume-36/issue-4/The-Theory-of-kappa-like-Models-of-Arithmetic/10.1305/ndjfl/1040136915.pdf#page=4
[paris-kirby]: https://doi.org/10.1016/S0049-237X(08)72003-2
[wang-formalizations]: https://arxiv.org/html/2506.17943v2#S2
[wang-basics]: https://arxiv.org/html/2506.17943v2#S3
[wang-questions]: https://arxiv.org/html/2506.17943v2#S7
[tianyuan-problems]: https://arxiv.org/html/2507.03972v1#S5
