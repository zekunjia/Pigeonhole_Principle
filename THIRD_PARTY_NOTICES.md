# Third-party source adaptations

The project modules listed below contain code adapted from PaperLib and Foundation. The adapted portions retain their upstream Apache License, Version 2.0 license. The complete license texts are included at [vendor/PaperLib/LICENSE](vendor/PaperLib/LICENSE) and [vendor/Foundation/LICENSE](vendor/Foundation/LICENSE). Each affected module also records its source and local modifications in its header.

## PaperLib

Source: [google-deepmind/formal-papers][paperlib], revision `91adefe6461210c45db016e24d90cbff62062886`. The source files are preserved under [vendor/PaperLib](vendor/PaperLib). The table identifies the adapted declarations, including private upstream helpers.

| Project module and declarations | Upstream source and declarations | Local modifications |
| --- | --- | --- |
| [BoundedComprehension](Pigeonhole_Principle/BoundedComprehension.lean): `exists_coded_sequence_update` | [WeakArithmetic][weak-arithmetic]: private `exists_seq_update` | Renamed and exposed in the project namespace. |
| [HigherComprehension](Pigeonhole_Principle/HigherComprehension.lean): `exists_single_ex_of_sigma_succ`, `exists_bitmask_and_witnesses_of_pi`, `exists_bitmask_of_sigma_succ` | [WeakArithmetic][weak-arithmetic]: `exists_single_ex_of_isSigma1`, `exists_ex_all_of_isSigma2`, private `exists_bitmask_and_seq_of_sigma0`, `ModelsISigma.exists_bitmask_iff_of_isSigma2` | Generalized quantifier contraction, the bitmask/witness construction, and bounded comprehension to arbitrary hierarchy levels. |
| [UniformWitnessMatrix](Pigeonhole_Principle/UniformWitnessMatrix.lean): `exists_uniform_single_ex_of_sigma_succ` | [WeakArithmetic][weak-arithmetic]: `exists_single_ex_of_isSigma1`, `exists_ex_all_of_isSigma2` | Generalized quantifier contraction to arbitrary hierarchy levels, with the resulting formula uniform across models. |
| [DefinablePairColoring](Pigeonhole_Principle/DefinablePairColoring.lean): `eq_zero_or_one_of_lt_two` | [WeakArithmeticCoding][weak-arithmetic-coding]: local `h1` proof in `ExpArith.exists_two_mul_triangular` | Extracted the remainder dichotomy into a standalone lemma for any element less than two. |
| [OrdinaryRelativeSyntax](Pigeonhole_Principle/OrdinaryRelativeSyntax.lean): `ModelsOrdinaryISigma`, `ModelsOrdinaryDelta1CA` | [SecondOrderModel][second-order-model]: `ModelsInduction`, `ModelsISigma`, `ModelsDelta1CA` | Unfolded the induction scheme and restricted both schemes to formulas without exponentiation by adding `FormulaIsOrdinary` hypotheses. |
| [RecursiveComputationTraces](Pigeonhole_Principle/RecursiveComputationTraces.lean): `mem_prec_list`, `mem_prec_iff_coded_trace`, `mem_rfind_iff` | [ArithmeticalComprehension][arithmetical-comprehension]: `mem_eval_prec_iff_exists_list`, `mem_eval_prec_iff_exists_seqCode`, `mem_eval_rfind'_iff` | Replaced oracle codes with `Nat.Partrec.Code`; used `ExpArith.seqAt` for coded traces. |
| [CofinalHullArithmetic](Pigeonhole_Principle/CofinalHullArithmetic.lean): `ExpArith (CofinalHull he)`, `eval_val`, `snoc_val`, `holds_isSigma0_iff_aux` | [ElementaryCut][elementary-cut]: `ElemCut.instExpArithElemCut`, `ElemCut.eval_val`, private `ElemCut.snoc_val`, private `ElemCut.holds_isSigma0_iff_aux` | Adapted the subtype arithmetic structure and bounded-formula transfer to cofinal hulls. |
| [CountableElementaryHull](Pigeonhole_Principle/CountableElementaryHull.lean): `eval_val` | [ElementaryCut][elementary-cut]: `ElemCut.eval_val` | Generalized term-evaluation preservation to the subtype inclusion of a countable elementary hull in an arbitrary `ExpArith` model. |
| [DefinableHullArithmetic](Pigeonhole_Principle/DefinableHullArithmetic.lean): `ExpArith (DefinableHull S hI0 a)`, `eval_val` | [ElementaryCut][elementary-cut]: `ElemCut.instExpArithElemCut`, `ElemCut.eval_val` | Adapted the subtype arithmetic structure and term evaluation to definable hulls, using Skolem closure. |
| [DefinableHullLogic](Pigeonhole_Principle/DefinableHullLogic.lean): `holds_isSigma0_iff_aux` | [ElementaryCut][elementary-cut]: private `ElemCut.holds_isSigma0_iff_aux` | Replaced the downward-closure argument with Skolem witnesses in the bounded-quantifier cases. |
| [CodedUltrapowerGerms](Pigeonhole_Principle/CodedUltrapowerGerms.lean): `ExpArith (ArithGerm (M := M) U)` | [ElementaryCut][elementary-cut]: `HyperNat.instExpArithHyperNat` | Generalized from the hypernatural construction to arbitrary `ExpArith` models, index types, and ultrafilters. |

## Foundation

Source: [FormalizedFormalLogic/Foundation][foundation], revision `1a233b4f9b1ca44146563c55fa36c5567dd9fab9`.

Upstream copyright notice:

> Copyright 2026 Formalized Formal Logic

| Project module and declaration | Upstream source and declaration | Local modifications |
| --- | --- | --- |
| [OrdinaryArithmeticTranslation](Pigeonhole_Principle/OrdinaryArithmeticTranslation.lean): `reduct_modelsPeanoMinus` | [FirstOrder/Arithmetic/PeanoMinus/Basic.lean][peano-minus]: `FFL.FirstOrder.Arithmetic.PeanoMinus.models_PeanoMinus` | Generalized the proof for the natural numbers to an arbitrary `ExpArith` model. |
| [PaperLibExpansion](Pigeonhole_Principle/PaperLibExpansion.lean): `foundationPeanoMinus` | [FirstOrder/Arithmetic/PeanoMinus/Basic.lean][peano-minus]: `FFL.FirstOrder.Arithmetic.PeanoMinus.models_PeanoMinus` | Generalized the proof for the natural numbers to the ordered arithmetic structures used by the expansion bridge. |

## License terms

The adapted portions are licensed under the Apache License, Version 2.0. A copy of the license is available at <https://www.apache.org/licenses/LICENSE-2.0> and in the bundled license files linked above. Unless required by applicable law or agreed to in writing, software distributed under the license is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the license for the specific language governing permissions and limitations under the license.

The [vendor documentation](vendor/README.md) records the revisions, licenses, and configuration changes for the bundled dependencies.

[paperlib]: https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
[weak-arithmetic]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/WeakArithmetic.lean
[weak-arithmetic-coding]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/WeakArithmeticCoding.lean
[second-order-model]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/SecondOrderModel.lean
[arithmetical-comprehension]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/ArithmeticalComprehension.lean
[elementary-cut]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Logic/ReverseMathematics/ElementaryCut.lean
[foundation]: https://github.com/FormalizedFormalLogic/Foundation/tree/1a233b4f9b1ca44146563c55fa36c5567dd9fab9
[peano-minus]: https://github.com/FormalizedFormalLogic/Foundation/blob/1a233b4f9b1ca44146563c55fa36c5567dd9fab9/Foundation/FirstOrder/Arithmetic/PeanoMinus/Basic.lean
