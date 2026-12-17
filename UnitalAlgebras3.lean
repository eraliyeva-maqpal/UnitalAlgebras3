import UnitalAlgebras3.Section1_1
import UnitalAlgebras3.Section1_2
import UnitalAlgebras3.Section1_3
import UnitalAlgebras3.Section1_3Phi
import UnitalAlgebras3.Section2_0
import UnitalAlgebras3.Section2_1
import UnitalAlgebras3.Section2_2
import UnitalAlgebras3.Section2_3
import UnitalAlgebras3.Section2_4
import UnitalAlgebras3.Section2_5
import UnitalAlgebras3.Section3_1
import UnitalAlgebras3.Section3_1Tables
import UnitalAlgebras3.Section3_2
import UnitalAlgebras3.Introduction
import UnitalAlgebras3.General
import UnitalAlgebras3.Lemma3
import UnitalAlgebras3.Theorem5Exist
import UnitalAlgebras3.Volkov
import UnitalAlgebras3.Remark12
import UnitalAlgebras3.Final

/-!
# Classification of 3-dimensional unital algebras

Formalization of the paper by M. Eraliyeva and I. Kaygorodov. This file imports the whole project.

| Paper | File | Main declarations |
|---|---|---|
| Abstract, Introduction | `Introduction` | `intro_A_classification`, `intro_B_*`, `intro_C_*`, `abstract_count` |
| 1.1: Def. 1, Lemmas 2, 3, Cor. 4 | `Section1_1` | `withXi`, `lemma2`, `lemma3`, `corollary4_i/_ii/_iii` |
| 1.2: canonical kernel | `Section1_2` | `tau`, `canonComp`, `phi`, `mu`, `kernelModel` |
| 1.3: Theorem 5, Lemma 6 | `Section1_3`, `Section1_3Phi` | `theorem5`, `lemma6_A` ... `lemma6_I`, `lemma6_cross` |
| 2: introduction | `Section2_0` | `section2_invariant`, `section2_invariant_star` |
| 2.1-2.4: Propositions 7-10 | `Section2_1` ... `Section2_4` | `proposition7_*` ... `proposition10_*` |
| 2.5: Theorem 11, Remarks 12, 13 | `Section2_5` | `mainTheorem`, `remark12_*`, `remark13_*` |
| 3.1: Lemma 14, Cor. 15-18 | `Section3_1` | `lemma14_*`, `corollary15` ... `corollary18_C` |
| 3.1: three tables | `Section3_1Tables` | `table1_correct`, `table2_correct`, `table3_correct` |
| 3.2: Lemma 19, Theorems 20, 21, table | `Section3_2` | `lemma19_*`, `theorem20`, `theorem21_*`, `table4_correct` |
| 3.1: [Popov], NJ ⊂ power-associative (all algebras) | `General` | `popov_general`, `IsJordan.isPowerAssociative`, `IsNoncommJordan.isPowerAssociative` |
| [EK, Lemma 3] | `Lemma3` | `lemma3_traceless`, `ekLemma3` |
| Theorem 5, existence ([EK, Theorem 11]) | `Theorem5Exist` | `theorem5Existence` |
| Footnote, Remark 13 (list of [KV]) | `Volkov` | `D4_not_in_list`, `D4_pairwise`, `lemma7_lost_case`, `E3_duplicate`, `KV_theorem3_uniqueness_fails` |
| Remark 12 | `Remark12` | `remark12_groupEquiv`, `remark12_isOpen`, `remark12_dense`, `remark12_count`, `remark12_family_injective`, `remark12_class_card` |
| Unconditional statements | `Final` | `Final.theorem5`, `Final.mainTheorem`, ... (21 statements) |

The results cited from [EK] are proved here: `theorem5Existence : Theorem5Existence`
([EK, Theorem 11], existence) and `ekLemma3 : EKLemma3` ([EK, Lemma 3]). The statements that
first took them as hypotheses are restated without hypotheses in `Final`.
-/