import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
namespace RFScientificBase

theorem mod_sum (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a + b) % q = (c + d) % q := by
  rw [Int.add_emod a b q, Int.add_emod c d q, ha, hb]

theorem mod_diff (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a - b) % q = (c - d) % q := by
  rw [Int.sub_emod a b q, Int.sub_emod c d q, ha, hb]

theorem mod_prod (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a * b) % q = (c * d) % q := by
  rw [Int.mul_emod a b q, Int.mul_emod c d q, ha, hb]

end RFScientificBase

namespace RFCuts0
open RFScientificBase
theorem linear_0 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (9 : Int)) : ((-2 : Int) * v0) ≥ (-1 : Int) := by
  by_cases hg : ((-2 : Int) * v0) ≥ (-1 : Int)
  · exact hg
  · have hneg : ((2 : Int) * v0) ≥ (2 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    omega
#print axioms linear_0

end RFCuts0

namespace RFCuts1
open RFScientificBase
theorem linear_counterexample_1 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((5 : Int) * v0 + (2 : Int) * v1) ≥ (-5 : Int)) ∧ (((-5 : Int) * v0 + (5 : Int) * v1) ≥ (-10 : Int)) ∧ (¬ (((3 : Int) * v1) ≥ (-2 : Int))) := by
  exact ⟨(1 : Int), (-1 : Int), by decide⟩
#print axioms linear_counterexample_1

end RFCuts1

namespace RFCuts2
open RFScientificBase
theorem linear_counterexample_2 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v2) ≥ (-6 : Int)) ∧ (((-3 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ (-8 : Int)) ∧ (((-2 : Int) * v0 + (-1 : Int) * v1 + (1 : Int) * v2) ≥ (-8 : Int)) ∧ (¬ (((3 : Int) * v0 + (-5 : Int) * v2) ≥ (-1 : Int))) := by
  exact ⟨(1 : Int), (3 : Int), (1 : Int), by decide⟩
#print axioms linear_counterexample_2

end RFCuts2

namespace RFCuts3
open RFScientificBase
theorem linear_3 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-4 : Int) * v0) ≥ (-9 : Int)) (h3 : ((-3 : Int) * v0) ≥ (5 : Int)) (h4 : ((1 : Int) * v0) ≥ (3 : Int)) : (0 : Int) ≥ (-6 : Int) := by
  by_cases hg : (0 : Int) ≥ (-6 : Int)
  · exact hg
  · have hneg : (0 : Int) ≥ (7 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (-2 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    omega
#print axioms linear_3

end RFCuts3

namespace RFCuts4
open RFScientificBase
theorem linear_counterexample_4 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-3 : Int) * v0 + (-2 : Int) * v1) ≥ (-2 : Int)) ∧ (((1 : Int) * v0 + (3 : Int) * v1) ≥ (-7 : Int)) ∧ (¬ (((-1 : Int) * v0 + (4 : Int) * v1) ≥ (-9 : Int))) := by
  exact ⟨(2 : Int), (-3 : Int), by decide⟩
#print axioms linear_counterexample_4

end RFCuts4

namespace RFCuts5
open RFScientificBase
theorem linear_5 (v0 v1 v2 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v2) ≥ (-3 : Int)) (h5 : ((-1 : Int) * v2) ≥ (-3 : Int)) (h6 : ((-3 : Int) * v0 + (-4 : Int) * v1 + (2 : Int) * v2) ≥ (10 : Int)) (h7 : ((1 : Int) * v0 + (-2 : Int) * v1 + (-5 : Int) * v2) ≥ (-10 : Int)) (h8 : ((5 : Int) * v0 + (5 : Int) * v1 + (-2 : Int) * v2) ≥ (-1 : Int)) (h9 : ((-4 : Int) * v1 + (-3 : Int) * v2) ≥ (5 : Int)) : ((-1 : Int) * v2) ≥ (7 : Int) := by
  by_cases hg : ((-1 : Int) * v2) ≥ (7 : Int)
  · exact hg
  · have hneg : ((1 : Int) * v2) ≥ (-6 : Int) := by omega
    exfalso
    have hcut1 : (0 : Int) ≥ (127 : Int) := by omega
    omega
#print axioms linear_5

end RFCuts5

namespace RFCuts6
open RFScientificBase
theorem linear_counterexample_6 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-5 : Int) * v0) ≥ (-4 : Int)) ∧ (((-3 : Int) * v0) ≥ (-5 : Int)) ∧ (¬ ((0 : Int) ≥ (10 : Int))) := by
  exact ⟨(0 : Int), by decide⟩
#print axioms linear_counterexample_6

end RFCuts6

namespace RFCuts7
open RFScientificBase
theorem linear_7 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-5 : Int) * v0) ≥ (-4 : Int)) (h3 : ((3 : Int) * v0) ≥ (7 : Int)) (h4 : ((-2 : Int) * v0) ≥ (-9 : Int)) (h5 : ((2 : Int) * v0) ≥ (4 : Int)) (h6 : ((-3 : Int) * v0) ≥ (2 : Int)) : ((4 : Int) * v0) ≥ (-8 : Int) := by
  by_cases hg : ((4 : Int) * v0) ≥ (-8 : Int)
  · exact hg
  · have hneg : ((-4 : Int) * v0) ≥ (9 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (3 : Int) := by omega
    have hcut3 : ((-1 : Int) * v0) ≥ (-4 : Int) := by omega
    have hcut4 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut5 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut6 : ((-1 : Int) * v0) ≥ (3 : Int) := by omega
    have hcut7 : (0 : Int) ≥ (89 : Int) := by omega
    omega
#print axioms linear_7

end RFCuts7

namespace RFCuts8
open RFScientificBase
theorem linear_8 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((2 : Int) * v0) ≥ (2 : Int)) : ((2 : Int) * v0) ≥ (-6 : Int) := by
  by_cases hg : ((2 : Int) * v0) ≥ (-6 : Int)
  · exact hg
  · have hneg : ((-2 : Int) * v0) ≥ (7 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (4 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (14 : Int) := by omega
    omega
#print axioms linear_8

end RFCuts8

namespace RFCuts9
open RFScientificBase
theorem linear_counterexample_9 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((5 : Int) * v0) ≥ (-2 : Int)) ∧ (¬ (((-5 : Int) * v0) ≥ (-4 : Int))) := by
  exact ⟨(1 : Int), by decide⟩
#print axioms linear_counterexample_9

end RFCuts9

namespace RFCuts10
open RFScientificBase
theorem linear_counterexample_10 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((4 : Int) * v0 + (4 : Int) * v2) ≥ (-6 : Int)) ∧ (¬ (((-3 : Int) * v0 + (5 : Int) * v1 + (-5 : Int) * v2) ≥ (-10 : Int))) := by
  exact ⟨(-3 : Int), (-2 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_10

end RFCuts10

namespace RFCuts11
open RFScientificBase
theorem linear_11 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (7 : Int)) (h3 : ((1 : Int) * v0) ≥ (-5 : Int)) (h4 : ((5 : Int) * v0) ≥ (9 : Int)) (h5 : ((4 : Int) * v0) ≥ (9 : Int)) : ((-5 : Int) * v0) ≥ (-8 : Int) := by
  by_cases hg : ((-5 : Int) * v0) ≥ (-8 : Int)
  · exact hg
  · have hneg : ((5 : Int) * v0) ≥ (9 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (3 : Int) := by omega
    omega
#print axioms linear_11

end RFCuts11

namespace RFCuts12
open RFScientificBase
theorem linear_counterexample_12 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (¬ (((-2 : Int) * v0) ≥ (10 : Int))) := by
  exact ⟨(-3 : Int), by decide⟩
#print axioms linear_counterexample_12

end RFCuts12

namespace RFCuts13
open RFScientificBase
theorem linear_13 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((-2 : Int) * v0 + (-4 : Int) * v1) ≥ (1 : Int)) : ((-1 : Int) * v0 + (-3 : Int) * v1) ≥ (-1 : Int) := by
  by_cases hg : ((-1 : Int) * v0 + (-3 : Int) * v1) ≥ (-1 : Int)
  · exact hg
  · have hneg : ((1 : Int) * v0 + (3 : Int) * v1) ≥ (2 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0 + (-2 : Int) * v1) ≥ (1 : Int) := by omega
    have hcut2 : (0 : Int) ≥ (7 : Int) := by omega
    omega
#print axioms linear_13

end RFCuts13

namespace RFCuts14
open RFScientificBase
theorem linear_14 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-4 : Int) * v0) ≥ (-6 : Int)) (h3 : ((-5 : Int) * v0) ≥ (-2 : Int)) (h4 : ((4 : Int) * v0) ≥ (3 : Int)) (h5 : ((-2 : Int) * v0) ≥ (-3 : Int)) (h6 : ((4 : Int) * v0) ≥ (7 : Int)) : ((5 : Int) * v0) ≥ (-3 : Int) := by
  by_cases hg : ((5 : Int) * v0) ≥ (-3 : Int)
  · exact hg
  · have hneg : ((-5 : Int) * v0) ≥ (4 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (-1 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut3 : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut4 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut5 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut6 : (0 : Int) ≥ (84 : Int) := by omega
    omega
#print axioms linear_14

end RFCuts14

namespace RFCuts15
open RFScientificBase
theorem linear_15 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v0 + (4 : Int) * v1) ≥ (7 : Int)) (h5 : ((-2 : Int) * v0 + (5 : Int) * v1) ≥ (7 : Int)) (h6 : ((-3 : Int) * v0 + (-3 : Int) * v1) ≥ (1 : Int)) : ((2 : Int) * v0 + (4 : Int) * v1) ≥ (0 : Int) := by
  by_cases hg : ((2 : Int) * v0 + (4 : Int) * v1) ≥ (0 : Int)
  · exact hg
  · have hneg : ((-2 : Int) * v0 + (-4 : Int) * v1) ≥ (1 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0 + (-1 : Int) * v1) ≥ (1 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0 + (-2 : Int) * v1) ≥ (1 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (11 : Int) := by omega
    omega
#print axioms linear_15

end RFCuts15

namespace RFCuts16
open RFScientificBase
theorem linear_16 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (-1 : Int)) (h3 : ((-1 : Int) * v0) ≥ (-2 : Int)) (h4 : (0 : Int) ≥ (2 : Int)) (h5 : ((3 : Int) * v0) ≥ (0 : Int)) (h6 : ((-5 : Int) * v0) ≥ (0 : Int)) : ((4 : Int) * v0) ≥ (-6 : Int) := by
  by_cases hg : ((4 : Int) * v0) ≥ (-6 : Int)
  · exact hg
  · have hneg : ((-4 : Int) * v0) ≥ (7 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut3 : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    omega
#print axioms linear_16

end RFCuts16

namespace RFCuts17
open RFScientificBase
theorem linear_counterexample_17 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (-4 : Int) * v2) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (-4 : Int) * v1 + (1 : Int) * v2) ≥ (3 : Int)) ∧ (((-4 : Int) * v0 + (-2 : Int) * v1 + (-3 : Int) * v2) ≥ (6 : Int)) ∧ (((-5 : Int) * v0 + (-1 : Int) * v1 + (-3 : Int) * v2) ≥ (9 : Int)) ∧ (¬ (((1 : Int) * v0 + (1 : Int) * v2) ≥ (4 : Int))) := by
  exact ⟨(-3 : Int), (-3 : Int), (3 : Int), by decide⟩
#print axioms linear_counterexample_17

end RFCuts17

namespace RFCuts18
open RFScientificBase
theorem linear_counterexample_18 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * v2) ≥ (-7 : Int)) ∧ (((2 : Int) * v0 + (-2 : Int) * v1 + (1 : Int) * v2) ≥ (-4 : Int)) ∧ (((2 : Int) * v1 + (-1 : Int) * v2) ≥ (1 : Int)) ∧ (¬ (((-2 : Int) * v0 + (-3 : Int) * v1 + (1 : Int) * v2) ≥ (0 : Int))) := by
  exact ⟨(-1 : Int), (2 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_18

end RFCuts18

namespace RFCuts19
open RFScientificBase
theorem linear_counterexample_19 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (-3 : Int) * v1) ≥ (-5 : Int)) ∧ (((4 : Int) * v0 + (-3 : Int) * v1) ≥ (7 : Int)) ∧ (((2 : Int) * v0) ≥ (-8 : Int)) ∧ (((5 : Int) * v0 + (-4 : Int) * v1) ≥ (-7 : Int)) ∧ (¬ (((5 : Int) * v0 + (5 : Int) * v1) ≥ (9 : Int))) := by
  exact ⟨(1 : Int), (-1 : Int), by decide⟩
#print axioms linear_counterexample_19

end RFCuts19

namespace RFCuts20
open RFScientificBase
theorem linear_counterexample_20 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((5 : Int) * v0 + (-4 : Int) * v1 + (2 : Int) * v2) ≥ (8 : Int)) ∧ (((4 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2) ≥ (7 : Int)) ∧ (((5 : Int) * v0 + (2 : Int) * v1 + (2 : Int) * v2) ≥ (-7 : Int)) ∧ (((3 : Int) * v0 + (4 : Int) * v1 + (-2 : Int) * v2) ≥ (0 : Int)) ∧ (((2 : Int) * v0 + (-3 : Int) * v1 + (1 : Int) * v2) ≥ (-9 : Int)) ∧ (¬ (((-2 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ (8 : Int))) := by
  exact ⟨(3 : Int), (0 : Int), (-2 : Int), by decide⟩
#print axioms linear_counterexample_20

end RFCuts20

namespace RFCuts21
open RFScientificBase
theorem linear_21 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((5 : Int) * v0 + (-5 : Int) * v1) ≥ (-7 : Int)) (h5 : ((1 : Int) * v0 + (-5 : Int) * v1) ≥ (-6 : Int)) (h6 : ((3 : Int) * v0 + (3 : Int) * v1) ≥ (3 : Int)) (h7 : ((-4 : Int) * v0 + (5 : Int) * v1) ≥ (0 : Int)) : ((5 : Int) * v0 + (-2 : Int) * v1) ≥ (-5 : Int) := by
  by_cases hg : ((5 : Int) * v0 + (-2 : Int) * v1) ≥ (-5 : Int)
  · exact hg
  · have hneg : ((-5 : Int) * v0 + (2 : Int) * v1) ≥ (6 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0 + (-1 : Int) * v1) ≥ (-1 : Int) := by omega
    have hcut2 : ((1 : Int) * v0 + (1 : Int) * v1) ≥ (1 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (24 : Int) := by omega
    omega
#print axioms linear_21

end RFCuts21

namespace RFCuts22
open RFScientificBase
theorem linear_counterexample_22 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-3 : Int) * v0 + (4 : Int) * v1 + (-2 : Int) * v2) ≥ (6 : Int)) ∧ (((4 : Int) * v0 + (-4 : Int) * v1 + (-4 : Int) * v2) ≥ (-9 : Int)) ∧ (((5 : Int) * v0 + (5 : Int) * v1 + (5 : Int) * v2) ≥ (-7 : Int)) ∧ (¬ (((-5 : Int) * v0 + (1 : Int) * v2) ≥ (-10 : Int))) := by
  exact ⟨(2 : Int), (2 : Int), (-3 : Int), by decide⟩
#print axioms linear_counterexample_22

end RFCuts22

namespace RFCuts23
open RFScientificBase
theorem linear_23 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v0) ≥ (-6 : Int)) (h5 : ((-3 : Int) * v0 + (-1 : Int) * v1) ≥ (-2 : Int)) (h6 : ((4 : Int) * v0 + (4 : Int) * v1) ≥ (2 : Int)) (h7 : ((-1 : Int) * v0 + (-5 : Int) * v1) ≥ (2 : Int)) : ((4 : Int) * v0 + (-3 : Int) * v1) ≥ (4 : Int) := by
  by_cases hg : ((4 : Int) * v0 + (-3 : Int) * v1) ≥ (4 : Int)
  · exact hg
  · have hneg : ((-4 : Int) * v0 + (3 : Int) * v1) ≥ (-3 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0 + (1 : Int) * v1) ≥ (1 : Int) := by omega
    have hcut2 : (0 : Int) ≥ (17 : Int) := by omega
    omega
#print axioms linear_23

end RFCuts23

namespace RFCuts24
open RFScientificBase
theorem linear_counterexample_24 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (3 : Int) * v1) ≥ (-8 : Int)) ∧ (¬ (((4 : Int) * v0 + (-5 : Int) * v1) ≥ (8 : Int))) := by
  exact ⟨(2 : Int), (1 : Int), by decide⟩
#print axioms linear_counterexample_24

end RFCuts24

namespace RFCuts25
open RFScientificBase
theorem linear_counterexample_25 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-2 : Int) * v0 + (-5 : Int) * v1) ≥ (4 : Int)) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) ≥ (2 : Int)) ∧ (¬ (((2 : Int) * v0 + (5 : Int) * v1) ≥ (7 : Int))) := by
  exact ⟨(0 : Int), (-1 : Int), by decide⟩
#print axioms linear_counterexample_25

end RFCuts25

namespace RFCuts26
open RFScientificBase
theorem linear_counterexample_26 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) ≥ (-5 : Int)) ∧ (¬ (((5 : Int) * v0 + (-1 : Int) * v1) ≥ (4 : Int))) := by
  exact ⟨(1 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_26

end RFCuts26

namespace RFCuts27
open RFScientificBase
theorem linear_counterexample_27 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (-4 : Int) * v1 + (-3 : Int) * v2) ≥ (3 : Int)) ∧ (((4 : Int) * v0 + (-2 : Int) * v1 + (4 : Int) * v2) ≥ (8 : Int)) ∧ (((-2 : Int) * v0 + (-2 : Int) * v1) ≥ (-1 : Int)) ∧ (((2 : Int) * v0 + (-3 : Int) * v1) ≥ (7 : Int)) ∧ (¬ (((-1 : Int) * v0 + (5 : Int) * v1) ≥ (6 : Int))) := by
  exact ⟨(1 : Int), (-2 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_27

end RFCuts27

namespace RFCuts28
open RFScientificBase
theorem linear_counterexample_28 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-3 : Int) * v0 + (-1 : Int) * v1 + (3 : Int) * v2) ≥ (0 : Int)) ∧ (¬ (((-2 : Int) * v0 + (-2 : Int) * v1 + (1 : Int) * v2) ≥ (-4 : Int))) := by
  exact ⟨(2 : Int), (2 : Int), (3 : Int), by decide⟩
#print axioms linear_counterexample_28

end RFCuts28

namespace RFCuts29
open RFScientificBase
theorem linear_counterexample_29 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (1 : Int) * v1) ≥ (-4 : Int)) ∧ (¬ (((1 : Int) * v0 + (-4 : Int) * v1 + (2 : Int) * v2) ≥ (-1 : Int))) := by
  exact ⟨(1 : Int), (3 : Int), (3 : Int), by decide⟩
#print axioms linear_counterexample_29

end RFCuts29

namespace RFCuts30
open RFScientificBase
theorem linear_counterexample_30 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((4 : Int) * v0 + (-5 : Int) * v1 + (-5 : Int) * v2) ≥ (9 : Int)) ∧ (((3 : Int) * v0 + (-3 : Int) * v1 + (5 : Int) * v2) ≥ (5 : Int)) ∧ (((-5 : Int) * v0 + (-4 : Int) * v1 + (3 : Int) * v2) ≥ (8 : Int)) ∧ (((-2 : Int) * v0 + (4 : Int) * v1 + (1 : Int) * v2) ≥ (-8 : Int)) ∧ (((3 : Int) * v0 + (-3 : Int) * v1 + (2 : Int) * v2) ≥ (0 : Int)) ∧ (¬ (((-1 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2) ≥ (-3 : Int))) := by
  exact ⟨(0 : Int), (-2 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_30

end RFCuts30

namespace RFCuts31
open RFScientificBase
theorem linear_31 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((-1 : Int) * v1) ≥ (-7 : Int)) (h5 : ((-5 : Int) * v0 + (-4 : Int) * v1) ≥ (8 : Int)) (h6 : ((-2 : Int) * v0 + (3 : Int) * v1) ≥ (-6 : Int)) (h7 : ((4 : Int) * v0 + (-4 : Int) * v1) ≥ (10 : Int)) (h8 : ((5 : Int) * v0 + (-1 : Int) * v1) ≥ (2 : Int)) : ((-2 : Int) * v0 + (-3 : Int) * v1) ≥ (-7 : Int) := by
  by_cases hg : ((-2 : Int) * v0 + (-3 : Int) * v1) ≥ (-7 : Int)
  · exact hg
  · have hneg : ((2 : Int) * v0 + (3 : Int) * v1) ≥ (8 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0 + (-1 : Int) * v1) ≥ (3 : Int) := by omega
    have hcut2 : (0 : Int) ≥ (391 : Int) := by omega
    omega
#print axioms linear_31

end RFCuts31

namespace RFCuts32
open RFScientificBase
theorem linear_32 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((4 : Int) * v0 + (-5 : Int) * v1) ≥ (3 : Int)) (h5 : ((-3 : Int) * v0) ≥ (-2 : Int)) (h6 : ((-4 : Int) * v0 + (4 : Int) * v1) ≥ (9 : Int)) : ((-2 : Int) * v0 + (-2 : Int) * v1) ≥ (10 : Int) := by
  by_cases hg : ((-2 : Int) * v0 + (-2 : Int) * v1) ≥ (10 : Int)
  · exact hg
  · have hneg : ((2 : Int) * v0 + (2 : Int) * v1) ≥ (-9 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0 + (1 : Int) * v1) ≥ (3 : Int) := by omega
    have hcut3 : ((1 : Int) * v0 + (1 : Int) * v1) ≥ (-4 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (12 : Int) := by omega
    omega
#print axioms linear_32

end RFCuts32

namespace RFCuts33
open RFScientificBase
theorem linear_33 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-5 : Int) * v0) ≥ (6 : Int)) (h3 : ((2 : Int) * v0) ≥ (10 : Int)) (h4 : ((-1 : Int) * v0) ≥ (-9 : Int)) (h5 : ((5 : Int) * v0) ≥ (8 : Int)) : ((-3 : Int) * v0) ≥ (-8 : Int) := by
  by_cases hg : ((-3 : Int) * v0) ≥ (-8 : Int)
  · exact hg
  · have hneg : ((3 : Int) * v0) ≥ (9 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (5 : Int) := by omega
    have hcut3 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut4 : ((1 : Int) * v0) ≥ (3 : Int) := by omega
    have hcut5 : (0 : Int) ≥ (32 : Int) := by omega
    omega
#print axioms linear_33

end RFCuts33

namespace RFCuts34
open RFScientificBase
theorem linear_34 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (-8 : Int)) (h3 : ((-1 : Int) * v0) ≥ (9 : Int)) (h4 : ((-2 : Int) * v0) ≥ (7 : Int)) (h5 : (0 : Int) ≥ (7 : Int)) : (0 : Int) ≥ (-9 : Int) := by
  by_cases hg : (0 : Int) ≥ (-9 : Int)
  · exact hg
  · have hneg : (0 : Int) ≥ (10 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (4 : Int) := by omega
    omega
#print axioms linear_34

end RFCuts34

namespace RFCuts35
open RFScientificBase
theorem linear_35 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-5 : Int) * v0) ≥ (-2 : Int)) (h3 : ((1 : Int) * v0) ≥ (10 : Int)) (h4 : ((-3 : Int) * v0) ≥ (-9 : Int)) (h5 : ((-4 : Int) * v0) ≥ (1 : Int)) : ((-1 : Int) * v0) ≥ (0 : Int) := by
  by_cases hg : ((-1 : Int) * v0) ≥ (0 : Int)
  · exact hg
  · have hneg : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (49 : Int) := by omega
    omega
#print axioms linear_35

end RFCuts35

namespace RFCuts36
open RFScientificBase
theorem linear_36 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (-7 : Int)) (h3 : (0 : Int) ≥ (3 : Int)) (h4 : ((-3 : Int) * v0) ≥ (-8 : Int)) : ((-5 : Int) * v0) ≥ (-4 : Int) := by
  by_cases hg : ((-5 : Int) * v0) ≥ (-4 : Int)
  · exact hg
  · have hneg : ((5 : Int) * v0) ≥ (5 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (-2 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    omega
#print axioms linear_36

end RFCuts36

namespace RFCuts37
open RFScientificBase
theorem linear_counterexample_37 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (4 : Int) * v2) ≥ (5 : Int)) ∧ (((-2 : Int) * v0 + (-4 : Int) * v1) ≥ (4 : Int)) ∧ (((-1 : Int) * v0 + (-3 : Int) * v1 + (2 : Int) * v2) ≥ (-4 : Int)) ∧ (((-3 : Int) * v0 + (-5 : Int) * v1 + (2 : Int) * v2) ≥ (-5 : Int)) ∧ (¬ (((2 : Int) * v0 + (5 : Int) * v1) ≥ (-9 : Int))) := by
  exact ⟨(2 : Int), (-3 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_37

end RFCuts37

namespace RFCuts38
open RFScientificBase
theorem linear_counterexample_38 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0) ≥ (-10 : Int)) ∧ (¬ (((-1 : Int) * v0) ≥ (0 : Int))) := by
  exact ⟨(2 : Int), by decide⟩
#print axioms linear_counterexample_38

end RFCuts38

namespace RFCuts39
open RFScientificBase
theorem linear_counterexample_39 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (-3 : Int) * v1 + (4 : Int) * v2) ≥ (0 : Int)) ∧ (¬ (((1 : Int) * v0 + (-1 : Int) * v1 + (-2 : Int) * v2) ≥ (3 : Int))) := by
  exact ⟨(3 : Int), (-2 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_39

end RFCuts39

namespace RFCuts40
open RFScientificBase
theorem linear_40 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((4 : Int) * v0 + (-5 : Int) * v1) ≥ (-10 : Int)) (h5 : ((-5 : Int) * v0 + (4 : Int) * v1) ≥ (7 : Int)) (h6 : ((-2 : Int) * v0 + (-2 : Int) * v1) ≥ (-6 : Int)) (h7 : ((3 : Int) * v0) ≥ (3 : Int)) : ((-5 : Int) * v0 + (-2 : Int) * v1) ≥ (-2 : Int) := by
  by_cases hg : ((-5 : Int) * v0 + (-2 : Int) * v1) ≥ (-2 : Int)
  · exact hg
  · have hneg : ((5 : Int) * v0 + (2 : Int) * v1) ≥ (3 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0 + (-1 : Int) * v1) ≥ (-3 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (32 : Int) := by omega
    omega
#print axioms linear_40

end RFCuts40

namespace RFCuts41
open RFScientificBase
theorem linear_counterexample_41 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-3 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * v2) ≥ (8 : Int)) ∧ (¬ (((5 : Int) * v0 + (-2 : Int) * v1 + (-1 : Int) * v2) ≥ (9 : Int))) := by
  exact ⟨(-2 : Int), (-3 : Int), (-3 : Int), by decide⟩
#print axioms linear_counterexample_41

end RFCuts41

namespace RFCuts42
open RFScientificBase
theorem linear_42 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((2 : Int) * v0) ≥ (3 : Int)) (h3 : ((-2 : Int) * v0) ≥ (0 : Int)) (h4 : ((1 : Int) * v0) ≥ (-1 : Int)) (h5 : ((5 : Int) * v0) ≥ (5 : Int)) (h6 : ((5 : Int) * v0) ≥ (6 : Int)) : ((-5 : Int) * v0) ≥ (-3 : Int) := by
  by_cases hg : ((-5 : Int) * v0) ≥ (-3 : Int)
  · exact hg
  · have hneg : ((5 : Int) * v0) ≥ (4 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut3 : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (5 : Int) := by omega
    omega
#print axioms linear_42

end RFCuts42

namespace RFCuts43
open RFScientificBase
theorem linear_43 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((5 : Int) * v0) ≥ (7 : Int)) (h3 : ((-5 : Int) * v0) ≥ (-8 : Int)) : ((2 : Int) * v0) ≥ (-10 : Int) := by
  by_cases hg : ((2 : Int) * v0) ≥ (-10 : Int)
  · exact hg
  · have hneg : ((-2 : Int) * v0) ≥ (11 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (-1 : Int) := by omega
    have hcut3 : ((-1 : Int) * v0) ≥ (6 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (23 : Int) := by omega
    omega
#print axioms linear_43

end RFCuts43

namespace RFCuts44
open RFScientificBase
theorem linear_44 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (-2 : Int)) (h3 : ((-4 : Int) * v0) ≥ (3 : Int)) : ((-4 : Int) * v0) ≥ (-4 : Int) := by
  by_cases hg : ((-4 : Int) * v0) ≥ (-4 : Int)
  · exact hg
  · have hneg : ((4 : Int) * v0) ≥ (5 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (11 : Int) := by omega
    omega
#print axioms linear_44

end RFCuts44

namespace RFCuts45
open RFScientificBase
theorem linear_45 (v0 v1 v2 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v2) ≥ (-3 : Int)) (h5 : ((-1 : Int) * v2) ≥ (-3 : Int)) (h6 : ((-5 : Int) * v0 + (-1 : Int) * v2) ≥ (10 : Int)) : ((-5 : Int) * v0 + (-2 : Int) * v1 + (-3 : Int) * v2) ≥ (-2 : Int) := by
  by_cases hg : ((-5 : Int) * v0 + (-2 : Int) * v1 + (-3 : Int) * v2) ≥ (-2 : Int)
  · exact hg
  · have hneg : ((5 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2) ≥ (3 : Int) := by omega
    exfalso
    have hcut1 : (0 : Int) ≥ (1 : Int) := by omega
    omega
#print axioms linear_45

end RFCuts45

namespace RFCuts46
open RFScientificBase
theorem linear_46 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (-8 : Int)) (h3 : ((2 : Int) * v0) ≥ (9 : Int)) : ((1 : Int) * v0) ≥ (-1 : Int) := by
  by_cases hg : ((1 : Int) * v0) ≥ (-1 : Int)
  · exact hg
  · have hneg : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (5 : Int) := by omega
    have hcut2 : (0 : Int) ≥ (10 : Int) := by omega
    omega
#print axioms linear_46

end RFCuts46

namespace RFCuts47
open RFScientificBase
theorem linear_47 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-5 : Int) * v0) ≥ (5 : Int)) (h3 : ((-2 : Int) * v0) ≥ (-4 : Int)) (h4 : ((-2 : Int) * v0) ≥ (-10 : Int)) (h5 : ((-2 : Int) * v0) ≥ (2 : Int)) : ((-4 : Int) * v0) ≥ (3 : Int) := by
  by_cases hg : ((-4 : Int) * v0) ≥ (3 : Int)
  · exact hg
  · have hneg : ((4 : Int) * v0) ≥ (-2 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (-2 : Int) := by omega
    have hcut3 : ((-1 : Int) * v0) ≥ (-5 : Int) := by omega
    have hcut4 : ((1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut5 : (0 : Int) ≥ (18 : Int) := by omega
    omega
#print axioms linear_47

end RFCuts47

namespace RFCuts48
open RFScientificBase
theorem linear_counterexample_48 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (3 : Int) * v2) ≥ (8 : Int)) ∧ (¬ (((3 : Int) * v0 + (-4 : Int) * v1 + (3 : Int) * v2) ≥ (0 : Int))) := by
  exact ⟨(0 : Int), (3 : Int), (3 : Int), by decide⟩
#print axioms linear_counterexample_48

end RFCuts48

namespace RFCuts49
open RFScientificBase
theorem linear_counterexample_49 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (-3 : Int) * v1) ≥ (-2 : Int)) ∧ (¬ (((-2 : Int) * v1) ≥ (-2 : Int))) := by
  exact ⟨(2 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_49

end RFCuts49

namespace RFCuts50
open RFScientificBase
theorem linear_50 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : (0 : Int) ≥ (-3 : Int)) (h3 : ((4 : Int) * v0) ≥ (8 : Int)) (h4 : ((-2 : Int) * v0) ≥ (-1 : Int)) (h5 : (0 : Int) ≥ (-3 : Int)) : ((-3 : Int) * v0) ≥ (9 : Int) := by
  by_cases hg : ((-3 : Int) * v0) ≥ (9 : Int)
  · exact hg
  · have hneg : ((3 : Int) * v0) ≥ (-8 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut3 : ((1 : Int) * v0) ≥ (-2 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (8 : Int) := by omega
    omega
#print axioms linear_50

end RFCuts50

namespace RFCuts51
open RFScientificBase
theorem linear_51 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-1 : Int) * v0) ≥ (5 : Int)) (h3 : ((4 : Int) * v0) ≥ (-8 : Int)) (h4 : ((-4 : Int) * v0) ≥ (1 : Int)) (h5 : ((4 : Int) * v0) ≥ (-7 : Int)) : ((1 : Int) * v0) ≥ (-3 : Int) := by
  by_cases hg : ((1 : Int) * v0) ≥ (-3 : Int)
  · exact hg
  · have hneg : ((-1 : Int) * v0) ≥ (4 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (-2 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut3 : ((1 : Int) * v0) ≥ (-1 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (7 : Int) := by omega
    omega
#print axioms linear_51

end RFCuts51

namespace RFCuts52
open RFScientificBase
theorem linear_counterexample_52 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((5 : Int) * v0 + (4 : Int) * v1 + (5 : Int) * v2) ≥ (1 : Int)) ∧ (¬ (((4 : Int) * v0 + (1 : Int) * v1) ≥ (9 : Int))) := by
  exact ⟨(2 : Int), (0 : Int), (-1 : Int), by decide⟩
#print axioms linear_counterexample_52

end RFCuts52

namespace RFCuts53
open RFScientificBase
theorem linear_53 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-3 : Int) * v0) ≥ (-4 : Int)) : (0 : Int) ≥ (-5 : Int) := by
  by_cases hg : (0 : Int) ≥ (-5 : Int)
  · exact hg
  · have hneg : (0 : Int) ≥ (6 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (-1 : Int) := by omega
    omega
#print axioms linear_53

end RFCuts53

namespace RFCuts54
open RFScientificBase
theorem linear_54 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((4 : Int) * v0 + (-1 : Int) * v1) ≥ (-8 : Int)) (h5 : ((3 : Int) * v1) ≥ (-10 : Int)) (h6 : ((2 : Int) * v1) ≥ (8 : Int)) (h7 : ((3 : Int) * v0 + (-5 : Int) * v1) ≥ (-9 : Int)) (h8 : (0 : Int) ≥ (-5 : Int)) : ((-4 : Int) * v0 + (2 : Int) * v1) ≥ (-10 : Int) := by
  by_cases hg : ((-4 : Int) * v0 + (2 : Int) * v1) ≥ (-10 : Int)
  · exact hg
  · have hneg : ((4 : Int) * v0 + (-2 : Int) * v1) ≥ (11 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v1) ≥ (4 : Int) := by omega
    have hcut2 : ((2 : Int) * v0 + (-1 : Int) * v1) ≥ (6 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (11 : Int) := by omega
    omega
#print axioms linear_54

end RFCuts54

namespace RFCuts55
open RFScientificBase
theorem linear_counterexample_55 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((4 : Int) * v0 + (-3 : Int) * v1) ≥ (8 : Int)) ∧ (¬ (((-5 : Int) * v0 + (4 : Int) * v1) ≥ (-5 : Int))) := by
  exact ⟨(3 : Int), (1 : Int), by decide⟩
#print axioms linear_counterexample_55

end RFCuts55

namespace RFCuts56
open RFScientificBase
theorem linear_counterexample_56 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0 + (3 : Int) * v1 + (-5 : Int) * v2) ≥ (9 : Int)) ∧ (((-3 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v2) ≥ (-1 : Int)) ∧ (((3 : Int) * v0 + (-3 : Int) * v1 + (-4 : Int) * v2) ≥ (-5 : Int)) ∧ (((1 : Int) * v0 + (5 : Int) * v1 + (-2 : Int) * v2) ≥ (0 : Int)) ∧ (¬ (((3 : Int) * v0 + (-5 : Int) * v1 + (3 : Int) * v2) ≥ (7 : Int))) := by
  exact ⟨(0 : Int), (-1 : Int), (-3 : Int), by decide⟩
#print axioms linear_counterexample_56

end RFCuts56

namespace RFCuts57
open RFScientificBase
theorem linear_57 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((-2 : Int) * v0 + (-1 : Int) * v1) ≥ (-10 : Int)) (h5 : ((2 : Int) * v0 + (2 : Int) * v1) ≥ (7 : Int)) : ((3 : Int) * v0) ≥ (-10 : Int) := by
  by_cases hg : ((3 : Int) * v0) ≥ (-10 : Int)
  · exact hg
  · have hneg : ((-3 : Int) * v0) ≥ (11 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0 + (1 : Int) * v1) ≥ (4 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (4 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (14 : Int) := by omega
    omega
#print axioms linear_57

end RFCuts57

namespace RFCuts58
open RFScientificBase
theorem linear_counterexample_58 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-5 : Int) * v0) ≥ (8 : Int)) ∧ (((-5 : Int) * v0) ≥ (9 : Int)) ∧ (¬ (((3 : Int) * v0) ≥ (5 : Int))) := by
  exact ⟨(-2 : Int), by decide⟩
#print axioms linear_counterexample_58

end RFCuts58

namespace RFCuts59
open RFScientificBase
theorem linear_counterexample_59 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((5 : Int) * v0) ≥ (-6 : Int)) ∧ (((2 : Int) * v0) ≥ (-7 : Int)) ∧ (¬ (((-3 : Int) * v0) ≥ (4 : Int))) := by
  exact ⟨(-1 : Int), by decide⟩
#print axioms linear_counterexample_59

end RFCuts59

namespace RFCuts60
open RFScientificBase
theorem linear_60 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((3 : Int) * v0) ≥ (0 : Int)) (h3 : ((-5 : Int) * v0) ≥ (5 : Int)) (h4 : ((1 : Int) * v0) ≥ (3 : Int)) (h5 : ((5 : Int) * v0) ≥ (-1 : Int)) : ((1 : Int) * v0) ≥ (6 : Int) := by
  by_cases hg : ((1 : Int) * v0) ≥ (6 : Int)
  · exact hg
  · have hneg : ((-1 : Int) * v0) ≥ (-5 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (44 : Int) := by omega
    omega
#print axioms linear_60

end RFCuts60

namespace RFCuts61
open RFScientificBase
theorem linear_61 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((2 : Int) * v1) ≥ (7 : Int)) (h5 : ((-1 : Int) * v0 + (-5 : Int) * v1) ≥ (5 : Int)) (h6 : ((5 : Int) * v0 + (2 : Int) * v1) ≥ (-1 : Int)) : ((-2 : Int) * v0 + (3 : Int) * v1) ≥ (10 : Int) := by
  by_cases hg : ((-2 : Int) * v0 + (3 : Int) * v1) ≥ (10 : Int)
  · exact hg
  · have hneg : ((2 : Int) * v0 + (-3 : Int) * v1) ≥ (-9 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v1) ≥ (4 : Int) := by omega
    have hcut2 : (0 : Int) ≥ (325 : Int) := by omega
    omega
#print axioms linear_61

end RFCuts61

namespace RFCuts62
open RFScientificBase
theorem linear_62 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((4 : Int) * v0) ≥ (7 : Int)) (h3 : ((-5 : Int) * v0) ≥ (-5 : Int)) (h4 : ((5 : Int) * v0) ≥ (-9 : Int)) (h5 : ((-5 : Int) * v0) ≥ (-3 : Int)) : ((-5 : Int) * v0) ≥ (-10 : Int) := by
  by_cases hg : ((-5 : Int) * v0) ≥ (-10 : Int)
  · exact hg
  · have hneg : ((5 : Int) * v0) ≥ (11 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (-1 : Int) := by omega
    have hcut3 : ((1 : Int) * v0) ≥ (-1 : Int) := by omega
    have hcut4 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut5 : ((1 : Int) * v0) ≥ (3 : Int) := by omega
    have hcut6 : (0 : Int) ≥ (17 : Int) := by omega
    omega
#print axioms linear_62

end RFCuts62

namespace RFCuts63
open RFScientificBase
theorem linear_63 (v0 v1 v2 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v2) ≥ (-3 : Int)) (h5 : ((-1 : Int) * v2) ≥ (-3 : Int)) (h6 : ((-1 : Int) * v0 + (-3 : Int) * v1 + (3 : Int) * v2) ≥ (0 : Int)) (h7 : ((-3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * v2) ≥ (-2 : Int)) (h8 : ((-3 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ (-6 : Int)) (h9 : ((1 : Int) * v0 + (-3 : Int) * v1 + (4 : Int) * v2) ≥ (8 : Int)) (h10 : ((1 : Int) * v0 + (3 : Int) * v1 + (-3 : Int) * v2) ≥ (-2 : Int)) : ((-1 : Int) * v0 + (-2 : Int) * v1 + (2 : Int) * v2) ≥ (-3 : Int) := by
  by_cases hg : ((-1 : Int) * v0 + (-2 : Int) * v1 + (2 : Int) * v2) ≥ (-3 : Int)
  · exact hg
  · have hneg : ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * v2) ≥ (4 : Int) := by omega
    exfalso
    have hcut1 : (0 : Int) ≥ (288 : Int) := by omega
    omega
#print axioms linear_63

end RFCuts63

namespace RFCuts64
open RFScientificBase
theorem linear_counterexample_64 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (-5 : Int) * v1) ≥ (6 : Int)) ∧ (¬ (((-2 : Int) * v0 + (-3 : Int) * v1) ≥ (10 : Int))) := by
  exact ⟨(-1 : Int), (-2 : Int), by decide⟩
#print axioms linear_counterexample_64

end RFCuts64

namespace RFCuts65
open RFScientificBase
theorem linear_counterexample_65 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((1 : Int) * v0 + (4 : Int) * v1 + (4 : Int) * v2) ≥ (-6 : Int)) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-5 : Int) * v2) ≥ (-10 : Int)) ∧ (((-2 : Int) * v0 + (-4 : Int) * v1 + (2 : Int) * v2) ≥ (-2 : Int)) ∧ (¬ (((-5 : Int) * v1 + (-4 : Int) * v2) ≥ (5 : Int))) := by
  exact ⟨(-2 : Int), (0 : Int), (-1 : Int), by decide⟩
#print axioms linear_counterexample_65

end RFCuts65

namespace RFCuts66
open RFScientificBase
theorem linear_66 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((5 : Int) * v0 + (-3 : Int) * v1) ≥ (7 : Int)) (h5 : ((-5 : Int) * v0 + (5 : Int) * v1) ≥ (9 : Int)) : ((-2 : Int) * v0 + (2 : Int) * v1) ≥ (5 : Int) := by
  by_cases hg : ((-2 : Int) * v0 + (2 : Int) * v1) ≥ (5 : Int)
  · exact hg
  · have hneg : ((2 : Int) * v0 + (-2 : Int) * v1) ≥ (-4 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0 + (1 : Int) * v1) ≥ (2 : Int) := by omega
    have hcut2 : ((1 : Int) * v0 + (-1 : Int) * v1) ≥ (-2 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (51 : Int) := by omega
    omega
#print axioms linear_66

end RFCuts66

namespace RFCuts67
open RFScientificBase
theorem linear_counterexample_67 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v0 + (4 : Int) * v1) ≥ (3 : Int)) ∧ (((-2 : Int) * v0 + (2 : Int) * v1) ≥ (5 : Int)) ∧ (¬ ((0 : Int) ≥ (8 : Int))) := by
  exact ⟨(-2 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_67

end RFCuts67

namespace RFCuts68
open RFScientificBase
theorem linear_68 (v0 v1 v2 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v2) ≥ (-3 : Int)) (h5 : ((-1 : Int) * v2) ≥ (-3 : Int)) (h6 : ((2 : Int) * v0 + (4 : Int) * v1 + (-2 : Int) * v2) ≥ (0 : Int)) (h7 : ((-3 : Int) * v0 + (-5 : Int) * v1 + (2 : Int) * v2) ≥ (9 : Int)) (h8 : ((-5 : Int) * v0 + (-2 : Int) * v1 + (3 : Int) * v2) ≥ (1 : Int)) : ((-3 : Int) * v0 + (4 : Int) * v1 + (-4 : Int) * v2) ≥ (9 : Int) := by
  by_cases hg : ((-3 : Int) * v0 + (4 : Int) * v1 + (-4 : Int) * v2) ≥ (9 : Int)
  · exact hg
  · have hneg : ((3 : Int) * v0 + (-4 : Int) * v1 + (4 : Int) * v2) ≥ (-8 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0 + (2 : Int) * v1 + (-1 : Int) * v2) ≥ (0 : Int) := by omega
    have hcut2 : (0 : Int) ≥ (186 : Int) := by omega
    omega
#print axioms linear_68

end RFCuts68

namespace RFCuts69
open RFScientificBase
theorem linear_69 (v0 v1 v2 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v2) ≥ (-3 : Int)) (h5 : ((-1 : Int) * v2) ≥ (-3 : Int)) (h6 : ((3 : Int) * v0 + (-3 : Int) * v1 + (-5 : Int) * v2) ≥ (8 : Int)) (h7 : ((2 : Int) * v0 + (5 : Int) * v1 + (-2 : Int) * v2) ≥ (3 : Int)) (h8 : ((4 : Int) * v0 + (3 : Int) * v1 + (3 : Int) * v2) ≥ (-3 : Int)) (h9 : ((1 : Int) * v0) ≥ (-8 : Int)) (h10 : ((-3 : Int) * v0 + (-3 : Int) * v1 + (5 : Int) * v2) ≥ (1 : Int)) : ((3 : Int) * v0 + (-5 : Int) * v1) ≥ (-10 : Int) := by
  by_cases hg : ((3 : Int) * v0 + (-5 : Int) * v1) ≥ (-10 : Int)
  · exact hg
  · have hneg : ((-3 : Int) * v0 + (5 : Int) * v1) ≥ (11 : Int) := by omega
    exfalso
    have hcut1 : (0 : Int) ≥ (2175 : Int) := by omega
    omega
#print axioms linear_69

end RFCuts69

namespace RFCuts70
open RFScientificBase
theorem linear_counterexample_70 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-3 : Int) * v0) ≥ (-2 : Int)) ∧ (((-3 : Int) * v0) ≥ (-3 : Int)) ∧ (((4 : Int) * v0) ≥ (-5 : Int)) ∧ (((-4 : Int) * v0) ≥ (-5 : Int)) ∧ (¬ (((2 : Int) * v0) ≥ (9 : Int))) := by
  exact ⟨(0 : Int), by decide⟩
#print axioms linear_counterexample_70

end RFCuts70

namespace RFCuts71
open RFScientificBase
theorem linear_counterexample_71 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (4 : Int) * v1) ≥ (-4 : Int)) ∧ (((-3 : Int) * v0 + (1 : Int) * v1) ≥ (4 : Int)) ∧ (((-5 : Int) * v0 + (1 : Int) * v1) ≥ (6 : Int)) ∧ (((-3 : Int) * v1) ≥ (-1 : Int)) ∧ (¬ (((5 : Int) * v0 + (-1 : Int) * v1) ≥ (4 : Int))) := by
  exact ⟨(-2 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_71

end RFCuts71

namespace RFCuts72
open RFScientificBase
theorem linear_counterexample_72 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((4 : Int) * v0 + (-4 : Int) * v1 + (3 : Int) * v2) ≥ (5 : Int)) ∧ (((-1 : Int) * v0 + (3 : Int) * v1 + (-3 : Int) * v2) ≥ (-3 : Int)) ∧ (((1 : Int) * v0 + (-2 : Int) * v1 + (-2 : Int) * v2) ≥ (-5 : Int)) ∧ (((-1 : Int) * v0 + (4 : Int) * v1 + (-3 : Int) * v2) ≥ (0 : Int)) ∧ (((-3 : Int) * v1 + (-5 : Int) * v2) ≥ (-4 : Int)) ∧ (¬ (((5 : Int) * v1 + (1 : Int) * v2) ≥ (4 : Int))) := by
  exact ⟨(2 : Int), (0 : Int), (-1 : Int), by decide⟩
#print axioms linear_counterexample_72

end RFCuts72

namespace RFCuts73
open RFScientificBase
theorem linear_counterexample_73 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((4 : Int) * v0 + (-5 : Int) * v1) ≥ (-6 : Int)) ∧ (((3 : Int) * v0 + (-1 : Int) * v1) ≥ (6 : Int)) ∧ (¬ (((3 : Int) * v0 + (-3 : Int) * v1) ≥ (6 : Int))) := by
  exact ⟨(3 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_73

end RFCuts73

namespace RFCuts74
open RFScientificBase
theorem linear_74 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v0) ≥ (-7 : Int)) (h3 : ((-2 : Int) * v0) ≥ (4 : Int)) (h4 : ((2 : Int) * v0) ≥ (9 : Int)) : ((5 : Int) * v0) ≥ (-3 : Int) := by
  by_cases hg : ((5 : Int) * v0) ≥ (-3 : Int)
  · exact hg
  · have hneg : ((-5 : Int) * v0) ≥ (4 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (5 : Int) := by omega
    have hcut3 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (20 : Int) := by omega
    omega
#print axioms linear_74

end RFCuts74

namespace RFCuts75
open RFScientificBase
theorem linear_counterexample_75 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((2 : Int) * v1 + (3 : Int) * v2) ≥ (-1 : Int)) ∧ (((5 : Int) * v0 + (-5 : Int) * v1 + (4 : Int) * v2) ≥ (8 : Int)) ∧ (((-1 : Int) * v0 + (-2 : Int) * v1 + (1 : Int) * v2) ≥ (5 : Int)) ∧ (((1 : Int) * v0 + (-5 : Int) * v1 + (-2 : Int) * v2) ≥ (7 : Int)) ∧ (¬ (((-3 : Int) * v0 + (3 : Int) * v1 + (1 : Int) * v2) ≥ (-5 : Int))) := by
  exact ⟨(1 : Int), (-2 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_75

end RFCuts75

namespace RFCuts76
open RFScientificBase
theorem linear_counterexample_76 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((2 : Int) * v0 + (-3 : Int) * v1 + (2 : Int) * v2) ≥ (8 : Int)) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-2 : Int) * v2) ≥ (-9 : Int)) ∧ (¬ (((4 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2) ≥ (1 : Int))) := by
  exact ⟨(1 : Int), (-2 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_76

end RFCuts76

namespace RFCuts77
open RFScientificBase
theorem linear_counterexample_77 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((3 : Int) * v0) ≥ (-4 : Int)) ∧ (((5 : Int) * v0 + (-1 : Int) * v1) ≥ (-7 : Int)) ∧ (((-2 : Int) * v0 + (3 : Int) * v1) ≥ (0 : Int)) ∧ (¬ (((-5 : Int) * v0) ≥ (5 : Int))) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_77

end RFCuts77

namespace RFCuts78
open RFScientificBase
theorem linear_counterexample_78 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((5 : Int) * v1 + (-5 : Int) * v2) ≥ (-4 : Int)) ∧ (((3 : Int) * v0 + (4 : Int) * v1 + (-2 : Int) * v2) ≥ (1 : Int)) ∧ (¬ (((5 : Int) * v1 + (-4 : Int) * v2) ≥ (5 : Int))) := by
  exact ⟨(-1 : Int), (3 : Int), (3 : Int), by decide⟩
#print axioms linear_counterexample_78

end RFCuts78

namespace RFCuts79
open RFScientificBase
theorem linear_79 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v0) ≥ (7 : Int)) (h3 : ((5 : Int) * v0) ≥ (0 : Int)) (h4 : ((3 : Int) * v0) ≥ (4 : Int)) : ((2 : Int) * v0) ≥ (-10 : Int) := by
  by_cases hg : ((2 : Int) * v0) ≥ (-10 : Int)
  · exact hg
  · have hneg : ((-2 : Int) * v0) ≥ (11 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut3 : ((-1 : Int) * v0) ≥ (6 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (82 : Int) := by omega
    omega
#print axioms linear_79

end RFCuts79

namespace RFCuts80
open RFScientificBase
theorem linear_counterexample_80 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (-3 : Int) * v1 + (3 : Int) * v2) ≥ (2 : Int)) ∧ (((-2 : Int) * v0 + (-1 : Int) * v2) ≥ (-1 : Int)) ∧ (((5 : Int) * v0 + (-4 : Int) * v1 + (3 : Int) * v2) ≥ (-8 : Int)) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2) ≥ (3 : Int)) ∧ (((-4 : Int) * v0 + (-1 : Int) * v2) ≥ (-5 : Int)) ∧ (¬ (((-5 : Int) * v0 + (1 : Int) * v1 + (5 : Int) * v2) ≥ (-5 : Int))) := by
  exact ⟨(2 : Int), (-2 : Int), (-3 : Int), by decide⟩
#print axioms linear_counterexample_80

end RFCuts80

namespace RFCuts81
open RFScientificBase
theorem linear_counterexample_81 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (1 : Int) * v1) ≥ (6 : Int)) ∧ (((2 : Int) * v0 + (-5 : Int) * v1) ≥ (2 : Int)) ∧ (((1 : Int) * v0 + (-3 : Int) * v1) ≥ (5 : Int)) ∧ (¬ (((-2 : Int) * v0 + (4 : Int) * v1) ≥ (7 : Int))) := by
  exact ⟨(3 : Int), (-1 : Int), by decide⟩
#print axioms linear_counterexample_81

end RFCuts81

namespace RFCuts82
open RFScientificBase
theorem linear_82 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v0 + (-4 : Int) * v1) ≥ (8 : Int)) (h5 : ((2 : Int) * v0 + (4 : Int) * v1) ≥ (0 : Int)) (h6 : ((-3 : Int) * v1) ≥ (10 : Int)) (h7 : ((3 : Int) * v0 + (-1 : Int) * v1) ≥ (-6 : Int)) (h8 : ((4 : Int) * v0 + (-1 : Int) * v1) ≥ (-7 : Int)) : ((-4 : Int) * v0 + (4 : Int) * v1) ≥ (-1 : Int) := by
  by_cases hg : ((-4 : Int) * v0 + (4 : Int) * v1) ≥ (-1 : Int)
  · exact hg
  · have hneg : ((4 : Int) * v0 + (-4 : Int) * v1) ≥ (2 : Int) := by omega
    exfalso
    have hcut1 : ((1 : Int) * v0 + (2 : Int) * v1) ≥ (0 : Int) := by omega
    have hcut2 : ((-1 : Int) * v1) ≥ (4 : Int) := by omega
    have hcut3 : ((1 : Int) * v0 + (-1 : Int) * v1) ≥ (1 : Int) := by omega
    have hcut4 : (0 : Int) ≥ (16 : Int) := by omega
    omega
#print axioms linear_82

end RFCuts82

namespace RFCuts83
open RFScientificBase
theorem linear_counterexample_83 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-4 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ (3 : Int)) ∧ (¬ (((-3 : Int) * v0 + (-1 : Int) * v1 + (-1 : Int) * v2) ≥ (-9 : Int))) := by
  exact ⟨(2 : Int), (3 : Int), (1 : Int), by decide⟩
#print axioms linear_counterexample_83

end RFCuts83

namespace RFCuts84
open RFScientificBase
theorem linear_counterexample_84 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-5 : Int) * v0) ≥ (-4 : Int)) ∧ (¬ (((3 : Int) * v0) ≥ (8 : Int))) := by
  exact ⟨(0 : Int), by decide⟩
#print axioms linear_counterexample_84

end RFCuts84

namespace RFCuts85
open RFScientificBase
theorem linear_counterexample_85 : ∃ (v0 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-5 : Int) * v0) ≥ (8 : Int)) ∧ (((-3 : Int) * v0) ≥ (1 : Int)) ∧ (((1 : Int) * v0) ≥ (-4 : Int)) ∧ (((-4 : Int) * v0) ≥ (-4 : Int)) ∧ (¬ (((4 : Int) * v0) ≥ (5 : Int))) := by
  exact ⟨(-2 : Int), by decide⟩
#print axioms linear_counterexample_85

end RFCuts85

namespace RFCuts86
open RFScientificBase
theorem linear_86 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((2 : Int) * v0 + (-5 : Int) * v1) ≥ (2 : Int)) (h5 : ((-5 : Int) * v0) ≥ (8 : Int)) (h6 : ((3 : Int) * v0) ≥ (10 : Int)) (h7 : ((5 : Int) * v0 + (-4 : Int) * v1) ≥ (-4 : Int)) : ((5 : Int) * v0 + (1 : Int) * v1) ≥ (7 : Int) := by
  by_cases hg : ((5 : Int) * v0 + (1 : Int) * v1) ≥ (7 : Int)
  · exact hg
  · have hneg : ((-5 : Int) * v0 + (-1 : Int) * v1) ≥ (-6 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (4 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (104 : Int) := by omega
    omega
#print axioms linear_86

end RFCuts86

namespace RFCuts87
open RFScientificBase
theorem linear_87 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-4 : Int) * v0) ≥ (-10 : Int)) (h3 : ((-5 : Int) * v0) ≥ (8 : Int)) (h4 : ((-2 : Int) * v0) ≥ (-4 : Int)) (h5 : ((4 : Int) * v0) ≥ (-4 : Int)) : ((2 : Int) * v0) ≥ (2 : Int) := by
  by_cases hg : ((2 : Int) * v0) ≥ (2 : Int)
  · exact hg
  · have hneg : ((-2 : Int) * v0) ≥ (-1 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (-2 : Int) := by omega
    have hcut2 : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut3 : ((1 : Int) * v0) ≥ (-1 : Int) := by omega
    have hcut4 : ((-1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut5 : (0 : Int) ≥ (8 : Int) := by omega
    omega
#print axioms linear_87

end RFCuts87

namespace RFCuts88
open RFScientificBase
theorem linear_counterexample_88 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((3 : Int) * v0 + (-2 : Int) * v1) ≥ (-7 : Int)) ∧ (¬ (((-4 : Int) * v0 + (1 : Int) * v1) ≥ (10 : Int))) := by
  exact ⟨(-2 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_88

end RFCuts88

namespace RFCuts89
open RFScientificBase
theorem linear_counterexample_89 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-3 : Int) * v0 + (-2 : Int) * v1 + (-4 : Int) * v2) ≥ (3 : Int)) ∧ (((-5 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * v2) ≥ (4 : Int)) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (2 : Int) * v2) ≥ (-7 : Int)) ∧ (((-1 : Int) * v0 + (-1 : Int) * v1 + (1 : Int) * v2) ≥ (-9 : Int)) ∧ (((4 : Int) * v0 + (-5 : Int) * v1 + (5 : Int) * v2) ≥ (-9 : Int)) ∧ (¬ (((-1 : Int) * v0 + (-4 : Int) * v1 + (4 : Int) * v2) ≥ (9 : Int))) := by
  exact ⟨(-1 : Int), (0 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_89

end RFCuts89

namespace RFCuts90
open RFScientificBase
theorem linear_counterexample_90 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((5 : Int) * v0 + (5 : Int) * v1) ≥ (8 : Int)) ∧ (¬ (((-4 : Int) * v0 + (1 : Int) * v1) ≥ (8 : Int))) := by
  exact ⟨(-1 : Int), (3 : Int), by decide⟩
#print axioms linear_counterexample_90

end RFCuts90

namespace RFCuts91
open RFScientificBase
theorem linear_counterexample_91 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((5 : Int) * v0 + (-2 : Int) * v1 + (-4 : Int) * v2) ≥ (1 : Int)) ∧ (¬ (((5 : Int) * v0 + (5 : Int) * v1 + (1 : Int) * v2) ≥ (-2 : Int))) := by
  exact ⟨(1 : Int), (-2 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_91

end RFCuts91

namespace RFCuts92
open RFScientificBase
theorem linear_92 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((-3 : Int) * v0 + (2 : Int) * v1) ≥ (10 : Int)) (h5 : ((5 : Int) * v0 + (1 : Int) * v1) ≥ (9 : Int)) (h6 : ((1 : Int) * v0 + (1 : Int) * v1) ≥ (-9 : Int)) : ((3 : Int) * v0 + (2 : Int) * v1) ≥ (4 : Int) := by
  by_cases hg : ((3 : Int) * v0 + (2 : Int) * v1) ≥ (4 : Int)
  · exact hg
  · have hneg : ((-3 : Int) * v0 + (-2 : Int) * v1) ≥ (-3 : Int) := by omega
    exfalso
    have hcut1 : (0 : Int) ≥ (36 : Int) := by omega
    omega
#print axioms linear_92

end RFCuts92

namespace RFCuts93
open RFScientificBase
theorem linear_93 (v0 v1 v2 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v2) ≥ (-3 : Int)) (h5 : ((-1 : Int) * v2) ≥ (-3 : Int)) (h6 : ((1 : Int) * v2) ≥ (2 : Int)) (h7 : ((1 : Int) * v0 + (-1 : Int) * v1 + (-5 : Int) * v2) ≥ (7 : Int)) (h8 : ((-1 : Int) * v0 + (1 : Int) * v1) ≥ (-10 : Int)) : ((-1 : Int) * v0 + (5 : Int) * v1 + (3 : Int) * v2) ≥ (2 : Int) := by
  by_cases hg : ((-1 : Int) * v0 + (5 : Int) * v1 + (3 : Int) * v2) ≥ (2 : Int)
  · exact hg
  · have hneg : ((1 : Int) * v0 + (-5 : Int) * v1 + (-3 : Int) * v2) ≥ (-1 : Int) := by omega
    exfalso
    have hcut1 : (0 : Int) ≥ (11 : Int) := by omega
    omega
#print axioms linear_93

end RFCuts93

namespace RFCuts94
open RFScientificBase
theorem linear_94 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-5 : Int) * v0) ≥ (9 : Int)) (h3 : ((3 : Int) * v0) ≥ (4 : Int)) : ((2 : Int) * v0) ≥ (-2 : Int) := by
  by_cases hg : ((2 : Int) * v0) ≥ (-2 : Int)
  · exact hg
  · have hneg : ((-2 : Int) * v0) ≥ (3 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (67 : Int) := by omega
    omega
#print axioms linear_94

end RFCuts94

namespace RFCuts95
open RFScientificBase
theorem linear_95 (v0 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((-5 : Int) * v0) ≥ (5 : Int)) (h3 : ((3 : Int) * v0) ≥ (5 : Int)) (h4 : ((-4 : Int) * v0) ≥ (1 : Int)) (h5 : ((-5 : Int) * v0) ≥ (-6 : Int)) : ((-4 : Int) * v0) ≥ (3 : Int) := by
  by_cases hg : ((-4 : Int) * v0) ≥ (3 : Int)
  · exact hg
  · have hneg : ((4 : Int) * v0) ≥ (-2 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (1 : Int) := by omega
    have hcut2 : ((1 : Int) * v0) ≥ (2 : Int) := by omega
    have hcut3 : ((-1 : Int) * v0) ≥ (-1 : Int) := by omega
    have hcut4 : ((1 : Int) * v0) ≥ (0 : Int) := by omega
    have hcut5 : (0 : Int) ≥ (50 : Int) := by omega
    omega
#print axioms linear_95

end RFCuts95

namespace RFCuts96
open RFScientificBase
theorem linear_96 (v0 v1 : Int) (h0 : ((1 : Int) * v0) ≥ (-3 : Int)) (h1 : ((-1 : Int) * v0) ≥ (-3 : Int)) (h2 : ((1 : Int) * v1) ≥ (-3 : Int)) (h3 : ((-1 : Int) * v1) ≥ (-3 : Int)) (h4 : ((1 : Int) * v0 + (-1 : Int) * v1) ≥ (0 : Int)) (h5 : ((3 : Int) * v0 + (4 : Int) * v1) ≥ (-6 : Int)) (h6 : ((-4 : Int) * v0) ≥ (9 : Int)) : ((4 : Int) * v0 + (2 : Int) * v1) ≥ (-9 : Int) := by
  by_cases hg : ((4 : Int) * v0 + (2 : Int) * v1) ≥ (-9 : Int)
  · exact hg
  · have hneg : ((-4 : Int) * v0 + (-2 : Int) * v1) ≥ (10 : Int) := by omega
    exfalso
    have hcut1 : ((-1 : Int) * v0) ≥ (3 : Int) := by omega
    have hcut2 : ((-2 : Int) * v0 + (-1 : Int) * v1) ≥ (5 : Int) := by omega
    have hcut3 : (0 : Int) ≥ (18 : Int) := by omega
    omega
#print axioms linear_96

end RFCuts96

namespace RFCuts97
open RFScientificBase
theorem linear_counterexample_97 : ∃ (v0 v1 v2 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-1 : Int) * v2) ≥ (-3 : Int)) ∧ (((-3 : Int) * v0 + (2 : Int) * v1 + (5 : Int) * v2) ≥ (9 : Int)) ∧ (((-3 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ (-8 : Int)) ∧ (((-4 : Int) * v0 + (3 : Int) * v1 + (2 : Int) * v2) ≥ (-2 : Int)) ∧ (((1 : Int) * v0 + (-2 : Int) * v1 + (5 : Int) * v2) ≥ (2 : Int)) ∧ (¬ (((4 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ (-3 : Int))) := by
  exact ⟨(0 : Int), (1 : Int), (2 : Int), by decide⟩
#print axioms linear_counterexample_97

end RFCuts97

namespace RFCuts98
open RFScientificBase
theorem linear_counterexample_98 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-5 : Int) * v0 + (2 : Int) * v1) ≥ (1 : Int)) ∧ (((-4 : Int) * v0 + (-4 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0 + (2 : Int) * v1) ≥ (5 : Int)) ∧ (((-4 : Int) * v0 + (-1 : Int) * v1) ≥ (7 : Int)) ∧ (¬ (((-2 : Int) * v0 + (-2 : Int) * v1) ≥ (10 : Int))) := by
  exact ⟨(-3 : Int), (1 : Int), by decide⟩
#print axioms linear_counterexample_98

end RFCuts98

namespace RFCuts99
open RFScientificBase
theorem linear_counterexample_99 : ∃ (v0 v1 : Int), (((1 : Int) * v0) ≥ (-3 : Int)) ∧ (((-1 : Int) * v0) ≥ (-3 : Int)) ∧ (((1 : Int) * v1) ≥ (-3 : Int)) ∧ (((-1 : Int) * v1) ≥ (-3 : Int)) ∧ (((1 : Int) * v0 + (1 : Int) * v1) ≥ (2 : Int)) ∧ (((-1 : Int) * v1) ≥ (-7 : Int)) ∧ (((5 : Int) * v0) ≥ (-6 : Int)) ∧ (((5 : Int) * v0) ≥ (-7 : Int)) ∧ (¬ (((-5 : Int) * v0 + (4 : Int) * v1) ≥ (-7 : Int))) := by
  exact ⟨(2 : Int), (0 : Int), by decide⟩
#print axioms linear_counterexample_99

end RFCuts99

namespace RFCuts100
open RFScientificBase
theorem linear_100 (v0 : Int) (h0 : ((-1 : Int) * v0) ≥ (0 : Int)) : ((-1 : Int) * v0) ≥ (0 : Int) := by
  by_cases hg : ((-1 : Int) * v0) ≥ (0 : Int)
  · exact hg
  · have hneg : ((1 : Int) * v0) ≥ (1 : Int) := by omega
    exfalso
    by_cases hs1 : v0 ≤ (0 : Int)
    · have hcut2 : (0 : Int) ≥ (1 : Int) := by omega
      omega
    · have hcut3 : (0 : Int) ≥ (1 : Int) := by omega
      omega
#print axioms linear_100

end RFCuts100
