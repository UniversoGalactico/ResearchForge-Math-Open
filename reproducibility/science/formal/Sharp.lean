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

namespace RFSharp0
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) : ((2 : Int) * v0 + (-2 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-2 : Int) * v1) = 0) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp0

namespace RFSharp1
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h4 : ((2 : Int) * v0 + (5 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h5 : ((4 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v2) ≥ 0) : ((21 : Int) * v0 + (35 : Int) * v1 + (-50 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (5 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v2) ≥ 0) ∧ (((21 : Int) * v0 + (35 : Int) * v1 + (-50 : Int) * v2) = 0) := by
  exact ⟨(15 : Int), (1 : Int), (7 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp1

namespace RFSharp2
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (4 : Int) * v1 + (-7 : Int) * v2) ≥ 0) : ((8 : Int) * v0 + (4 : Int) * v1 + (-7 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v0 + (4 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((8 : Int) * v0 + (4 : Int) * v1 + (-7 : Int) * v2) = 0) := by
  exact ⟨(0 : Int), (7 : Int), (4 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp2

namespace RFSharp3
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((2 : Int) * v0 + (1 : Int) * v1 + (5 : Int) * v2 + (-2 : Int) * v3) ≥ 0) (h5 : ((4 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-8 : Int) * v3) ≥ 0) : ((5 : Int) * v0 + (3 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (5 : Int) * v2 + (-2 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-8 : Int) * v3) ≥ 0) ∧ (((5 : Int) * v0 + (3 : Int) * v1) = 0) := by
  exact ⟨(0 : Int), (0 : Int), (8 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp3

namespace RFSharp4
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((1 : Int) * v0 + (1 : Int) * v1 + (-6 : Int) * v2) ≥ 0) : ((3 : Int) * v0 + (2 : Int) * v1 + (-12 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((1 : Int) * v0 + (1 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (-12 : Int) * v2) = 0) := by
  exact ⟨(0 : Int), (6 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp4

namespace RFSharp5
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((3 : Int) * v0 + (-2 : Int) * v1) ≥ 0) (h3 : ((5 : Int) * v0 + (-1 : Int) * v1) ≥ 0) (h4 : ((3 : Int) * v0 + (-3 : Int) * v1) ≥ 0) : ((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((3 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-1 : Int) * v1) ≥ 0) ∧ (((3 : Int) * v0 + (-3 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) = 0) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp5

namespace RFSharp6
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((3 : Int) * v0 + (1 : Int) * v1 + (5 : Int) * v2 + (-3 : Int) * v3) ≥ 0) (h5 : ((4 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-5 : Int) * v3) ≥ 0) (h6 : ((1 : Int) * v0 + (5 : Int) * v1 + (5 : Int) * v2 + (-1 : Int) * v3) ≥ 0) (h7 : ((3 : Int) * v0 + (5 : Int) * v1 + (2 : Int) * v2 + (-3 : Int) * v3) ≥ 0) : ((35 : Int) * v0 + (14 : Int) * v1 + (7 : Int) * v2 + (-10 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (5 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (5 : Int) * v1 + (5 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (5 : Int) * v1 + (2 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((35 : Int) * v0 + (14 : Int) * v1 + (7 : Int) * v2 + (-10 : Int) * v3) = 0) := by
  exact ⟨(0 : Int), (1 : Int), (8 : Int), (7 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp6

namespace RFSharp7
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((5 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h4 : ((1 : Int) * v0 + (5 : Int) * v1 + (-2 : Int) * v2) ≥ 0) (h5 : ((4 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0) (h6 : ((1 : Int) * v0 + (2 : Int) * v1 + (-9 : Int) * v2) ≥ 0) : ((2 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((5 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (5 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-9 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v1) = 0) := by
  exact ⟨(9 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp7

namespace RFSharp8
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((3 : Int) * v0 + (2 : Int) * v1 + (4 : Int) * v2 + (-3 : Int) * v3) ≥ 0) (h5 : ((2 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) (h6 : ((2 : Int) * v0 + (5 : Int) * v1 + (1 : Int) * v2 + (-3 : Int) * v3) ≥ 0) (h7 : ((4 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0) : ((2 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-3 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (4 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (5 : Int) * v1 + (1 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-3 : Int) * v3) = 0) := by
  exact ⟨(3 : Int), (0 : Int), (0 : Int), (2 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp8

namespace RFSharp9
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((5 : Int) * v0 + (5 : Int) * v1 + (-9 : Int) * v2) ≥ 0) (h4 : ((4 : Int) * v0 + (2 : Int) * v1 + (-6 : Int) * v2) ≥ 0) : ((10 : Int) * v0 + (20 : Int) * v1 + (-18 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((5 : Int) * v0 + (5 : Int) * v1 + (-9 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (2 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((10 : Int) * v0 + (20 : Int) * v1 + (-18 : Int) * v2) = 0) := by
  exact ⟨(9 : Int), (0 : Int), (5 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp9

namespace RFSharp10
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h4 : ((5 : Int) * v0 + (2 : Int) * v1 + (-6 : Int) * v2) ≥ 0) (h5 : ((2 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h6 : ((5 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ 0) : ((5 : Int) * v0) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (2 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0) = 0) := by
  exact ⟨(0 : Int), (5 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp10

namespace RFSharp11
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((5 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h4 : ((2 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h5 : ((3 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v2) ≥ 0) : ((1 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((5 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) = 0) := by
  exact ⟨(3 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp11

namespace RFSharp12
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v2) ≥ 0) : ((4 : Int) * v0) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0) = 0) := by
  exact ⟨(0 : Int), (3 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp12

namespace RFSharp13
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (3 : Int) * v1 + (-7 : Int) * v2) ≥ 0) (h4 : ((5 : Int) * v0 + (4 : Int) * v1 + (-8 : Int) * v2) ≥ 0) : ((3 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (4 : Int) * v1 + (-8 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v1) = 0) := by
  exact ⟨(7 : Int), (0 : Int), (3 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp13

namespace RFSharp14
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((1 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-8 : Int) * v3) ≥ 0) (h5 : ((3 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2 + (-6 : Int) * v3) ≥ 0) : ((8 : Int) * v0 + (12 : Int) * v1 + (4 : Int) * v2 + (-19 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((1 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-8 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((8 : Int) * v0 + (12 : Int) * v1 + (4 : Int) * v2 + (-19 : Int) * v3) = 0) := by
  exact ⟨(5 : Int), (0 : Int), (9 : Int), (4 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp14

namespace RFSharp15
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (1 : Int) * v1 + (-7 : Int) * v2) ≥ 0) : ((15 : Int) * v0 + (15 : Int) * v1 + (-35 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((15 : Int) * v0 + (15 : Int) * v1 + (-35 : Int) * v2) = 0) := by
  exact ⟨(7 : Int), (0 : Int), (3 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp15

namespace RFSharp16
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((1 : Int) * v0 + (3 : Int) * v1 + (5 : Int) * v2 + (-8 : Int) * v3) ≥ 0) : ((4 : Int) * v0 + (3 : Int) * v1 + (5 : Int) * v2 + (-8 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((1 : Int) * v0 + (3 : Int) * v1 + (5 : Int) * v2 + (-8 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (5 : Int) * v2 + (-8 : Int) * v3) = 0) := by
  exact ⟨(0 : Int), (8 : Int), (0 : Int), (3 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp16

namespace RFSharp17
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) (h3 : ((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) (h4 : ((2 : Int) * v0 + (-9 : Int) * v1) ≥ 0) : ((2 : Int) * v0 + (-9 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-9 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-9 : Int) * v1) = 0) := by
  exact ⟨(9 : Int), (2 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp17

namespace RFSharp18
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((3 : Int) * v0 + (5 : Int) * v1 + (4 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h5 : ((3 : Int) * v0 + (1 : Int) * v1 + (4 : Int) * v2 + (-4 : Int) * v3) ≥ 0) : ((2 : Int) * v0 + (3 : Int) * v1 + (2 : Int) * v2 + (-3 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (5 : Int) * v1 + (4 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (4 : Int) * v2 + (-4 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (2 : Int) * v2 + (-3 : Int) * v3) = 0) := by
  exact ⟨(0 : Int), (0 : Int), (3 : Int), (2 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp18

namespace RFSharp19
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v0 + (4 : Int) * v1 + (-4 : Int) * v2) ≥ 0) (h4 : ((5 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h5 : ((2 : Int) * v0 + (2 : Int) * v1 + (-8 : Int) * v2) ≥ 0) : ((2 : Int) * v0 + (5 : Int) * v1 + (-8 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v0 + (4 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (2 : Int) * v1 + (-8 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (5 : Int) * v1 + (-8 : Int) * v2) = 0) := by
  exact ⟨(4 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp19

namespace RFSharp20
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((5 : Int) * v0 + (-2 : Int) * v1) ≥ 0) (h3 : ((4 : Int) * v0 + (-9 : Int) * v1) ≥ 0) : ((4 : Int) * v0 + (-9 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((5 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-9 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-9 : Int) * v1) = 0) := by
  exact ⟨(9 : Int), (4 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp20

namespace RFSharp21
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((3 : Int) * v0 + (2 : Int) * v1 + (2 : Int) * v2 + (-9 : Int) * v3) ≥ 0) (h5 : ((5 : Int) * v0 + (5 : Int) * v1 + (3 : Int) * v2 + (-3 : Int) * v3) ≥ 0) : ((4 : Int) * v0 + (5 : Int) * v1 + (2 : Int) * v2 + (-9 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (2 : Int) * v2 + (-9 : Int) * v3) ≥ 0) ∧ (((5 : Int) * v0 + (5 : Int) * v1 + (3 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (5 : Int) * v1 + (2 : Int) * v2 + (-9 : Int) * v3) = 0) := by
  exact ⟨(0 : Int), (0 : Int), (9 : Int), (2 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp21

namespace RFSharp22
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * v2) ≥ 0) (h4 : ((3 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h5 : ((5 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h6 : ((3 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) ≥ 0) : ((1 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) = 0) := by
  exact ⟨(2 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp22

namespace RFSharp23
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v0 + (5 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h4 : ((2 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) ≥ 0) (h5 : ((1 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h6 : ((5 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * v2) ≥ 0) : ((5 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v0 + (5 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) = 0) := by
  exact ⟨(0 : Int), (3 : Int), (2 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp23

namespace RFSharp24
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((2 : Int) * v0 + (-5 : Int) * v1) ≥ 0) (h3 : ((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) : ((6 : Int) * v0 + (-15 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((2 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((6 : Int) * v0 + (-15 : Int) * v1) = 0) := by
  exact ⟨(5 : Int), (2 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp24

namespace RFSharp25
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((2 : Int) * v0 + (-4 : Int) * v1) ≥ 0) : ((4 : Int) * v0 + (-8 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((2 : Int) * v0 + (-4 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-8 : Int) * v1) = 0) := by
  exact ⟨(2 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp25

namespace RFSharp26
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((5 : Int) * v0 + (-3 : Int) * v1) ≥ 0) (h3 : ((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) (h4 : ((3 : Int) * v0 + (-5 : Int) * v1) ≥ 0) (h5 : ((1 : Int) * v0 + (-4 : Int) * v1) ≥ 0) : (0 : Int) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((5 : Int) * v0 + (-3 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((3 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-4 : Int) * v1) ≥ 0) ∧ ((0 : Int) = 0) := by
  exact ⟨(4 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp26

namespace RFSharp27
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((3 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-5 : Int) * v3) ≥ 0) : ((12 : Int) * v0 + (6 : Int) * v1 + (9 : Int) * v2 + (-20 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((12 : Int) * v0 + (6 : Int) * v1 + (9 : Int) * v2 + (-20 : Int) * v3) = 0) := by
  exact ⟨(5 : Int), (0 : Int), (0 : Int), (3 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp27

namespace RFSharp28
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v0 + (3 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h4 : ((1 : Int) * v0 + (2 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h5 : ((3 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0) : (0 : Int) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ ((0 : Int) = 0) := by
  exact ⟨(2 : Int), (9 : Int), (7 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp28

namespace RFSharp29
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((2 : Int) * v0 + (5 : Int) * v1 + (4 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h5 : ((1 : Int) * v0 + (3 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h6 : ((5 : Int) * v0 + (2 : Int) * v1 + (4 : Int) * v2 + (-9 : Int) * v3) ≥ 0) : ((44 : Int) * v0 + (33 : Int) * v1 + (44 : Int) * v2 + (-96 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (5 : Int) * v1 + (4 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (3 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((5 : Int) * v0 + (2 : Int) * v1 + (4 : Int) * v2 + (-9 : Int) * v3) ≥ 0) ∧ (((44 : Int) * v0 + (33 : Int) * v1 + (44 : Int) * v2 + (-96 : Int) * v3) = 0) := by
  exact ⟨(3 : Int), (0 : Int), (21 : Int), (11 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp29

namespace RFSharp30
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((1 : Int) * v0 + (-2 : Int) * v1) ≥ 0) (h3 : ((4 : Int) * v0 + (-2 : Int) * v1) ≥ 0) (h4 : ((3 : Int) * v0 + (-4 : Int) * v1) ≥ 0) : ((5 : Int) * v0 + (-10 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((1 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((3 : Int) * v0 + (-4 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-10 : Int) * v1) = 0) := by
  exact ⟨(2 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp30

namespace RFSharp31
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (3 : Int) * v1 + (-7 : Int) * v2) ≥ 0) (h4 : ((2 : Int) * v0 + (1 : Int) * v1 + (-8 : Int) * v2) ≥ 0) (h5 : ((1 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h6 : ((4 : Int) * v0 + (3 : Int) * v1 + (-6 : Int) * v2) ≥ 0) : ((2 : Int) * v0 + (4 : Int) * v1 + (-8 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (-8 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-8 : Int) * v2) = 0) := by
  exact ⟨(4 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp31

namespace RFSharp32
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((5 : Int) * v0 + (5 : Int) * v1 + (-2 : Int) * v2) ≥ 0) (h4 : ((5 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h5 : ((1 : Int) * v0 + (2 : Int) * v1 + (-1 : Int) * v2) ≥ 0) : ((1 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((5 : Int) * v0 + (5 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0 + (5 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v1) = 0) := by
  exact ⟨(1 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp32

namespace RFSharp33
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((4 : Int) * v0 + (5 : Int) * v1 + (1 : Int) * v2 + (-8 : Int) * v3) ≥ 0) (h5 : ((2 : Int) * v0 + (3 : Int) * v1 + (1 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h6 : ((3 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) : ((4 : Int) * v0 + (4 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((4 : Int) * v0 + (5 : Int) * v1 + (1 : Int) * v2 + (-8 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (1 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (4 : Int) * v1) = 0) := by
  exact ⟨(0 : Int), (0 : Int), (8 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp33

namespace RFSharp34
open RFScientificBase
theorem valuation_lower_bound (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((4 : Int) * v0 + (-8 : Int) * v1) ≥ 0) (h3 : ((5 : Int) * v0 + (-1 : Int) * v1) ≥ 0) : ((5 : Int) * v0 + (-10 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((4 : Int) * v0 + (-8 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-1 : Int) * v1) ≥ 0) ∧ (((5 : Int) * v0 + (-10 : Int) * v1) = 0) := by
  exact ⟨(2 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp34

namespace RFSharp35
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((5 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-9 : Int) * v3) ≥ 0) (h5 : ((2 : Int) * v0 + (5 : Int) * v1 + (1 : Int) * v2 + (-9 : Int) * v3) ≥ 0) (h6 : ((4 : Int) * v0 + (5 : Int) * v1 + (5 : Int) * v2 + (-3 : Int) * v3) ≥ 0) : ((57 : Int) * v0 + (57 : Int) * v1 + (57 : Int) * v2 + (-135 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((5 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-9 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (5 : Int) * v1 + (1 : Int) * v2 + (-9 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (5 : Int) * v1 + (5 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((57 : Int) * v0 + (57 : Int) * v1 + (57 : Int) * v2 + (-135 : Int) * v3) = 0) := by
  exact ⟨(18 : Int), (27 : Int), (0 : Int), (19 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp35

namespace RFSharp36
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v0 + (3 : Int) * v1 + (-8 : Int) * v2) ≥ 0) (h4 : ((4 : Int) * v0 + (1 : Int) * v1 + (-6 : Int) * v2) ≥ 0) : ((5 : Int) * v0) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (-8 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((5 : Int) * v0) = 0) := by
  exact ⟨(0 : Int), (6 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp36

namespace RFSharp37
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((4 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-9 : Int) * v3) ≥ 0) : ((1 : Int) * v1 + (1 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((4 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-9 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v1 + (1 : Int) * v2) = 0) := by
  exact ⟨(9 : Int), (0 : Int), (0 : Int), (4 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp37

namespace RFSharp38
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((5 : Int) * v0 + (5 : Int) * v1 + (-4 : Int) * v2) ≥ 0) (h4 : ((4 : Int) * v0 + (5 : Int) * v1 + (-4 : Int) * v2) ≥ 0) (h5 : ((1 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0) (h6 : ((3 : Int) * v0 + (3 : Int) * v1 + (-3 : Int) * v2) ≥ 0) : ((1 : Int) * v0 + (5 : Int) * v1 + (-6 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((5 : Int) * v0 + (5 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (5 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (5 : Int) * v1 + (-6 : Int) * v2) = 0) := by
  exact ⟨(6 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp38

namespace RFSharp39
open RFScientificBase
theorem valuation_lower_bound (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((2 : Int) * v0 + (5 : Int) * v1 + (-9 : Int) * v2) ≥ 0) : ((2 : Int) * v0 + (6 : Int) * v1 + (-9 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_lower_bound
theorem valuation_equality : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v0 + (5 : Int) * v1 + (-9 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (6 : Int) * v1 + (-9 : Int) * v2) = 0) := by
  exact ⟨(9 : Int), (0 : Int), (2 : Int), by decide⟩
#print axioms valuation_equality

end RFSharp39
