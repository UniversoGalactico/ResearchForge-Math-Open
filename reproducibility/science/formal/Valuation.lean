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

namespace RFValuation0
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((2 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h4 : ((2 : Int) * v0 + (-1 : Int) * v2) ≥ 0) (h5 : ((4 : Int) * v0 + (-1 : Int) * v2) ≥ 0) (h6 : ((1 : Int) * v1 + (-6 : Int) * v2) ≥ 0) (h7 : ((-1 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation0

namespace RFValuation1
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((3 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-1 : Int) * v1) < 0) := by
  exact ⟨(2 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation1

namespace RFValuation2
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (-7 : Int) * v2) ≥ 0) ∧ (((-3 : Int) * v2) < 0) := by
  exact ⟨(7 : Int), (6 : Int), (4 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation2

namespace RFValuation3
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((4 : Int) * v0 + (-6 : Int) * v1) ≥ 0) (h3 : ((1 : Int) * v0 + (-1 : Int) * v1) ≥ 0) : ((2 : Int) * v0 + (-2 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation3

namespace RFValuation4
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((1 : Int) * v0 + (-5 : Int) * v1) ≥ 0) (h3 : ((3 : Int) * v0 + (-4 : Int) * v1) ≥ 0) (h4 : ((1 : Int) * v0 + (-7 : Int) * v1) ≥ 0) : ((1 : Int) * v0 + (-6 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation4

namespace RFValuation5
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (2 : Int) * v1 + (2 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (4 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v3) < 0) := by
  exact ⟨(14 : Int), (9 : Int), (0 : Int), (8 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation5

namespace RFValuation6
open RFScientificBase
theorem valuation_implication (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((4 : Int) * v0 + (4 : Int) * v1 + (3 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h5 : ((4 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h6 : ((2 : Int) * v1 + (2 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h7 : ((3 : Int) * v1 + (-3 : Int) * v3) ≥ 0) : ((2 : Int) * v0 + (3 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation6

namespace RFValuation7
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((4 : Int) * v0 + (-1 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-6 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-3 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-4 : Int) * v1) < 0) := by
  exact ⟨(3 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation7

namespace RFValuation8
open RFScientificBase
theorem valuation_implication (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((1 : Int) * v1 + (2 : Int) * v2 + (-4 : Int) * v3) ≥ 0) (h5 : ((4 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * v3) ≥ 0) : ((1 : Int) * v0 + (4 : Int) * v1 + (2 : Int) * v2 + (-3 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation8

namespace RFValuation9
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((4 : Int) * v0 + (-7 : Int) * v1) ≥ 0) (h3 : ((2 : Int) * v0 + (-2 : Int) * v1) ≥ 0) : ((4 : Int) * v0 + (-7 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation9

namespace RFValuation10
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h4 : ((2 : Int) * v0 + (3 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h5 : ((-1 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation10

namespace RFValuation11
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (2 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (-6 : Int) * v2) < 0) := by
  exact ⟨(10 : Int), (15 : Int), (8 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation11

namespace RFValuation12
open RFScientificBase
theorem valuation_implication (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (1 : Int) * v1 + (-6 : Int) * v2) ≥ 0) (h4 : ((1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) : ((2 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation12

namespace RFValuation13
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((4 : Int) * v0 + (-6 : Int) * v1) ≥ 0) (h3 : ((2 : Int) * v0 + (-4 : Int) * v1) ≥ 0) : ((2 : Int) * v0 + (-4 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation13

namespace RFValuation14
open RFScientificBase
theorem valuation_vacuous (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((3 : Int) * v0 + (-3 : Int) * v1) ≥ 0) (h3 : ((4 : Int) * v0 + (-7 : Int) * v1) ≥ 0) (h4 : ((-6 : Int) * v1) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation14

namespace RFValuation15
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (2 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (4 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v2 + (-5 : Int) * v3) < 0) := by
  exact ⟨(4 : Int), (13 : Int), (0 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation15

namespace RFValuation16
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v1 + (-7 : Int) * v2) < 0) := by
  exact ⟨(0 : Int), (3 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation16

namespace RFValuation17
open RFScientificBase
theorem valuation_implication (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((2 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h4 : ((4 : Int) * v0 + (2 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h5 : ((1 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v2) ≥ 0) : ((4 : Int) * v0 + (2 : Int) * v1 + (-1 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation17

namespace RFValuation18
open RFScientificBase
theorem valuation_vacuous (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((-4 : Int) * v1) ≥ 0) (h3 : ((3 : Int) * v0 + (-7 : Int) * v1) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation18

namespace RFValuation19
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((1 : Int) * v0 + (4 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (-9 : Int) * v2) < 0) := by
  exact ⟨(28 : Int), (4 : Int), (11 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation19

namespace RFValuation20
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h4 : ((-1 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation20

namespace RFValuation21
open RFScientificBase
theorem valuation_implication (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((2 : Int) * v0 + (2 : Int) * v1 + (-7 : Int) * v2) ≥ 0) (h4 : ((1 : Int) * v0 + (-5 : Int) * v2) ≥ 0) (h5 : ((3 : Int) * v0 + (4 : Int) * v1 + (-2 : Int) * v2) ≥ 0) (h6 : ((2 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v2) ≥ 0) : ((1 : Int) * v0 + (3 : Int) * v1 + (-3 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation21

namespace RFValuation22
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v1 + (3 : Int) * v2 + (-2 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (1 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-4 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (4 : Int) * v1 + (-5 : Int) * v3) ≥ 0) ∧ (((-8 : Int) * v3) < 0) := by
  exact ⟨(0 : Int), (20 : Int), (1 : Int), (16 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation22

namespace RFValuation23
open RFScientificBase
theorem valuation_vacuous (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((-6 : Int) * v1) ≥ 0) (h3 : ((3 : Int) * v0 + (-6 : Int) * v1) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation23

namespace RFValuation24
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v2 + (-1 : Int) * v3) < 0) := by
  exact ⟨(0 : Int), (5 : Int), (0 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation24

namespace RFValuation25
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((1 : Int) * v0 + (-2 : Int) * v1) ≥ 0) (h3 : ((2 : Int) * v0 + (-7 : Int) * v1) ≥ 0) : ((4 : Int) * v0 + (-3 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation25

namespace RFValuation26
open RFScientificBase
theorem valuation_implication (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (1 : Int) * v1 + (-7 : Int) * v2) ≥ 0) (h4 : ((3 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h5 : ((3 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h6 : ((4 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) : ((2 : Int) * v0 + (4 : Int) * v1 + (-3 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation26

namespace RFValuation27
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((4 : Int) * v0 + (4 : Int) * v1 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) < 0) := by
  exact ⟨(0 : Int), (5 : Int), (0 : Int), (4 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation27

namespace RFValuation28
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((3 : Int) * v0 + (-1 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((-9 : Int) * v1) < 0) := by
  exact ⟨(5 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation28

namespace RFValuation29
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v1 + (-6 : Int) * v2) < 0) := by
  exact ⟨(0 : Int), (5 : Int), (4 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation29

namespace RFValuation30
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((-7 : Int) * v2) ≥ 0) (h4 : ((-1 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation30

namespace RFValuation31
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((4 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h4 : ((1 : Int) * v0 + (4 : Int) * v1 + (-5 : Int) * v2) ≥ 0) (h5 : ((2 : Int) * v1 + (-7 : Int) * v2) ≥ 0) (h6 : ((-6 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation31

namespace RFValuation32
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((1 : Int) * v0 + (-7 : Int) * v1) ≥ 0) : ((2 : Int) * v0 + (-9 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation32

namespace RFValuation33
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (-1 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v1 + (-8 : Int) * v2) < 0) := by
  exact ⟨(3 : Int), (28 : Int), (12 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation33

namespace RFValuation34
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-8 : Int) * v3) < 0) := by
  exact ⟨(7 : Int), (0 : Int), (0 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation34

namespace RFValuation35
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((1 : Int) * v0 + (1 : Int) * v1 + (4 : Int) * v2 + (-4 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v1 + (-9 : Int) * v3) < 0) := by
  exact ⟨(2 : Int), (2 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation35

namespace RFValuation36
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (-3 : Int) * v2) < 0) := by
  exact ⟨(2 : Int), (1 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation36

namespace RFValuation37
open RFScientificBase
theorem valuation_implication (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((2 : Int) * v0 + (2 : Int) * v1 + (-4 : Int) * v2) ≥ 0) (h4 : ((1 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v2) ≥ 0) (h5 : ((1 : Int) * v0 + (1 : Int) * v1 + (-7 : Int) * v2) ≥ 0) (h6 : ((2 : Int) * v0 + (3 : Int) * v1 + (-3 : Int) * v2) ≥ 0) : ((4 : Int) * v0 + (3 : Int) * v1 + (-4 : Int) * v2) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation37

namespace RFValuation38
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v1 + (-2 : Int) * v2) < 0) := by
  exact ⟨(1 : Int), (1 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation38

namespace RFValuation39
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v1 + (4 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v2 + (-2 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (4 : Int) * v1 + (1 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (4 : Int) * v2 + (-6 : Int) * v3) < 0) := by
  exact ⟨(2 : Int), (3 : Int), (1 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation39

namespace RFValuation40
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((3 : Int) * v0 + (4 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h4 : ((-1 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation40

namespace RFValuation41
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (-9 : Int) * v2) < 0) := by
  exact ⟨(4 : Int), (3 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation41

namespace RFValuation42
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (1 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v3) < 0) := by
  exact ⟨(10 : Int), (5 : Int), (0 : Int), (6 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation42

namespace RFValuation43
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((-2 : Int) * v2) < 0) := by
  exact ⟨(0 : Int), (1 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation43

namespace RFValuation44
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((3 : Int) * v0 + (-6 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-4 : Int) * v1) ≥ 0) ∧ (((3 : Int) * v0 + (-3 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-4 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-7 : Int) * v1) < 0) := by
  exact ⟨(6 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation44

namespace RFValuation45
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (2 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (4 : Int) * v2 + (-2 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * v3) < 0) := by
  exact ⟨(1 : Int), (0 : Int), (10 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation45

namespace RFValuation46
open RFScientificBase
theorem valuation_vacuous (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((-1 : Int) * v1) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation46

namespace RFValuation47
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((1 : Int) * v1 + (1 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v1 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (3 : Int) * v1 + (3 : Int) * v2 + (-9 : Int) * v3) < 0) := by
  exact ⟨(5 : Int), (0 : Int), (1 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation47

namespace RFValuation48
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (-2 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v2) < 0) := by
  exact ⟨(5 : Int), (2 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation48

namespace RFValuation49
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((3 : Int) * v0 + (-3 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (1 : Int) * v1 + (-9 : Int) * v2) < 0) := by
  exact ⟨(1 : Int), (4 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation49

namespace RFValuation50
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((1 : Int) * v0 + (4 : Int) * v1 + (1 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h5 : ((1 : Int) * v2 + (-2 : Int) * v3) ≥ 0) (h6 : ((1 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h7 : ((3 : Int) * v0 + (1 : Int) * v1 + (2 : Int) * v2 + (-5 : Int) * v3) ≥ 0) (h8 : ((-1 : Int) * v3) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation50

namespace RFValuation51
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((3 : Int) * v0 + (-2 : Int) * v1) ≥ 0) : ((4 : Int) * v0 + (-2 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation51

namespace RFValuation52
open RFScientificBase
theorem valuation_implication (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((3 : Int) * v0 + (2 : Int) * v1 + (4 : Int) * v2 + (-5 : Int) * v3) ≥ 0) (h5 : ((4 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h6 : ((3 : Int) * v0 + (1 : Int) * v1 + (2 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h7 : ((2 : Int) * v0 + (3 : Int) * v1 + (3 : Int) * v2 + (-4 : Int) * v3) ≥ 0) : ((3 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-1 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation52

namespace RFValuation53
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (-1 : Int) * v2) < 0) := by
  exact ⟨(0 : Int), (5 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation53

namespace RFValuation54
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (3 : Int) * v2 + (-1 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (2 : Int) * v1 + (3 : Int) * v2 + (-4 : Int) * v3) < 0) := by
  exact ⟨(3 : Int), (0 : Int), (0 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation54

namespace RFValuation55
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((3 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-1 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-1 : Int) * v1) ≥ 0) ∧ (((4 : Int) * v0 + (-8 : Int) * v1) < 0) := by
  exact ⟨(7 : Int), (4 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation55

namespace RFValuation56
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((3 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-8 : Int) * v1) < 0) := by
  exact ⟨(7 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation56

namespace RFValuation57
open RFScientificBase
theorem valuation_implication (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((1 : Int) * v0 + (4 : Int) * v1 + (2 : Int) * v2 + (-2 : Int) * v3) ≥ 0) (h5 : ((3 : Int) * v0 + (1 : Int) * v2 + (-6 : Int) * v3) ≥ 0) (h6 : ((3 : Int) * v0 + (-5 : Int) * v3) ≥ 0) (h7 : ((3 : Int) * v0 + (3 : Int) * v2 + (-3 : Int) * v3) ≥ 0) : ((2 : Int) * v0 + (3 : Int) * v2 + (-3 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation57

namespace RFValuation58
open RFScientificBase
theorem valuation_implication (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((4 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h5 : ((1 : Int) * v0 + (1 : Int) * v1 + (-5 : Int) * v3) ≥ 0) (h6 : ((2 : Int) * v0 + (2 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h7 : ((2 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2 + (-5 : Int) * v3) ≥ 0) : ((4 : Int) * v0 + (1 : Int) * v1 + (3 : Int) * v2 + (-9 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation58

namespace RFValuation59
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((3 : Int) * v0 + (2 : Int) * v1 + (2 : Int) * v2 + (-4 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v2 + (-2 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (2 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-7 : Int) * v3) < 0) := by
  exact ⟨(5 : Int), (0 : Int), (3 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation59

namespace RFValuation60
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((1 : Int) * v0 + (4 : Int) * v1 + (-3 : Int) * v2) ≥ 0) (h4 : ((-1 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation60

namespace RFValuation61
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((3 : Int) * v0 + (-2 : Int) * v1) ≥ 0) (h3 : ((2 : Int) * v0 + (-2 : Int) * v1) ≥ 0) (h4 : ((1 : Int) * v0 + (-7 : Int) * v1) ≥ 0) : ((3 : Int) * v0 + (-9 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation61

namespace RFValuation62
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((2 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-1 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-9 : Int) * v1) < 0) := by
  exact ⟨(8 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation62

namespace RFValuation63
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (2 : Int) * v2 + (-6 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (2 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * v3) < 0) := by
  exact ⟨(1 : Int), (0 : Int), (5 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation63

namespace RFValuation64
open RFScientificBase
theorem valuation_implication (v0 v1 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 1) (h2 : ((1 : Int) * v0 + (-2 : Int) * v1) ≥ 0) : ((2 : Int) * v0 + (-4 : Int) * v1) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation64

namespace RFValuation65
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((-3 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation65

namespace RFValuation66
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((4 : Int) * v0 + (-5 : Int) * v1) ≥ 0) ∧ (((2 : Int) * v0 + (-3 : Int) * v1) ≥ 0) ∧ (((3 : Int) * v0 + (-6 : Int) * v1) < 0) := by
  exact ⟨(5 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation66

namespace RFValuation67
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((1 : Int) * v0 + (4 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (-4 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (-9 : Int) * v2) < 0) := by
  exact ⟨(4 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation67

namespace RFValuation68
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (-7 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (3 : Int) * v1 + (4 : Int) * v2 + (-3 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (3 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-3 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (3 : Int) * v1 + (-9 : Int) * v3) < 0) := by
  exact ⟨(0 : Int), (8 : Int), (7 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation68

namespace RFValuation69
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((4 : Int) * v0 + (3 : Int) * v1 + (-2 : Int) * v3) ≥ 0) ∧ (((4 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((2 : Int) * v0 + (4 : Int) * v1 + (-1 : Int) * v3) ≥ 0) ∧ (((3 : Int) * v0 + (4 : Int) * v2 + (-5 : Int) * v3) < 0) := by
  exact ⟨(4 : Int), (13 : Int), (0 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation69

namespace RFValuation70
open RFScientificBase
theorem valuation_vacuous (v0 v1 v2 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 1) (h3 : ((1 : Int) * v0 + (-2 : Int) * v2) ≥ 0) (h4 : ((1 : Int) * v1 + (-6 : Int) * v2) ≥ 0) (h5 : ((3 : Int) * v0 + (1 : Int) * v1 + (-7 : Int) * v2) ≥ 0) (h6 : ((1 : Int) * v0 + (1 : Int) * v1 + (-4 : Int) * v2) ≥ 0) (h7 : ((-1 : Int) * v2) ≥ 0) : False := by
  omega
#print axioms valuation_vacuous

end RFValuation70

namespace RFValuation71
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * v2) ≥ 0) ∧ (((4 : Int) * v0 + (-6 : Int) * v2) < 0) := by
  exact ⟨(5 : Int), (3 : Int), (4 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation71

namespace RFValuation72
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((4 : Int) * v0 + (-2 : Int) * v1) ≥ 0) ∧ (((3 : Int) * v0 + (-5 : Int) * v1) < 0) := by
  exact ⟨(4 : Int), (3 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation72

namespace RFValuation73
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (-3 : Int) * v2) < 0) := by
  exact ⟨(8 : Int), (7 : Int), (4 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation73

namespace RFValuation74
open RFScientificBase
theorem valuation_implication (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((2 : Int) * v0 + (4 : Int) * v1 + (-6 : Int) * v3) ≥ 0) (h5 : ((4 : Int) * v0 + (1 : Int) * v1 + (1 : Int) * v2 + (-3 : Int) * v3) ≥ 0) (h6 : ((1 : Int) * v1 + (-7 : Int) * v3) ≥ 0) : ((1 : Int) * v1 + (-6 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation74

namespace RFValuation75
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 : Int), (v0 ≥ 0) ∧ (v1 ≥ 1) ∧ (((3 : Int) * v0 + (-4 : Int) * v1) ≥ 0) ∧ (((3 : Int) * v0 + (-6 : Int) * v1) ≥ 0) ∧ (((1 : Int) * v0 + (-3 : Int) * v1) < 0) := by
  exact ⟨(2 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation75

namespace RFValuation76
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((4 : Int) * v0 + (4 : Int) * v1 + (3 : Int) * v2 + (-5 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (2 : Int) * v1 + (1 : Int) * v2 + (-7 : Int) * v3) < 0) := by
  exact ⟨(0 : Int), (3 : Int), (0 : Int), (1 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation76

namespace RFValuation77
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 1) ∧ (((4 : Int) * v0 + (4 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((2 : Int) * v0 + (3 : Int) * v1 + (-7 : Int) * v2) ≥ 0) ∧ (((1 : Int) * v0 + (3 : Int) * v1 + (-6 : Int) * v2) ≥ 0) ∧ (((3 : Int) * v0 + (-2 : Int) * v2) < 0) := by
  exact ⟨(3 : Int), (19 : Int), (9 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation77

namespace RFValuation78
open RFScientificBase
theorem valuation_counterexample : ∃ (v0 v1 v2 v3 : Int), (v0 ≥ 0) ∧ (v1 ≥ 0) ∧ (v2 ≥ 0) ∧ (v3 ≥ 1) ∧ (((2 : Int) * v2 + (-7 : Int) * v3) ≥ 0) ∧ (((1 : Int) * v0 + (3 : Int) * v1 + (-1 : Int) * v3) < 0) := by
  exact ⟨(0 : Int), (0 : Int), (7 : Int), (2 : Int), by decide⟩
#print axioms valuation_counterexample

end RFValuation78

namespace RFValuation79
open RFScientificBase
theorem valuation_implication (v0 v1 v2 v3 : Int) (h0 : v0 ≥ 0) (h1 : v1 ≥ 0) (h2 : v2 ≥ 0) (h3 : v3 ≥ 1) (h4 : ((2 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h5 : ((4 : Int) * v2 + (-7 : Int) * v3) ≥ 0) (h6 : ((2 : Int) * v0 + (3 : Int) * v1 + (3 : Int) * v2 + (-6 : Int) * v3) ≥ 0) : ((1 : Int) * v0 + (4 : Int) * v1 + (3 : Int) * v2 + (-3 : Int) * v3) ≥ 0 := by
  omega
#print axioms valuation_implication

end RFValuation79
