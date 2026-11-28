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

namespace RFCRT0
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 * v1) % (8 : Int) ≠ (2 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT0

namespace RFCRT1
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (3 : Int) = (1 : Int)) (h1 : v1 % (3 : Int) = (2 : Int)) : (v0 + v1) % (3 : Int) ≠ (2 : Int) := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 3).toNat
  have hu1 : (u1 : Int) = v1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have he1 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he2 : (v0 + v1) % 3 = ((u0 : Int) + (u1 : Int)) % 3 := mod_sum _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % (3 : Int) = (1 : Int)) → ((u1 : Int) % (3 : Int) = (2 : Int)) → (((u0 : Int) + (u1 : Int)) % (3 : Int) ≠ (2 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (1 : Int)) ∧ (v1 % (3 : Int) = (2 : Int)) := by
  exact ⟨(1 : Int), (-1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT1

namespace RFCRT2
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (5 : Int)) ∧ (v1 % (8 : Int) = (5 : Int)) ∧ ((v0 * v1) % (8 : Int) ≠ (6 : Int)) := by
  exact ⟨(-3 : Int), (-3 : Int), by decide⟩
#print axioms counterexample

end RFCRT2

namespace RFCRT3
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (7 : Int) = (5 : Int)) (h1 : v1 % (7 : Int) = (0 : Int)) : (v0 * v1) % (7 : Int) ≠ (1 : Int) := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : (v0 * v1) % 7 = ((u0 : Int) * (u1 : Int)) % 7 := mod_prod _ _ _ _ _ hr0_7 hr1_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (5 : Int)) → ((u1 : Int) % (7 : Int) = (0 : Int)) → (((u0 : Int) * (u1 : Int)) % (7 : Int) ≠ (1 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (5 : Int)) ∧ (v1 % (7 : Int) = (0 : Int)) := by
  exact ⟨(-2 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT3

namespace RFCRT4
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (4 : Int) = (1 : Int)) (h1 : v1 % (4 : Int) = (1 : Int)) : (v0 - v1) % (4 : Int) ≠ (3 : Int) := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 4).toNat
  have hu1 : (u1 : Int) = v1 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he2 : (v0 - v1) % 4 = ((u0 : Int) - (u1 : Int)) % 4 := mod_diff _ _ _ _ _ hr0_4 hr1_4
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % (4 : Int) = (1 : Int)) → ((u1 : Int) % (4 : Int) = (1 : Int)) → (((u0 : Int) - (u1 : Int)) % (4 : Int) ≠ (3 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (1 : Int)) ∧ (v1 % (4 : Int) = (1 : Int)) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT4

namespace RFCRT5
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (2 : Int) = (0 : Int)) (h1 : v1 % (2 : Int) = (0 : Int)) (h2 : v0 % (2 : Int) = (1 : Int)) : False := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 2).toNat
  have hu1 : (u1 : Int) = v1 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he2 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % (2 : Int) = (0 : Int)) → ((u1 : Int) % (2 : Int) = (0 : Int)) → ((u0 : Int) % (2 : Int) = (1 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT5

namespace RFCRT6
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (5 : Int) = (1 : Int)) (h1 : v1 % (5 : Int) = (2 : Int)) : (v0 - v1) % (5 : Int) ≠ (1 : Int) := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : (v0 - v1) % 5 = ((u0 : Int) - (u1 : Int)) % 5 := mod_diff _ _ _ _ _ hr0_5 hr1_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (1 : Int)) → ((u1 : Int) % (5 : Int) = (2 : Int)) → (((u0 : Int) - (u1 : Int)) % (5 : Int) ≠ (1 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (1 : Int)) ∧ (v1 % (5 : Int) = (2 : Int)) := by
  exact ⟨(1 : Int), (2 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT6

namespace RFCRT7
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 - v1) % (6 : Int) ≠ (2 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT7

namespace RFCRT8
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (2 : Int)) ∧ (v1 % (3 : Int) = (2 : Int)) ∧ ((v0 + v1) % (3 : Int) ≠ (2 : Int)) := by
  exact ⟨(-1 : Int), (-1 : Int), by decide⟩
#print axioms counterexample

end RFCRT8

namespace RFCRT9
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (6 : Int) = (0 : Int)) (h1 : v1 % (6 : Int) = (3 : Int)) : (v0 - v1) % (6 : Int) ≠ (4 : Int) := by
  let u0 := (v0 % 6).toNat
  have hu0 : (u0 : Int) = v0 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 6).toNat
  have hu1 : (u1 : Int) = v1 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_6 : v0 % 6 = (u0 : Int) % 6 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have hr1_6 : v1 % 6 = (u1 : Int) % 6 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have he0 : v0 % 6 = (u0 : Int) % 6 := hr0_6
  have he1 : v1 % 6 = (u1 : Int) % 6 := hr1_6
  have he2 : (v0 - v1) % 6 = ((u0 : Int) - (u1 : Int)) % 6 := mod_diff _ _ _ _ _ hr0_6 hr1_6
  have hc : (List.range 6).all (fun u0 => (List.range 6).all (fun u1 => decide (((u0 : Int) % (6 : Int) = (0 : Int)) → ((u1 : Int) % (6 : Int) = (3 : Int)) → (((u0 : Int) - (u1 : Int)) % (6 : Int) ≠ (4 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (0 : Int)) ∧ (v1 % (6 : Int) = (3 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT9

namespace RFCRT10
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (7 : Int) = (4 : Int)) (h1 : v1 % (7 : Int) = (1 : Int)) (h2 : v0 % (7 : Int) = (5 : Int)) : False := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (4 : Int)) → ((u1 : Int) % (7 : Int) = (1 : Int)) → ((u0 : Int) % (7 : Int) = (5 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT10

namespace RFCRT11
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (2 : Int)) ∧ (v1 % (6 : Int) = (3 : Int)) ∧ ((v0 * v1) % (6 : Int) ≠ (1 : Int)) := by
  exact ⟨(2 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT11

namespace RFCRT12
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (7 : Int) = (2 : Int)) (h1 : v1 % (7 : Int) = (6 : Int)) : (v0 * v1) % (7 : Int) ≠ (1 : Int) := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : (v0 * v1) % 7 = ((u0 : Int) * (u1 : Int)) % 7 := mod_prod _ _ _ _ _ hr0_7 hr1_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (2 : Int)) → ((u1 : Int) % (7 : Int) = (6 : Int)) → (((u0 : Int) * (u1 : Int)) % (7 : Int) ≠ (1 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (2 : Int)) ∧ (v1 % (7 : Int) = (6 : Int)) := by
  exact ⟨(2 : Int), (-1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT12

namespace RFCRT13
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (6 : Int) = (0 : Int)) (h1 : v1 % (6 : Int) = (3 : Int)) : (v0 + v1) % (6 : Int) = (3 : Int) := by
  let u0 := (v0 % 6).toNat
  have hu0 : (u0 : Int) = v0 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 6).toNat
  have hu1 : (u1 : Int) = v1 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_6 : v0 % 6 = (u0 : Int) % 6 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have hr1_6 : v1 % 6 = (u1 : Int) % 6 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have he0 : v0 % 6 = (u0 : Int) % 6 := hr0_6
  have he1 : v1 % 6 = (u1 : Int) % 6 := hr1_6
  have he2 : (v0 + v1) % 6 = ((u0 : Int) + (u1 : Int)) % 6 := mod_sum _ _ _ _ _ hr0_6 hr1_6
  have hc : (List.range 6).all (fun u0 => (List.range 6).all (fun u1 => decide (((u0 : Int) % (6 : Int) = (0 : Int)) → ((u1 : Int) % (6 : Int) = (3 : Int)) → (((u0 : Int) + (u1 : Int)) % (6 : Int) = (3 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (0 : Int)) ∧ (v1 % (6 : Int) = (3 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT13

namespace RFCRT14
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 * v1) % (4 : Int) = (1 : Int)) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT14

namespace RFCRT15
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (2 : Int) = (0 : Int)) (h1 : v1 % (2 : Int) = (0 : Int)) (h2 : v0 % (2 : Int) = (1 : Int)) : False := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 2).toNat
  have hu1 : (u1 : Int) = v1 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he2 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % (2 : Int) = (0 : Int)) → ((u1 : Int) % (2 : Int) = (0 : Int)) → ((u0 : Int) % (2 : Int) = (1 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT15

namespace RFCRT16
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (6 : Int) = (0 : Int)) (h1 : v1 % (6 : Int) = (2 : Int)) : (v0 + v1) % (6 : Int) = (2 : Int) := by
  let u0 := (v0 % 6).toNat
  have hu0 : (u0 : Int) = v0 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 6).toNat
  have hu1 : (u1 : Int) = v1 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_6 : v0 % 6 = (u0 : Int) % 6 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have hr1_6 : v1 % 6 = (u1 : Int) % 6 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have he0 : v0 % 6 = (u0 : Int) % 6 := hr0_6
  have he1 : v1 % 6 = (u1 : Int) % 6 := hr1_6
  have he2 : (v0 + v1) % 6 = ((u0 : Int) + (u1 : Int)) % 6 := mod_sum _ _ _ _ _ hr0_6 hr1_6
  have hc : (List.range 6).all (fun u0 => (List.range 6).all (fun u1 => decide (((u0 : Int) % (6 : Int) = (0 : Int)) → ((u1 : Int) % (6 : Int) = (2 : Int)) → (((u0 : Int) + (u1 : Int)) % (6 : Int) = (2 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (0 : Int)) ∧ (v1 % (6 : Int) = (2 : Int)) := by
  exact ⟨(0 : Int), (2 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT16

namespace RFCRT17
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (3 : Int)) ∧ (v1 % (6 : Int) = (1 : Int)) ∧ ((v0 * v1) % (6 : Int) ≠ (4 : Int)) := by
  exact ⟨(3 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT17

namespace RFCRT18
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (1 : Int)) ∧ (v1 % (3 : Int) = (1 : Int)) ∧ ((v0 - v1) % (3 : Int) = (0 : Int)) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT18

namespace RFCRT19
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (0 : Int)) ∧ (v1 % (4 : Int) = (0 : Int)) ∧ ((v0 - v1) % (4 : Int) ≠ (3 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT19

namespace RFCRT20
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (8 : Int) = (2 : Int)) (h1 : v1 % (8 : Int) = (0 : Int)) (h2 : v0 % (8 : Int) = (3 : Int)) : False := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 8).toNat
  have hu1 : (u1 : Int) = v1 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he2 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % (8 : Int) = (2 : Int)) → ((u1 : Int) % (8 : Int) = (0 : Int)) → ((u0 : Int) % (8 : Int) = (3 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT20

namespace RFCRT21
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 + v1) % (3 : Int) = (1 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT21

namespace RFCRT22
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (8 : Int) = (4 : Int)) (h1 : v1 % (8 : Int) = (2 : Int)) : (v0 - v1) % (8 : Int) ≠ (7 : Int) := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 8).toNat
  have hu1 : (u1 : Int) = v1 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he2 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % (8 : Int) = (4 : Int)) → ((u1 : Int) % (8 : Int) = (2 : Int)) → (((u0 : Int) - (u1 : Int)) % (8 : Int) ≠ (7 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (4 : Int)) ∧ (v1 % (8 : Int) = (2 : Int)) := by
  exact ⟨(4 : Int), (2 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT22

namespace RFCRT23
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (7 : Int) = (6 : Int)) (h1 : v1 % (7 : Int) = (5 : Int)) : (v0 * v1) % (7 : Int) ≠ (3 : Int) := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : (v0 * v1) % 7 = ((u0 : Int) * (u1 : Int)) % 7 := mod_prod _ _ _ _ _ hr0_7 hr1_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (6 : Int)) → ((u1 : Int) % (7 : Int) = (5 : Int)) → (((u0 : Int) * (u1 : Int)) % (7 : Int) ≠ (3 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (6 : Int)) ∧ (v1 % (7 : Int) = (5 : Int)) := by
  exact ⟨(-1 : Int), (-2 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT23

namespace RFCRT24
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (2 : Int) = (1 : Int)) ∧ (v1 % (2 : Int) = (1 : Int)) ∧ ((v0 * v1) % (2 : Int) ≠ (0 : Int)) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT24

namespace RFCRT25
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (5 : Int) = (0 : Int)) (h1 : v1 % (5 : Int) = (3 : Int)) (h2 : v0 % (5 : Int) = (1 : Int)) : False := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (0 : Int)) → ((u1 : Int) % (5 : Int) = (3 : Int)) → ((u0 : Int) % (5 : Int) = (1 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT25

namespace RFCRT26
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (4 : Int) = (3 : Int)) (h1 : v1 % (4 : Int) = (3 : Int)) : (v0 - v1) % (4 : Int) ≠ (3 : Int) := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 4).toNat
  have hu1 : (u1 : Int) = v1 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he2 : (v0 - v1) % 4 = ((u0 : Int) - (u1 : Int)) % 4 := mod_diff _ _ _ _ _ hr0_4 hr1_4
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % (4 : Int) = (3 : Int)) → ((u1 : Int) % (4 : Int) = (3 : Int)) → (((u0 : Int) - (u1 : Int)) % (4 : Int) ≠ (3 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (3 : Int)) ∧ (v1 % (4 : Int) = (3 : Int)) := by
  exact ⟨(-1 : Int), (-1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT26

namespace RFCRT27
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (2 : Int)) ∧ (v1 % (3 : Int) = (1 : Int)) ∧ ((v0 * v1) % (3 : Int) ≠ (0 : Int)) := by
  exact ⟨(-1 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT27

namespace RFCRT28
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 + v1) % (7 : Int) = (0 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT28

namespace RFCRT29
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (0 : Int)) ∧ (v1 % (7 : Int) = (1 : Int)) ∧ ((v0 * v1) % (7 : Int) ≠ (2 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT29

namespace RFCRT30
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (6 : Int) = (4 : Int)) (h1 : v1 % (6 : Int) = (2 : Int)) (h2 : v0 % (6 : Int) = (5 : Int)) : False := by
  let u0 := (v0 % 6).toNat
  have hu0 : (u0 : Int) = v0 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 6).toNat
  have hu1 : (u1 : Int) = v1 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_6 : v0 % 6 = (u0 : Int) % 6 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have hr1_6 : v1 % 6 = (u1 : Int) % 6 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have he0 : v0 % 6 = (u0 : Int) % 6 := hr0_6
  have he1 : v1 % 6 = (u1 : Int) % 6 := hr1_6
  have he2 : v0 % 6 = (u0 : Int) % 6 := hr0_6
  have hc : (List.range 6).all (fun u0 => (List.range 6).all (fun u1 => decide (((u0 : Int) % (6 : Int) = (4 : Int)) → ((u1 : Int) % (6 : Int) = (2 : Int)) → ((u0 : Int) % (6 : Int) = (5 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT30

namespace RFCRT31
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (2 : Int)) ∧ (v1 % (6 : Int) = (3 : Int)) ∧ ((v0 + v1) % (6 : Int) ≠ (4 : Int)) := by
  exact ⟨(2 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT31

namespace RFCRT32
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (3 : Int)) ∧ (v1 % (6 : Int) = (2 : Int)) ∧ ((v0 - v1) % (6 : Int) ≠ (3 : Int)) := by
  exact ⟨(3 : Int), (2 : Int), by decide⟩
#print axioms counterexample

end RFCRT32

namespace RFCRT33
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (4 : Int) = (3 : Int)) (h1 : v1 % (4 : Int) = (0 : Int)) : (v0 + v1) % (4 : Int) ≠ (0 : Int) := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 4).toNat
  have hu1 : (u1 : Int) = v1 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he2 : (v0 + v1) % 4 = ((u0 : Int) + (u1 : Int)) % 4 := mod_sum _ _ _ _ _ hr0_4 hr1_4
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % (4 : Int) = (3 : Int)) → ((u1 : Int) % (4 : Int) = (0 : Int)) → (((u0 : Int) + (u1 : Int)) % (4 : Int) ≠ (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (3 : Int)) ∧ (v1 % (4 : Int) = (0 : Int)) := by
  exact ⟨(-1 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT33

namespace RFCRT34
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (7 : Int) = (1 : Int)) (h1 : v1 % (7 : Int) = (3 : Int)) : (v0 + v1) % (7 : Int) = (4 : Int) := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : (v0 + v1) % 7 = ((u0 : Int) + (u1 : Int)) % 7 := mod_sum _ _ _ _ _ hr0_7 hr1_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (1 : Int)) → ((u1 : Int) % (7 : Int) = (3 : Int)) → (((u0 : Int) + (u1 : Int)) % (7 : Int) = (4 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (1 : Int)) ∧ (v1 % (7 : Int) = (3 : Int)) := by
  exact ⟨(1 : Int), (3 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT34

namespace RFCRT35
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 - v1) % (6 : Int) = (1 : Int)) := by
  exact ⟨(0 : Int), (-1 : Int), by decide⟩
#print axioms counterexample

end RFCRT35

namespace RFCRT36
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (0 : Int)) ∧ (v1 % (5 : Int) = (0 : Int)) ∧ ((v0 * v1) % (5 : Int) ≠ (3 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT36

namespace RFCRT37
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (0 : Int)) ∧ (v1 % (6 : Int) = (3 : Int)) ∧ ((v0 * v1) % (6 : Int) ≠ (5 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT37

namespace RFCRT38
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (0 : Int)) ∧ (v1 % (6 : Int) = (3 : Int)) ∧ ((v0 - v1) % (6 : Int) ≠ (2 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT38

namespace RFCRT39
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (6 : Int) = (5 : Int)) (h1 : v1 % (6 : Int) = (1 : Int)) : (v0 * v1) % (6 : Int) ≠ (1 : Int) := by
  let u0 := (v0 % 6).toNat
  have hu0 : (u0 : Int) = v0 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 6).toNat
  have hu1 : (u1 : Int) = v1 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_6 : v0 % 6 = (u0 : Int) % 6 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have hr1_6 : v1 % 6 = (u1 : Int) % 6 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have he0 : v0 % 6 = (u0 : Int) % 6 := hr0_6
  have he1 : v1 % 6 = (u1 : Int) % 6 := hr1_6
  have he2 : (v0 * v1) % 6 = ((u0 : Int) * (u1 : Int)) % 6 := mod_prod _ _ _ _ _ hr0_6 hr1_6
  have hc : (List.range 6).all (fun u0 => (List.range 6).all (fun u1 => decide (((u0 : Int) % (6 : Int) = (5 : Int)) → ((u1 : Int) % (6 : Int) = (1 : Int)) → (((u0 : Int) * (u1 : Int)) % (6 : Int) ≠ (1 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (5 : Int)) ∧ (v1 % (6 : Int) = (1 : Int)) := by
  exact ⟨(-1 : Int), (1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT39

namespace RFCRT40
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (3 : Int) = (1 : Int)) (h1 : v1 % (3 : Int) = (2 : Int)) (h2 : v0 % (3 : Int) = (2 : Int)) : False := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 3).toNat
  have hu1 : (u1 : Int) = v1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have he1 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he2 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % (3 : Int) = (1 : Int)) → ((u1 : Int) % (3 : Int) = (2 : Int)) → ((u0 : Int) % (3 : Int) = (2 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT40

namespace RFCRT41
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (7 : Int) = (1 : Int)) (h1 : v1 % (7 : Int) = (6 : Int)) : (v0 - v1) % (7 : Int) ≠ (5 : Int) := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : (v0 - v1) % 7 = ((u0 : Int) - (u1 : Int)) % 7 := mod_diff _ _ _ _ _ hr0_7 hr1_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (1 : Int)) → ((u1 : Int) % (7 : Int) = (6 : Int)) → (((u0 : Int) - (u1 : Int)) % (7 : Int) ≠ (5 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (1 : Int)) ∧ (v1 % (7 : Int) = (6 : Int)) := by
  exact ⟨(1 : Int), (-1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT41

namespace RFCRT42
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 + v1) % (6 : Int) ≠ (2 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT42

namespace RFCRT43
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (2 : Int) = (0 : Int)) ∧ (v1 % (2 : Int) = (1 : Int)) ∧ ((v0 - v1) % (2 : Int) ≠ (0 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT43

namespace RFCRT44
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (4 : Int) = (1 : Int)) (h1 : v1 % (4 : Int) = (3 : Int)) : (v0 - v1) % (4 : Int) ≠ (1 : Int) := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 4).toNat
  have hu1 : (u1 : Int) = v1 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he2 : (v0 - v1) % 4 = ((u0 : Int) - (u1 : Int)) % 4 := mod_diff _ _ _ _ _ hr0_4 hr1_4
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % (4 : Int) = (1 : Int)) → ((u1 : Int) % (4 : Int) = (3 : Int)) → (((u0 : Int) - (u1 : Int)) % (4 : Int) ≠ (1 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (1 : Int)) ∧ (v1 % (4 : Int) = (3 : Int)) := by
  exact ⟨(1 : Int), (-1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT44

namespace RFCRT45
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (4 : Int) = (1 : Int)) (h1 : v1 % (4 : Int) = (3 : Int)) (h2 : v0 % (4 : Int) = (2 : Int)) : False := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 4).toNat
  have hu1 : (u1 : Int) = v1 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he2 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % (4 : Int) = (1 : Int)) → ((u1 : Int) % (4 : Int) = (3 : Int)) → ((u0 : Int) % (4 : Int) = (2 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT45

namespace RFCRT46
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (4 : Int)) ∧ (v1 % (8 : Int) = (1 : Int)) ∧ ((v0 * v1) % (8 : Int) ≠ (0 : Int)) := by
  exact ⟨(4 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT46

namespace RFCRT47
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (7 : Int) = (4 : Int)) (h1 : v1 % (7 : Int) = (3 : Int)) : (v0 - v1) % (7 : Int) ≠ (0 : Int) := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : (v0 - v1) % 7 = ((u0 : Int) - (u1 : Int)) % 7 := mod_diff _ _ _ _ _ hr0_7 hr1_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (4 : Int)) → ((u1 : Int) % (7 : Int) = (3 : Int)) → (((u0 : Int) - (u1 : Int)) % (7 : Int) ≠ (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (4 : Int)) ∧ (v1 % (7 : Int) = (3 : Int)) := by
  exact ⟨(-3 : Int), (3 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT47

namespace RFCRT48
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (2 : Int)) ∧ (v1 % (4 : Int) = (2 : Int)) ∧ ((v0 * v1) % (4 : Int) = (0 : Int)) := by
  exact ⟨(2 : Int), (2 : Int), by decide⟩
#print axioms counterexample

end RFCRT48

namespace RFCRT49
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 + v1) % (6 : Int) = (4 : Int)) := by
  exact ⟨(0 : Int), (-2 : Int), by decide⟩
#print axioms counterexample

end RFCRT49

namespace RFCRT50
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (7 : Int) = (2 : Int)) (h1 : v1 % (7 : Int) = (1 : Int)) (h2 : v0 % (7 : Int) = (3 : Int)) : False := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (2 : Int)) → ((u1 : Int) % (7 : Int) = (1 : Int)) → ((u0 : Int) % (7 : Int) = (3 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT50

namespace RFCRT51
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (3 : Int) = (2 : Int)) (h1 : v1 % (3 : Int) = (0 : Int)) : (v0 + v1) % (3 : Int) = (2 : Int) := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 3).toNat
  have hu1 : (u1 : Int) = v1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have he1 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he2 : (v0 + v1) % 3 = ((u0 : Int) + (u1 : Int)) % 3 := mod_sum _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % (3 : Int) = (2 : Int)) → ((u1 : Int) % (3 : Int) = (0 : Int)) → (((u0 : Int) + (u1 : Int)) % (3 : Int) = (2 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (2 : Int)) ∧ (v1 % (3 : Int) = (0 : Int)) := by
  exact ⟨(-1 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT51

namespace RFCRT52
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (8 : Int) = (1 : Int)) (h1 : v1 % (8 : Int) = (7 : Int)) : (v0 + v1) % (8 : Int) = (0 : Int) := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 8).toNat
  have hu1 : (u1 : Int) = v1 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he2 : (v0 + v1) % 8 = ((u0 : Int) + (u1 : Int)) % 8 := mod_sum _ _ _ _ _ hr0_8 hr1_8
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % (8 : Int) = (1 : Int)) → ((u1 : Int) % (8 : Int) = (7 : Int)) → (((u0 : Int) + (u1 : Int)) % (8 : Int) = (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (1 : Int)) ∧ (v1 % (8 : Int) = (7 : Int)) := by
  exact ⟨(1 : Int), (-1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT52

namespace RFCRT53
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (2 : Int) = (1 : Int)) (h1 : v1 % (2 : Int) = (1 : Int)) : (v0 - v1) % (2 : Int) ≠ (1 : Int) := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 2).toNat
  have hu1 : (u1 : Int) = v1 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he2 : (v0 - v1) % 2 = ((u0 : Int) - (u1 : Int)) % 2 := mod_diff _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % (2 : Int) = (1 : Int)) → ((u1 : Int) % (2 : Int) = (1 : Int)) → (((u0 : Int) - (u1 : Int)) % (2 : Int) ≠ (1 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (2 : Int) = (1 : Int)) ∧ (v1 % (2 : Int) = (1 : Int)) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT53

namespace RFCRT54
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (2 : Int)) ∧ (v1 % (6 : Int) = (5 : Int)) ∧ ((v0 * v1) % (6 : Int) ≠ (1 : Int)) := by
  exact ⟨(2 : Int), (-1 : Int), by decide⟩
#print axioms counterexample

end RFCRT54

namespace RFCRT55
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (5 : Int) = (0 : Int)) (h1 : v1 % (5 : Int) = (0 : Int)) (h2 : v0 % (5 : Int) = (1 : Int)) : False := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (0 : Int)) → ((u1 : Int) % (5 : Int) = (0 : Int)) → ((u0 : Int) % (5 : Int) = (1 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT55

namespace RFCRT56
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 * v1) % (2 : Int) ≠ (0 : Int)) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT56

namespace RFCRT57
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (1 : Int)) ∧ (v1 % (5 : Int) = (0 : Int)) ∧ ((v0 - v1) % (5 : Int) ≠ (3 : Int)) := by
  exact ⟨(1 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT57

namespace RFCRT58
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (0 : Int)) ∧ (v1 % (7 : Int) = (3 : Int)) ∧ ((v0 + v1) % (7 : Int) = (3 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT58

namespace RFCRT59
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (0 : Int)) ∧ (v1 % (3 : Int) = (1 : Int)) ∧ ((v0 + v1) % (3 : Int) ≠ (0 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT59

namespace RFCRT60
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (7 : Int) = (4 : Int)) (h1 : v1 % (7 : Int) = (2 : Int)) (h2 : v0 % (7 : Int) = (5 : Int)) : False := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (4 : Int)) → ((u1 : Int) % (7 : Int) = (2 : Int)) → ((u0 : Int) % (7 : Int) = (5 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT60

namespace RFCRT61
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (4 : Int)) ∧ (v1 % (7 : Int) = (3 : Int)) ∧ ((v0 * v1) % (7 : Int) ≠ (2 : Int)) := by
  exact ⟨(-3 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT61

namespace RFCRT62
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (5 : Int) = (2 : Int)) (h1 : v1 % (5 : Int) = (0 : Int)) : (v0 - v1) % (5 : Int) ≠ (0 : Int) := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : (v0 - v1) % 5 = ((u0 : Int) - (u1 : Int)) % 5 := mod_diff _ _ _ _ _ hr0_5 hr1_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (2 : Int)) → ((u1 : Int) % (5 : Int) = (0 : Int)) → (((u0 : Int) - (u1 : Int)) % (5 : Int) ≠ (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (2 : Int)) ∧ (v1 % (5 : Int) = (0 : Int)) := by
  exact ⟨(2 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT62

namespace RFCRT63
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 + v1) % (4 : Int) ≠ (0 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT63

namespace RFCRT64
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (5 : Int)) ∧ (v1 % (6 : Int) = (4 : Int)) ∧ ((v0 * v1) % (6 : Int) ≠ (5 : Int)) := by
  exact ⟨(-1 : Int), (-2 : Int), by decide⟩
#print axioms counterexample

end RFCRT64

namespace RFCRT65
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (5 : Int) = (4 : Int)) (h1 : v1 % (5 : Int) = (0 : Int)) (h2 : v0 % (5 : Int) = (0 : Int)) : False := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (4 : Int)) → ((u1 : Int) % (5 : Int) = (0 : Int)) → ((u0 : Int) % (5 : Int) = (0 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT65

namespace RFCRT66
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (2 : Int) = (0 : Int)) (h1 : v1 % (2 : Int) = (0 : Int)) : (v0 * v1) % (2 : Int) = (0 : Int) := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 2).toNat
  have hu1 : (u1 : Int) = v1 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % (2 : Int) = (0 : Int)) → ((u1 : Int) % (2 : Int) = (0 : Int)) → (((u0 : Int) * (u1 : Int)) % (2 : Int) = (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (2 : Int) = (0 : Int)) ∧ (v1 % (2 : Int) = (0 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT66

namespace RFCRT67
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (8 : Int) = (6 : Int)) (h1 : v1 % (8 : Int) = (5 : Int)) : (v0 + v1) % (8 : Int) ≠ (2 : Int) := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 8).toNat
  have hu1 : (u1 : Int) = v1 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he2 : (v0 + v1) % 8 = ((u0 : Int) + (u1 : Int)) % 8 := mod_sum _ _ _ _ _ hr0_8 hr1_8
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % (8 : Int) = (6 : Int)) → ((u1 : Int) % (8 : Int) = (5 : Int)) → (((u0 : Int) + (u1 : Int)) % (8 : Int) ≠ (2 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (6 : Int)) ∧ (v1 % (8 : Int) = (5 : Int)) := by
  exact ⟨(-2 : Int), (-3 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT67

namespace RFCRT68
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (3 : Int) = (0 : Int)) (h1 : v1 % (3 : Int) = (1 : Int)) : (v0 - v1) % (3 : Int) = (2 : Int) := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 3).toNat
  have hu1 : (u1 : Int) = v1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have he1 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he2 : (v0 - v1) % 3 = ((u0 : Int) - (u1 : Int)) % 3 := mod_diff _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % (3 : Int) = (0 : Int)) → ((u1 : Int) % (3 : Int) = (1 : Int)) → (((u0 : Int) - (u1 : Int)) % (3 : Int) = (2 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (0 : Int)) ∧ (v1 % (3 : Int) = (1 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT68

namespace RFCRT69
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (5 : Int)) ∧ (v1 % (8 : Int) = (4 : Int)) ∧ ((v0 + v1) % (8 : Int) ≠ (4 : Int)) := by
  exact ⟨(-3 : Int), (4 : Int), by decide⟩
#print axioms counterexample

end RFCRT69

namespace RFCRT70
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 - v1) % (3 : Int) = (0 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT70

namespace RFCRT71
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (3 : Int)) ∧ (v1 % (4 : Int) = (0 : Int)) ∧ ((v0 * v1) % (4 : Int) ≠ (2 : Int)) := by
  exact ⟨(-1 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT71

namespace RFCRT72
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (3 : Int) = (2 : Int)) (h1 : v1 % (3 : Int) = (0 : Int)) : (v0 * v1) % (3 : Int) ≠ (2 : Int) := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 3).toNat
  have hu1 : (u1 : Int) = v1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have he1 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he2 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % (3 : Int) = (2 : Int)) → ((u1 : Int) % (3 : Int) = (0 : Int)) → (((u0 : Int) * (u1 : Int)) % (3 : Int) ≠ (2 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (2 : Int)) ∧ (v1 % (3 : Int) = (0 : Int)) := by
  exact ⟨(-1 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT72

namespace RFCRT73
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (2 : Int) = (1 : Int)) (h1 : v1 % (2 : Int) = (1 : Int)) : (v0 - v1) % (2 : Int) = (0 : Int) := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 2).toNat
  have hu1 : (u1 : Int) = v1 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he2 : (v0 - v1) % 2 = ((u0 : Int) - (u1 : Int)) % 2 := mod_diff _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % (2 : Int) = (1 : Int)) → ((u1 : Int) % (2 : Int) = (1 : Int)) → (((u0 : Int) - (u1 : Int)) % (2 : Int) = (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (2 : Int) = (1 : Int)) ∧ (v1 % (2 : Int) = (1 : Int)) := by
  exact ⟨(1 : Int), (1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT73

namespace RFCRT74
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (2 : Int)) ∧ (v1 % (4 : Int) = (3 : Int)) ∧ ((v0 + v1) % (4 : Int) ≠ (0 : Int)) := by
  exact ⟨(2 : Int), (-1 : Int), by decide⟩
#print axioms counterexample

end RFCRT74

namespace RFCRT75
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (3 : Int) = (1 : Int)) (h1 : v1 % (3 : Int) = (2 : Int)) (h2 : v0 % (3 : Int) = (2 : Int)) : False := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 3).toNat
  have hu1 : (u1 : Int) = v1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have he1 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he2 : v0 % 3 = (u0 : Int) % 3 := hr0_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % (3 : Int) = (1 : Int)) → ((u1 : Int) % (3 : Int) = (2 : Int)) → ((u0 : Int) % (3 : Int) = (2 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT75

namespace RFCRT76
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (1 : Int)) ∧ (v1 % (3 : Int) = (2 : Int)) ∧ ((v0 - v1) % (3 : Int) ≠ (0 : Int)) := by
  exact ⟨(1 : Int), (-1 : Int), by decide⟩
#print axioms counterexample

end RFCRT76

namespace RFCRT77
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 - v1) % (2 : Int) = (0 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT77

namespace RFCRT78
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (5 : Int) = (3 : Int)) (h1 : v1 % (5 : Int) = (0 : Int)) : (v0 + v1) % (5 : Int) ≠ (0 : Int) := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : (v0 + v1) % 5 = ((u0 : Int) + (u1 : Int)) % 5 := mod_sum _ _ _ _ _ hr0_5 hr1_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (3 : Int)) → ((u1 : Int) % (5 : Int) = (0 : Int)) → (((u0 : Int) + (u1 : Int)) % (5 : Int) ≠ (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (3 : Int)) ∧ (v1 % (5 : Int) = (0 : Int)) := by
  exact ⟨(-2 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT78

namespace RFCRT79
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (0 : Int)) ∧ (v1 % (7 : Int) = (1 : Int)) ∧ ((v0 + v1) % (7 : Int) ≠ (5 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT79

namespace RFCRT80
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (7 : Int) = (0 : Int)) (h1 : v1 % (7 : Int) = (6 : Int)) (h2 : v0 % (7 : Int) = (1 : Int)) : False := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (0 : Int)) → ((u1 : Int) % (7 : Int) = (6 : Int)) → ((u0 : Int) % (7 : Int) = (1 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT80

namespace RFCRT81
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (8 : Int) = (4 : Int)) (h1 : v1 % (8 : Int) = (5 : Int)) : (v0 + v1) % (8 : Int) ≠ (0 : Int) := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 8).toNat
  have hu1 : (u1 : Int) = v1 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he2 : (v0 + v1) % 8 = ((u0 : Int) + (u1 : Int)) % 8 := mod_sum _ _ _ _ _ hr0_8 hr1_8
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % (8 : Int) = (4 : Int)) → ((u1 : Int) % (8 : Int) = (5 : Int)) → (((u0 : Int) + (u1 : Int)) % (8 : Int) ≠ (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (4 : Int)) ∧ (v1 % (8 : Int) = (5 : Int)) := by
  exact ⟨(4 : Int), (-3 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT81

namespace RFCRT82
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (8 : Int) = (3 : Int)) (h1 : v1 % (8 : Int) = (0 : Int)) : (v0 + v1) % (8 : Int) ≠ (0 : Int) := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 8).toNat
  have hu1 : (u1 : Int) = v1 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 8 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he2 : (v0 + v1) % 8 = ((u0 : Int) + (u1 : Int)) % 8 := mod_sum _ _ _ _ _ hr0_8 hr1_8
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % (8 : Int) = (3 : Int)) → ((u1 : Int) % (8 : Int) = (0 : Int)) → (((u0 : Int) + (u1 : Int)) % (8 : Int) ≠ (0 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (8 : Int) = (3 : Int)) ∧ (v1 % (8 : Int) = (0 : Int)) := by
  exact ⟨(3 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT82

namespace RFCRT83
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (2 : Int) = (0 : Int)) ∧ (v1 % (2 : Int) = (1 : Int)) ∧ ((v0 + v1) % (2 : Int) = (1 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT83

namespace RFCRT84
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 * v1) % (4 : Int) = (0 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT84

namespace RFCRT85
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (5 : Int) = (4 : Int)) (h1 : v1 % (5 : Int) = (3 : Int)) (h2 : v0 % (5 : Int) = (0 : Int)) : False := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (4 : Int)) → ((u1 : Int) % (5 : Int) = (3 : Int)) → ((u0 : Int) % (5 : Int) = (0 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT85

namespace RFCRT86
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (6 : Int) = (2 : Int)) (h1 : v1 % (6 : Int) = (0 : Int)) : (v0 * v1) % (6 : Int) ≠ (4 : Int) := by
  let u0 := (v0 % 6).toNat
  have hu0 : (u0 : Int) = v0 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 6).toNat
  have hu1 : (u1 : Int) = v1 % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 6 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_6 : v0 % 6 = (u0 : Int) % 6 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have hr1_6 : v1 % 6 = (u1 : Int) % 6 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (6:Int) ∣ 6)]
  have he0 : v0 % 6 = (u0 : Int) % 6 := hr0_6
  have he1 : v1 % 6 = (u1 : Int) % 6 := hr1_6
  have he2 : (v0 * v1) % 6 = ((u0 : Int) * (u1 : Int)) % 6 := mod_prod _ _ _ _ _ hr0_6 hr1_6
  have hc : (List.range 6).all (fun u0 => (List.range 6).all (fun u1 => decide (((u0 : Int) % (6 : Int) = (2 : Int)) → ((u1 : Int) % (6 : Int) = (0 : Int)) → (((u0 : Int) * (u1 : Int)) % (6 : Int) ≠ (4 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (6 : Int) = (2 : Int)) ∧ (v1 % (6 : Int) = (0 : Int)) := by
  exact ⟨(2 : Int), (0 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT86

namespace RFCRT87
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (4 : Int) = (2 : Int)) (h1 : v1 % (4 : Int) = (1 : Int)) : (v0 + v1) % (4 : Int) = (3 : Int) := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 4).toNat
  have hu1 : (u1 : Int) = v1 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he2 : (v0 + v1) % 4 = ((u0 : Int) + (u1 : Int)) % 4 := mod_sum _ _ _ _ _ hr0_4 hr1_4
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % (4 : Int) = (2 : Int)) → ((u1 : Int) % (4 : Int) = (1 : Int)) → (((u0 : Int) + (u1 : Int)) % (4 : Int) = (3 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (2 : Int)) ∧ (v1 % (4 : Int) = (1 : Int)) := by
  exact ⟨(2 : Int), (1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT87

namespace RFCRT88
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (2 : Int)) ∧ (v1 % (5 : Int) = (3 : Int)) ∧ ((v0 * v1) % (5 : Int) ≠ (4 : Int)) := by
  exact ⟨(2 : Int), (-2 : Int), by decide⟩
#print axioms counterexample

end RFCRT88

namespace RFCRT89
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (3 : Int) = (0 : Int)) ∧ (v1 % (3 : Int) = (1 : Int)) ∧ ((v0 + v1) % (3 : Int) ≠ (2 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT89

namespace RFCRT90
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (2 : Int) = (1 : Int)) (h1 : v1 % (2 : Int) = (0 : Int)) (h2 : v0 % (2 : Int) = (0 : Int)) : False := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 2).toNat
  have hu1 : (u1 : Int) = v1 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he2 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % (2 : Int) = (1 : Int)) → ((u1 : Int) % (2 : Int) = (0 : Int)) → ((u0 : Int) % (2 : Int) = (0 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT90

namespace RFCRT91
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 + v1) % (2 : Int) ≠ (0 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT91

namespace RFCRT92
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (5 : Int) = (0 : Int)) (h1 : v1 % (5 : Int) = (4 : Int)) : (v0 * v1) % (5 : Int) ≠ (4 : Int) := by
  let u0 := (v0 % 5).toNat
  have hu0 : (u0 : Int) = v0 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 5).toNat
  have hu1 : (u1 : Int) = v1 % 5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 5 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_5 : v0 % 5 = (u0 : Int) % 5 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have hr1_5 : v1 % 5 = (u1 : Int) % 5 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (5:Int) ∣ 5)]
  have he0 : v0 % 5 = (u0 : Int) % 5 := hr0_5
  have he1 : v1 % 5 = (u1 : Int) % 5 := hr1_5
  have he2 : (v0 * v1) % 5 = ((u0 : Int) * (u1 : Int)) % 5 := mod_prod _ _ _ _ _ hr0_5 hr1_5
  have hc : (List.range 5).all (fun u0 => (List.range 5).all (fun u1 => decide (((u0 : Int) % (5 : Int) = (0 : Int)) → ((u1 : Int) % (5 : Int) = (4 : Int)) → (((u0 : Int) * (u1 : Int)) % (5 : Int) ≠ (4 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (0 : Int)) ∧ (v1 % (5 : Int) = (4 : Int)) := by
  exact ⟨(0 : Int), (-1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT92

namespace RFCRT93
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (6 : Int)) ∧ (v1 % (7 : Int) = (1 : Int)) ∧ ((v0 * v1) % (7 : Int) ≠ (5 : Int)) := by
  exact ⟨(-1 : Int), (1 : Int), by decide⟩
#print axioms counterexample

end RFCRT93

namespace RFCRT94
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (4 : Int) = (2 : Int)) ∧ (v1 % (4 : Int) = (3 : Int)) ∧ ((v0 + v1) % (4 : Int) ≠ (2 : Int)) := by
  exact ⟨(2 : Int), (-1 : Int), by decide⟩
#print axioms counterexample

end RFCRT94

namespace RFCRT95
open RFScientificBase
theorem vacuous (v0 v1 : Int) (h0 : v0 % (4 : Int) = (3 : Int)) (h1 : v1 % (4 : Int) = (1 : Int)) (h2 : v0 % (4 : Int) = (0 : Int)) : False := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 4).toNat
  have hu1 : (u1 : Int) = v1 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 4 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he2 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % (4 : Int) = (3 : Int)) → ((u1 : Int) % (4 : Int) = (1 : Int)) → ((u0 : Int) % (4 : Int) = (0 : Int)) → False))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)
#print axioms vacuous

end RFCRT95

namespace RFCRT96
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (7 : Int) = (0 : Int)) (h1 : v1 % (7 : Int) = (2 : Int)) : (v0 + v1) % (7 : Int) ≠ (3 : Int) := by
  let u0 := (v0 % 7).toNat
  have hu0 : (u0 : Int) = v0 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 7).toNat
  have hu1 : (u1 : Int) = v1 % 7 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 7 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_7 : v0 % 7 = (u0 : Int) % 7 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have hr1_7 : v1 % 7 = (u1 : Int) % 7 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (7:Int) ∣ 7)]
  have he0 : v0 % 7 = (u0 : Int) % 7 := hr0_7
  have he1 : v1 % 7 = (u1 : Int) % 7 := hr1_7
  have he2 : (v0 + v1) % 7 = ((u0 : Int) + (u1 : Int)) % 7 := mod_sum _ _ _ _ _ hr0_7 hr1_7
  have hc : (List.range 7).all (fun u0 => (List.range 7).all (fun u1 => decide (((u0 : Int) % (7 : Int) = (0 : Int)) → ((u1 : Int) % (7 : Int) = (2 : Int)) → (((u0 : Int) + (u1 : Int)) % (7 : Int) ≠ (3 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (7 : Int) = (0 : Int)) ∧ (v1 % (7 : Int) = (2 : Int)) := by
  exact ⟨(0 : Int), (2 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT96

namespace RFCRT97
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), (v0 % (5 : Int) = (0 : Int)) ∧ (v1 % (5 : Int) = (0 : Int)) ∧ ((v0 * v1) % (5 : Int) ≠ (1 : Int)) := by
  exact ⟨(0 : Int), (0 : Int), by decide⟩
#print axioms counterexample

end RFCRT97

namespace RFCRT98
open RFScientificBase
theorem counterexample : ∃ (v0 v1 : Int), ((v0 + v1) % (6 : Int) ≠ (4 : Int)) := by
  exact ⟨(0 : Int), (3 : Int), by decide⟩
#print axioms counterexample

end RFCRT98

namespace RFCRT99
open RFScientificBase
theorem implication (v0 v1 : Int) (h0 : v0 % (2 : Int) = (0 : Int)) (h1 : v1 % (2 : Int) = (1 : Int)) : (v0 + v1) % (2 : Int) = (1 : Int) := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 2).toNat
  have hu1 : (u1 : Int) = v1 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 2 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he2 : (v0 + v1) % 2 = ((u0 : Int) + (u1 : Int)) % 2 := mod_sum _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % (2 : Int) = (0 : Int)) → ((u1 : Int) % (2 : Int) = (1 : Int)) → (((u0 : Int) + (u1 : Int)) % (2 : Int) = (1 : Int))))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)
#print axioms implication
theorem premise_nonempty : ∃ (v0 v1 : Int), (v0 % (2 : Int) = (0 : Int)) ∧ (v1 % (2 : Int) = (1 : Int)) := by
  exact ⟨(0 : Int), (1 : Int), by decide⟩
#print axioms premise_nonempty

end RFCRT99
