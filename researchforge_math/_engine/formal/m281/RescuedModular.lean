import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace RF281CRT

theorem projectMod (x r m q : Int) (h : x % m = r) (hq : q ∣ m) : x % q = r % q := by
  rw [← Int.emod_emod_of_dvd x hq, h]

theorem mod_sum (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a + b) % q = (c + d) % q := by
  rw [Int.add_emod a b q, Int.add_emod c d q, ha, hb]

theorem mod_diff (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a - b) % q = (c - d) % q := by
  rw [Int.sub_emod a b q, Int.sub_emod c d q, ha, hb]

theorem mod_prod (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a * b) % q = (c * d) % q := by
  rw [Int.mul_emod a b q, Int.mul_emod c d q, ha, hb]


theorem law_0_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 8) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 8) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_0 (v0 v1 : Int) (h0 : (v0 * v1) % 99 = 44) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_0_local1 v0 v1 (projectMod (v0 * v1) 44 99 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_0

theorem law_1_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_1 (v0 v1 : Int) (h0 : (v0 * v1) % 56 = 9) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_1_local0 v0 v1 (projectMod (v0 * v1) 9 56 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_1

theorem law_2_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_2 (v0 v1 : Int) (h0 : (v0 * v1) % 40 = 7) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_2_local0 v0 v1 (projectMod (v0 * v1) 7 40 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_2

theorem law_3_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 4) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 4) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_3 (v0 v1 : Int) (h0 : (v0 * v1) % 99 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_3_local1 v0 v1 (projectMod (v0 * v1) 4 99 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_3

theorem law_4_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 2) : (v0 * v1) % 3 ≠ 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_4 (v0 v1 : Int) (h0 : (v0 * v1) % 132 = 128) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_4_local1 v0 v1 (projectMod (v0 * v1) 128 132 3 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_4

theorem law_5_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_5 (v0 v1 : Int) (h0 : (v0 * v1) % 70 = 61) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_5_local0 v0 v1 (projectMod (v0 * v1) 61 70 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_5

theorem law_6_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_6 (v0 v1 : Int) (h0 : (v0 * v1) % 56 = 31) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_6_local0 v0 v1 (projectMod (v0 * v1) 31 56 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_6

theorem law_7_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_7 (v0 v1 : Int) (h0 : (v0 * v1) % 56 = 33) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_7_local0 v0 v1 (projectMod (v0 * v1) 33 56 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_7

theorem law_8_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 4) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 4) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_8 (v0 v1 : Int) (h0 : (v0 * v1) % 63 = 13) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_8_local1 v0 v1 (projectMod (v0 * v1) 13 63 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_8

theorem law_9_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 8) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 8) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_9 (v0 v1 : Int) (h0 : (v0 * v1) % 63 = 44) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_9_local1 v0 v1 (projectMod (v0 * v1) 44 63 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_9

theorem law_10_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 3) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 3) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_10 (v0 v1 : Int) (h0 : (v0 * v1) % 88 = 43) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_10_local0 v0 v1 (projectMod (v0 * v1) 43 88 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_10

theorem law_11_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_11 (v0 v1 : Int) (h0 : (v0 * v1) % 110 = 83) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_11_local0 v0 v1 (projectMod (v0 * v1) 83 110 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_11

theorem law_12_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_12 (v0 v1 : Int) (h0 : (v0 * v1) % 56 = 15) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_12_local0 v0 v1 (projectMod (v0 * v1) 15 56 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_12

theorem law_13_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) (h1 : (v0 * v0) % 8 = 1) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v0) % 8 = ((u0 : Int) * (u0 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr0_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u0 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_13 (v0 v1 : Int) (h0 : (v0 * v0) % 8 = 1) (h1 : (v0 * v1) % 10 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_13_local0 v0 v1 (projectMod (v0 * v1) 1 10 2 h1 (by decide)) (projectMod (v0 * v0) 1 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_13

theorem law_14_local0 (v0 v1 : Int) (h0 : (v1 * v1) % 8 = 1) (h1 : (v0 * v0) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v1 * v1) % 8 = ((u1 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr1_8 hr1_8
  have he1 : (v0 * v0) % 2 = ((u0 : Int) * (u0 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr0_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u0 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_14 (v0 v1 : Int) (h0 : (v0 * v0) % 10 = 5) (h1 : (v1 * v1) % 8 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_14_local0 v0 v1 (projectMod (v1 * v1) 1 8 8 h1 (by decide)) (projectMod (v0 * v0) 5 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_14

theorem law_15_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_15_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_15 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 0) (h1 : (v1 * v1) % 11 = 4) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_15_local0 v0 v1 (projectMod (v0 * v1) 0 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_15_local1 v0 v1 (projectMod (v0 * v1) 0 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_15

theorem law_16_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_16_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_16 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 1) (h1 : (v0 * v1) % 12 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_16_local0 v0 v1 (projectMod (v0 * v1) 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_16_local1 v0 v1 (projectMod (v0 * v1) 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_16

theorem law_17_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 1) : (v0 * v1) % 3 ≠ 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 1) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_17 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 4) (h1 : (v1 * v1) % 11 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_17_local1 v0 v1 (projectMod (v0 * v1) 4 12 3 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_17

theorem law_18_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_18_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_18 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 0) (h1 : (v0 + v1) % 11 = 7) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_18_local0 v0 v1 (projectMod (v0 * v1) 0 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_18_local1 v0 v1 (projectMod (v0 * v1) 0 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_18

theorem law_19_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 7) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 7) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_19 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 7) (h1 : (v1 * v1) % 7 = 2) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_19_local1 v0 v1 (projectMod (v0 * v1) 7 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_19

theorem law_20_local0 (v0 v1 : Int) (h0 : (v0 * v0) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_20_local1 (v0 v1 : Int) (h0 : (v0 * v0) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v0) % 3 = ((u0 : Int) * (u0 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr0_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_20 (v0 v1 : Int) (h0 : (v0 * v0) % 12 = 0) (h1 : v1 % 11 = 10) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_20_local0 v0 v1 (projectMod (v0 * v0) 0 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_20_local1 v0 v1 (projectMod (v0 * v0) 0 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_20

theorem law_21_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 2) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 2) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_21_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_21 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 6) (h1 : v1 % 11 = 5) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_21_local0 v0 v1 (projectMod (v0 * v1) 6 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_21_local1 v0 v1 (projectMod (v0 * v1) 6 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_21

theorem law_22_local0 (v0 v1 : Int) (h0 : (v0 * v0) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_22_local1 (v0 v1 : Int) (h0 : (v0 * v0) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v0) % 3 = ((u0 : Int) * (u0 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr0_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_22 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 6) (h1 : (v0 * v0) % 12 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_22_local0 v0 v1 (projectMod (v0 * v0) 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_22_local1 v0 v1 (projectMod (v0 * v0) 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_22

theorem law_23_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_23 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 9) (h1 : (v1 * v1) % 11 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_23_local0 v0 v1 (projectMod (v0 * v1) 9 12 4 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_23

theorem law_24_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_24 (v0 v1 : Int) (h0 : (v0 * v0) % 7 = 2) (h1 : (v0 * v1) % 8 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_24_local0 v0 v1 (projectMod (v0 * v1) 1 8 8 h1 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_24

theorem law_25_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_25 (v0 v1 : Int) (h0 : (v0 * v0) % 7 = 4) (h1 : (v0 * v1) % 8 = 7) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_25_local0 v0 v1 (projectMod (v0 * v1) 7 8 8 h1 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_25

theorem law_26_local0 (v0 v1 : Int) (h0 : (v1 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v1 * v1) % 4 = ((u1 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr1_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_26_local1 (v0 v1 : Int) (h0 : (v1 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v1 * v1) % 3 = ((u1 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr1_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_26 (v0 v1 : Int) (h0 : (v1 * v1) % 12 = 0) (h1 : (v0 + v1) % 11 = 8) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_26_local0 v0 v1 (projectMod (v1 * v1) 0 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_26_local1 v0 v1 (projectMod (v1 * v1) 0 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_26

theorem law_27_local0 (v0 v1 : Int) (h0 : (v0 * v0) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_27_local1 (v0 v1 : Int) (h0 : (v0 * v0) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v0) % 3 = ((u0 : Int) * (u0 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr0_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_27 (v0 v1 : Int) (h0 : (v0 * v0) % 12 = 0) (h1 : v1 % 11 = 2) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_27_local0 v0 v1 (projectMod (v0 * v0) 0 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_27_local1 v0 v1 (projectMod (v0 * v0) 0 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_27

theorem law_28_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 8) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 8) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_28 (v0 v1 : Int) (h0 : (v0 - v1) % 7 = 2) (h1 : (v0 * v1) % 9 = 8) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_28_local1 v0 v1 (projectMod (v0 * v1) 8 9 9 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_28

theorem law_29_local0 (v0 v1 : Int) (h0 : (v0 * v0) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_29_local1 (v0 v1 : Int) (h0 : (v0 * v0) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v0) % 3 = ((u0 : Int) * (u0 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr0_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_29 (v0 v1 : Int) (h0 : (v0 * v0) % 12 = 0) (h1 : v1 % 11 = 4) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_29_local0 v0 v1 (projectMod (v0 * v0) 0 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_29_local1 v0 v1 (projectMod (v0 * v0) 0 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_29

theorem law_30_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 1) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 1) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_30 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 1) (h1 : (v1 * v1) % 11 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_30_local1 v0 v1 (projectMod (v0 * v1) 1 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_30

theorem law_31_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 2 = 0) (h1 : (v0 * v1) % 8 = 3) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 + v1) % 2 = ((u0 : Int) + (u1 : Int)) % 2 := mod_sum _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 8 = 3) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_31 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 3) (h1 : (v0 + v1) % 10 = 6) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_31_local0 v0 v1 (projectMod (v0 + v1) 6 10 2 h1 (by decide)) (projectMod (v0 * v1) 3 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_31

theorem law_32_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) (h1 : (v0 - v1) % 2 = 0) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 - v1) % 2 = ((u0 : Int) - (u1 : Int)) % 2 := mod_diff _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) - (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_32 (v0 v1 : Int) (h0 : (v0 - v1) % 2 = 0) (h1 : (v0 * v1) % 40 = 15) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_32_local0 v0 v1 (projectMod (v0 * v1) 15 40 8 h1 (by decide)) (projectMod (v0 - v1) 0 2 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_32

theorem law_33_local0 (v0 v1 : Int) (h0 : v1 % 2 = 1) (h1 : v0 % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide (((u1 : Int) % 2 = 1) → ((u0 : Int) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_33 (v0 v1 : Int) (h0 : v0 % 8 = 7) (h1 : v1 % 10 = 9) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_33_local0 v0 v1 (projectMod v1 9 10 2 h1 (by decide)) (projectMod v0 7 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_33

theorem law_34_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 5) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 5) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_34 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 5) (h1 : v1 % 5 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_34_local0 v0 v1 (projectMod (v0 * v1) 5 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_34

theorem law_35_local0 (v0 v1 : Int) (h0 : v1 % 2 = 1) (h1 : v0 % 8 = 5) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide (((u1 : Int) % 2 = 1) → ((u0 : Int) % 8 = 5) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_35 (v0 v1 : Int) (h0 : v0 % 8 = 5) (h1 : v1 % 10 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_35_local0 v0 v1 (projectMod v1 1 10 2 h1 (by decide)) (projectMod v0 5 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_35

theorem law_36_local0 (v0 v1 : Int) (h0 : v1 % 2 = 1) (h1 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_36 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) (h1 : v1 % 10 = 9) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_36_local0 v0 v1 (projectMod v1 9 10 2 h1 (by decide)) (projectMod (v0 * v1) 7 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_36

theorem law_37_local0 (v0 v1 : Int) (h0 : (v1 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v1 * v1) % 4 = ((u1 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr1_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_37_local1 (v0 v1 : Int) (h0 : (v1 * v1) % 3 = 1) (h1 : (v0 * v0) % 9 = 0) : (v0 * v1) % 3 = 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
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
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : (v1 * v1) % 3 = ((u1 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr1_3 hr1_3
  have he1 : (v0 * v0) % 9 = ((u0 : Int) * (u0 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr0_9
  have he2 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 3 = 1) → (((u0 : Int) * (u0 : Int)) % 9 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_37 (v0 v1 : Int) (h0 : (v0 * v0) % 63 = 0) (h1 : (v1 * v1) % 12 = 4) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_37_local0 v0 v1 (projectMod (v1 * v1) 4 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_37_local1 v0 v1 (projectMod (v1 * v1) 4 12 3 h1 (by decide)) (projectMod (v0 * v0) 0 63 9 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_37

theorem law_38_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 8 = 0) (h1 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 + v1) % 8 = ((u0 : Int) + (u1 : Int)) % 8 := mod_sum _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 8 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_38 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 1) (h1 : (v0 + v1) % 8 = 0) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_38_local0 v0 v1 (projectMod (v0 + v1) 0 8 8 h1 (by decide)) (projectMod (v0 * v1) 1 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_38

theorem law_39_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) (h1 : (v0 - v1) % 8 = 0) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) - (u1 : Int)) % 8 = 0) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_39 (v0 v1 : Int) (h0 : (v0 - v1) % 8 = 0) (h1 : (v0 * v1) % 10 = 9) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_39_local0 v0 v1 (projectMod (v0 * v1) 9 10 2 h1 (by decide)) (projectMod (v0 - v1) 0 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_39

theorem law_40_local0 (v0 v1 : Int) (h0 : v0 % 8 = 1) (h1 : (v0 - v1) % 2 = 0) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : (v0 - v1) % 2 = ((u0 : Int) - (u1 : Int)) % 2 := mod_diff _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % 8 = 1) → (((u0 : Int) - (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_40 (v0 v1 : Int) (h0 : (v0 - v1) % 10 = 0) (h1 : v0 % 8 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_40_local0 v0 v1 (projectMod v0 1 8 8 h1 (by decide)) (projectMod (v0 - v1) 0 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_40

theorem law_41_local0 (v0 v1 : Int) (h0 : v1 % 8 = 1) (h1 : (v0 + v1) % 2 = 0) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he1 : (v0 + v1) % 2 = ((u0 : Int) + (u1 : Int)) % 2 := mod_sum _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 8 = 1) → (((u0 : Int) + (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_41 (v0 v1 : Int) (h0 : (v0 + v1) % 10 = 0) (h1 : v1 % 8 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_41_local0 v0 v1 (projectMod v1 1 8 8 h1 (by decide)) (projectMod (v0 + v1) 0 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_41

theorem law_42_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 4 = 1) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 + v1) % 4 = ((u0 : Int) + (u1 : Int)) % 4 := mod_sum _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 4 = 1) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_42_local1 (v0 v1 : Int) (h0 : (v0 * v0) % 9 = 0) : (v0 * v1) % 3 = 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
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
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : (v0 * v0) % 9 = ((u0 : Int) * (u0 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr0_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 9 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_42 (v0 v1 : Int) (h0 : (v0 * v0) % 9 = 0) (h1 : (v0 + v1) % 44 = 1) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_42_local0 v0 v1 (projectMod (v0 + v1) 1 44 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_42_local1 v0 v1 (projectMod (v0 * v0) 0 9 9 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_42

theorem law_43_local0 (v0 v1 : Int) (h0 : v0 % 8 = 7) (h1 : (v0 - v1) % 2 = 0) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : (v0 - v1) % 2 = ((u0 : Int) - (u1 : Int)) % 2 := mod_diff _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % 8 = 7) → (((u0 : Int) - (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_43 (v0 v1 : Int) (h0 : (v0 - v1) % 10 = 8) (h1 : v0 % 8 = 7) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_43_local0 v0 v1 (projectMod v0 7 8 8 h1 (by decide)) (projectMod (v0 - v1) 8 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_43

theorem law_44_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 5) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 5) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_44 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 5) (h1 : (v0 + v1) % 5 = 2) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_44_local0 v0 v1 (projectMod (v0 * v1) 5 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_44

theorem law_45_local0 (v0 v1 : Int) (h0 : (v1 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v1 * v1) % 4 = ((u1 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr1_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_45_local1 (v0 v1 : Int) (h0 : (v1 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v1 * v1) % 3 = ((u1 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr1_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_45 (v0 v1 : Int) (h0 : (v0 * v1) % 11 = 3) (h1 : (v1 * v1) % 12 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_45_local0 v0 v1 (projectMod (v1 * v1) 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_45_local1 v0 v1 (projectMod (v1 * v1) 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_45

theorem law_46_local0 (v0 v1 : Int) (h0 : v1 % 8 = 1) (h1 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_46 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 1) (h1 : v1 % 8 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_46_local0 v0 v1 (projectMod v1 1 8 8 h1 (by decide)) (projectMod (v0 * v1) 1 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_46

theorem law_47_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 1) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 1) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_47 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 1) (h1 : (v0 + v1) % 11 = 0) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_47_local1 v0 v1 (projectMod (v0 * v1) 1 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_47

theorem law_48_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 2) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_48 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 2) (h1 : v1 % 7 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_48_local1 v0 v1 (projectMod (v0 * v1) 2 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_48

theorem law_49_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_49 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) (h1 : (v0 + v1) % 7 = 6) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_49_local0 v0 v1 (projectMod (v0 * v1) 7 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_49

theorem law_50_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) (h1 : (v0 - v1) % 2 = 0) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 - v1) % 2 = ((u0 : Int) - (u1 : Int)) % 2 := mod_diff _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) - (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_50 (v0 v1 : Int) (h0 : (v0 - v1) % 10 = 2) (h1 : (v0 * v1) % 8 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_50_local0 v0 v1 (projectMod (v0 * v1) 1 8 8 h1 (by decide)) (projectMod (v0 - v1) 2 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_50

theorem law_51_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_51 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 1) (h1 : (v0 + v1) % 11 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_51_local0 v0 v1 (projectMod (v0 * v1) 1 4 4 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_51

theorem law_52_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 2) : (v0 * v1) % 3 ≠ 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_52 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 4) (h1 : (v0 * v1) % 12 = 8) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_52_local1 v0 v1 (projectMod (v0 * v1) 8 12 3 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_52

theorem law_53_local0 (v0 v1 : Int) (h0 : v1 % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide (((u1 : Int) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_53_local1 (v0 v1 : Int) (h0 : v1 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u1 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_53 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 5) (h1 : v1 % 12 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_53_local0 v0 v1 (projectMod v1 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_53_local1 v0 v1 (projectMod v1 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_53

theorem law_54_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 2) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_54 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 2) (h1 : v0 % 7 = 6) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_54_local1 v0 v1 (projectMod (v0 * v1) 2 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_54

theorem law_55_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_55 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 10) (h1 : (v0 * v1) % 4 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_55_local0 v0 v1 (projectMod (v0 * v1) 1 4 4 h1 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_55

theorem law_56_local0 (v0 v1 : Int) (h0 : v1 % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide (((u1 : Int) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_56_local1 (v0 v1 : Int) (h0 : v1 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u1 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_56 (v0 v1 : Int) (h0 : (v0 * v1) % 11 = 1) (h1 : v1 % 12 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_56_local0 v0 v1 (projectMod v1 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_56_local1 v0 v1 (projectMod v1 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_56

theorem law_57_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_57 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 9) (h1 : (v1 * v1) % 7 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_57_local0 v0 v1 (projectMod (v0 * v1) 9 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_57

theorem law_58_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 2) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 2) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_58_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_58 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 6) (h1 : v0 % 11 = 2) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_58_local0 v0 v1 (projectMod (v0 * v1) 6 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_58_local1 v0 v1 (projectMod (v0 * v1) 6 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_58

theorem law_59_local0 (v0 v1 : Int) (h0 : (v1 * v1) % 2 = 1) (h1 : (v0 * v1) % 8 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v1 * v1) % 2 = ((u1 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr1_2 hr1_2
  have he1 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_59 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) (h1 : (v1 * v1) % 10 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_59_local0 v0 v1 (projectMod (v1 * v1) 5 10 2 h1 (by decide)) (projectMod (v0 * v1) 1 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_59

theorem law_60_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 7) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 7) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_60 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 10) (h1 : (v0 * v1) % 9 = 7) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_60_local1 v0 v1 (projectMod (v0 * v1) 7 9 9 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_60

theorem law_61_local0 (v0 v1 : Int) (h0 : v1 % 2 = 1) (h1 : (v0 - v1) % 8 = 6) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 2 = 1) → (((u0 : Int) - (u1 : Int)) % 8 = 6) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_61 (v0 v1 : Int) (h0 : (v0 - v1) % 8 = 6) (h1 : v1 % 10 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_61_local0 v0 v1 (projectMod v1 5 10 2 h1 (by decide)) (projectMod (v0 - v1) 6 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_61

theorem law_62_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 1) : (v0 * v1) % 3 ≠ 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 1) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_62 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 4) (h1 : v1 % 11 = 10) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_62_local1 v0 v1 (projectMod (v0 * v1) 4 12 3 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_62

theorem law_63_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 5) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 5) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_63 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 5) (h1 : (v0 * v1) % 9 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_63_local1 v0 v1 (projectMod (v0 * v1) 5 9 9 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_63

theorem law_64_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 5) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 5) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_64 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 5) (h1 : (v1 * v1) % 11 = 3) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_64_local0 v0 v1 (projectMod (v0 * v1) 5 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_64

theorem law_65_local0 (v0 v1 : Int) (h0 : v1 % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide (((u1 : Int) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_65_local1 (v0 v1 : Int) (h0 : v1 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u1 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_65 (v0 v1 : Int) (h0 : (v0 + v1) % 11 = 10) (h1 : v1 % 12 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_65_local0 v0 v1 (projectMod v1 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_65_local1 v0 v1 (projectMod v1 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_65

theorem law_66_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 8 = 2) (h1 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 + v1) % 8 = ((u0 : Int) + (u1 : Int)) % 8 := mod_sum _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 8 = 2) → (((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_66 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 9) (h1 : (v0 + v1) % 8 = 2) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_66_local0 v0 v1 (projectMod (v0 + v1) 2 8 8 h1 (by decide)) (projectMod (v0 * v1) 9 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_66

theorem law_67_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 5) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 5) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_67 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 5) (h1 : v0 % 7 = 0) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_67_local1 v0 v1 (projectMod (v0 * v1) 5 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_67

theorem law_68_local0 (v0 v1 : Int) (h0 : v0 % 2 = 1) (h1 : (v0 - v1) % 8 = 6) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % 2 = 1) → (((u0 : Int) - (u1 : Int)) % 8 = 6) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_68 (v0 v1 : Int) (h0 : (v0 - v1) % 8 = 6) (h1 : v0 % 10 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_68_local0 v0 v1 (projectMod v0 5 10 2 h1 (by decide)) (projectMod (v0 - v1) 6 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_68

theorem law_69_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 2) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 2) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_69_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_69 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 6) (h1 : v1 % 11 = 8) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_69_local0 v0 v1 (projectMod (v0 * v1) 6 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_69_local1 v0 v1 (projectMod (v0 * v1) 6 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_69

theorem law_70_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_70 (v0 v1 : Int) (h0 : (v0 * v0) % 11 = 4) (h1 : (v0 * v1) % 10 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_70_local0 v0 v1 (projectMod (v0 * v1) 1 10 2 h1 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_70

theorem law_71_local0 (v0 v1 : Int) (h0 : v1 % 2 = 1) (h1 : (v0 - v1) % 8 = 0) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 2 = 1) → (((u0 : Int) - (u1 : Int)) % 8 = 0) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_71 (v0 v1 : Int) (h0 : (v0 - v1) % 8 = 0) (h1 : v1 % 10 = 3) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_71_local0 v0 v1 (projectMod v1 3 10 2 h1 (by decide)) (projectMod (v0 - v1) 0 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_71

theorem law_72_local0 (v0 v1 : Int) (h0 : v1 % 2 = 1) (h1 : v0 % 8 = 5) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide (((u1 : Int) % 2 = 1) → ((u0 : Int) % 8 = 5) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_72 (v0 v1 : Int) (h0 : v0 % 8 = 5) (h1 : v1 % 10 = 7) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_72_local0 v0 v1 (projectMod v1 7 10 2 h1 (by decide)) (projectMod v0 5 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_72

theorem law_73_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_73 (v0 v1 : Int) (h0 : (v0 * v0) % 11 = 9) (h1 : (v0 * v1) % 8 = 7) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_73_local0 v0 v1 (projectMod (v0 * v1) 7 8 8 h1 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_73

theorem law_74_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 4) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 4) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_74 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 4) (h1 : v1 % 11 = 7) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_74_local1 v0 v1 (projectMod (v0 * v1) 4 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_74

theorem law_75_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 2) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_75 (v0 v1 : Int) (h0 : (v0 * v0) % 11 = 1) (h1 : (v0 * v1) % 9 = 2) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_75_local1 v0 v1 (projectMod (v0 * v1) 2 9 9 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_75

theorem law_76_local0 (v0 v1 : Int) (h0 : v0 % 8 = 3) (h1 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % 8 = 3) → (((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_76 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 1) (h1 : v0 % 8 = 3) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_76_local0 v0 v1 (projectMod v0 3 8 8 h1 (by decide)) (projectMod (v0 * v1) 1 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_76

theorem law_77_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_77 (v0 v1 : Int) (h0 : (v0 * v1) % 14 = 5) (h1 : v1 % 5 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_77_local0 v0 v1 (projectMod (v0 * v1) 5 14 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_77

theorem law_78_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_78 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 3) (h1 : (v0 + v1) % 11 = 6) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_78_local0 v0 v1 (projectMod (v0 * v1) 3 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_78

theorem law_79_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 5) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 5) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_79 (v0 v1 : Int) (h0 : (v0 - v1) % 7 = 1) (h1 : (v0 * v1) % 9 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_79_local1 v0 v1 (projectMod (v0 * v1) 5 9 9 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_79

theorem law_80_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_80 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 5) (h1 : (v0 + v1) % 7 = 3) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_80_local0 v0 v1 (projectMod (v0 * v1) 5 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_80

theorem law_81_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_81 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 9) (h1 : v1 % 7 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_81_local0 v0 v1 (projectMod (v0 * v1) 9 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_81

theorem law_82_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 4 = 3) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 + v1) % 4 = ((u0 : Int) + (u1 : Int)) % 4 := mod_sum _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 4 = 3) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_82_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 3) : (v0 * v1) % 3 = 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 3) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_82 (v0 v1 : Int) (h0 : (v0 * v1) % 63 = 21) (h1 : (v0 + v1) % 4 = 3) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_82_local0 v0 v1 (projectMod (v0 + v1) 3 4 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_82_local1 v0 v1 (projectMod (v0 * v1) 21 63 9 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_82

theorem law_83_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_83 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 3) (h1 : (v1 * v1) % 7 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_83_local0 v0 v1 (projectMod (v0 * v1) 3 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_83

theorem law_84_local0 (v0 v1 : Int) (h0 : v0 % 4 = 2) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % 4 = 2) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_84_local1 (v0 v1 : Int) (h0 : v0 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_84 (v0 v1 : Int) (h0 : (v0 + v1) % 11 = 8) (h1 : v0 % 12 = 6) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_84_local0 v0 v1 (projectMod v0 6 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_84_local1 v0 v1 (projectMod v0 6 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_84

theorem law_85_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 2 = 0) (h1 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 + v1) % 2 = ((u0 : Int) + (u1 : Int)) % 2 := mod_sum _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_85 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) (h1 : (v0 + v1) % 10 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_85_local0 v0 v1 (projectMod (v0 + v1) 4 10 2 h1 (by decide)) (projectMod (v0 * v1) 7 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_85

theorem law_86_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 7) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_86 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 7) (h1 : (v0 + v1) % 7 = 2) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_86_local0 v0 v1 (projectMod (v0 * v1) 7 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_86

theorem law_87_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 2) : (v0 * v1) % 3 ≠ 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_87 (v0 v1 : Int) (h0 : (v0 * v1) % 12 = 8) (h1 : (v0 + v1) % 11 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_87_local1 v0 v1 (projectMod (v0 * v1) 8 12 3 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_87

theorem law_88_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 3) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 3) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_88 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 3) (h1 : v1 % 63 = 52) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_88_local0 v0 v1 (projectMod (v0 * v1) 3 4 4 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_88

theorem law_89_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_89 (v0 v1 : Int) (h0 : (v0 * v0) % 11 = 4) (h1 : (v0 * v1) % 10 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_89_local0 v0 v1 (projectMod (v0 * v1) 5 10 2 h1 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_89

theorem law_90_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 8) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 8) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_90 (v0 v1 : Int) (h0 : (v0 * v0) % 11 = 0) (h1 : (v0 * v1) % 9 = 8) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_90_local1 v0 v1 (projectMod (v0 * v1) 8 9 9 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_90

theorem law_91_local0 (v0 v1 : Int) (h0 : v1 % 4 = 2) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide (((u1 : Int) % 4 = 2) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_91_local1 (v0 v1 : Int) (h0 : v1 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u1 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_91 (v0 v1 : Int) (h0 : (v0 + v1) % 11 = 3) (h1 : v1 % 12 = 6) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_91_local0 v0 v1 (projectMod v1 6 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_91_local1 v0 v1 (projectMod v1 6 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_91

theorem law_92_local0 (v0 v1 : Int) (h0 : v0 % 4 = 2) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v0 % 4 = (u0 : Int) % 4 := hr0_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 2).all (fun u1 => decide (((u0 : Int) % 4 = 2) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_92_local1 (v0 v1 : Int) (h0 : v0 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_92 (v0 v1 : Int) (h0 : (v0 + v1) % 11 = 2) (h1 : v0 % 12 = 6) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_92_local0 v0 v1 (projectMod v0 6 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_92_local1 v0 v1 (projectMod v0 6 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_92

theorem law_93_local0 (v0 v1 : Int) (h0 : v1 % 4 = 1) (h1 : (v0 - v1) % 8 = 2) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he1 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 4 = 1) → (((u0 : Int) - (u1 : Int)) % 8 = 2) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_93 (v0 v1 : Int) (h0 : (v0 - v1) % 8 = 2) (h1 : v1 % 20 = 5) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_93_local0 v0 v1 (projectMod v1 5 20 4 h1 (by decide)) (projectMod (v0 - v1) 2 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_93

theorem law_94_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_94 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) (h1 : v1 % 11 = 8) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_94_local0 v0 v1 (projectMod (v0 * v1) 1 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_94

theorem law_95_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 5) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 5) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_95 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 5) (h1 : v1 % 11 = 6) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_95_local1 v0 v1 (projectMod (v0 * v1) 5 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_95

theorem law_96_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_96 (v0 v1 : Int) (h0 : (v0 * v1) % 10 = 1) (h1 : (v0 + v1) % 11 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_96_local0 v0 v1 (projectMod (v0 * v1) 1 10 2 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_96

theorem law_97_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 3) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 3) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_97 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 3) (h1 : v0 % 11 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_97_local0 v0 v1 (projectMod (v0 * v1) 3 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_97

theorem law_98_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 3) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 3) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_98 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 3) (h1 : v1 % 11 = 8) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_98_local0 v0 v1 (projectMod (v0 * v1) 3 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_98

theorem law_99_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_99 (v0 v1 : Int) (h0 : (v0 - v1) % 7 = 4) (h1 : (v0 * v1) % 10 = 9) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_99_local0 v0 v1 (projectMod (v0 * v1) 9 10 2 h1 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_99

theorem law_100_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 2) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_100 (v0 v1 : Int) (h0 : (v0 - v1) % 70 = 60) (h1 : (v0 * v1) % 9 = 2) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_100_local1 v0 v1 (projectMod (v0 * v1) 2 9 9 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_100

theorem law_101_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 2 = 0) : (v0 * v1) % 2 = 0 := by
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
  have he0 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 2 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_101_local1 (v0 v1 : Int) (h0 : (v1 * v1) % 9 = 0) (h1 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v1 * v1) % 9 = ((u1 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr1_9 hr1_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he2 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 9 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_101 (v0 v1 : Int) (h0 : (v0 * v0) % 7 = 0) (h1 : (v0 * v1) % 6 = 0) (h2 : (v1 * v1) % 9 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_101_local0 v0 v1 (projectMod (v0 * v1) 0 6 2 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_101_local1 v0 v1 (projectMod (v1 * v1) 0 9 9 h2 (by decide)) (projectMod (v0 * v1) 0 6 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_101

theorem law_102_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 2 = 1) : (v0 * v1) % 2 = 0 := by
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
  have he0 : (v0 + v1) % 2 = ((u0 : Int) + (u1 : Int)) % 2 := mod_sum _ _ _ _ _ hr0_2 hr1_2
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_102_local1 (v0 v1 : Int) (h0 : (v0 * v0) % 9 = 0) : (v0 * v1) % 3 = 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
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
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : (v0 * v0) % 9 = ((u0 : Int) * (u0 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr0_9
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 9 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_102 (v0 v1 : Int) (h0 : (v0 - v1) % 7 = 6) (h1 : (v0 * v0) % 9 = 0) (h2 : (v0 + v1) % 2 = 1) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_102_local0 v0 v1 (projectMod (v0 + v1) 1 2 2 h2 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_102_local1 v0 v1 (projectMod (v0 * v0) 0 9 9 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_102

theorem law_103_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 2) : (v0 * v1) % 3 ≠ 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 2) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_103 (v0 v1 : Int) (h0 : (v0 * v0) % 7 = 1) (h1 : (v0 * v1) % 3 = 2) (h2 : (v1 * v1) % 8 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_103_local1 v0 v1 (projectMod (v0 * v1) 2 3 3 h1 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_103

theorem law_104_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 8 = 3) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 + v1) % 8 = ((u0 : Int) + (u1 : Int)) % 8 := mod_sum _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 8 = 3) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_104_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_104 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) (h1 : (v0 + v1) % 8 = 3) (h2 : v0 % 7 = 6) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_104_local0 v0 v1 (projectMod (v0 + v1) 3 8 8 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_104_local1 v0 v1 (projectMod (v0 * v1) 0 3 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_104

theorem law_105_local0 (v0 v1 : Int) (h0 : v0 % 2 = 0) (h1 : (v0 - v1) % 8 = 1) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u0 : Int) % 2 = 0) → (((u0 : Int) - (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_105_local1 (v0 v1 : Int) (h0 : v0 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u0 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_105 (v0 v1 : Int) (h0 : (v0 - v1) % 8 = 1) (h1 : (v0 * v1) % 5 = 0) (h2 : v0 % 6 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_105_local0 v0 v1 (projectMod v0 0 6 2 h2 (by decide)) (projectMod (v0 - v1) 1 8 8 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_105_local1 v0 v1 (projectMod v0 0 6 3 h2 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_105

theorem law_106_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 0) (h1 : (v0 * v0) % 4 = 0) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he1 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 8 = 0) → (((u0 : Int) * (u0 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_106_local1 (v0 v1 : Int) (h0 : (v0 * v0) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v0) % 3 = ((u0 : Int) * (u0 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr0_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_106 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 4) (h1 : (v0 * v0) % 12 = 0) (h2 : (v0 * v1) % 8 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_106_local0 v0 v1 (projectMod (v0 * v1) 0 8 8 h2 (by decide)) (projectMod (v0 * v0) 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_106_local1 v0 v1 (projectMod (v0 * v0) 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_106

theorem law_107_local0 (v0 v1 : Int) (h0 : v1 % 2 = 0) (h1 : (v1 * v1) % 8 = 4) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : (v1 * v1) % 8 = ((u1 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr1_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 2 = 0) → (((u1 : Int) * (u1 : Int)) % 8 = 4) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_107_local1 (v0 v1 : Int) (h0 : v1 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u1 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_107 (v0 v1 : Int) (h0 : (v0 - v1) % 11 = 3) (h1 : (v1 * v1) % 8 = 4) (h2 : v1 % 6 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_107_local0 v0 v1 (projectMod v1 0 6 2 h2 (by decide)) (projectMod (v1 * v1) 4 8 8 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_107_local1 v0 v1 (projectMod v1 0 6 3 h2 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_107

theorem law_108_local0 (v0 v1 : Int) (h0 : v1 % 2 = 1) (h1 : v0 % 8 = 4) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : v1 % 2 = (u1 : Int) % 2 := hr1_2
  have he1 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 2).all (fun u1 => decide (((u1 : Int) % 2 = 1) → ((u0 : Int) % 8 = 4) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_108_local1 (v0 v1 : Int) (h0 : v1 % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : v1 % 3 = (u1 : Int) % 3 := hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide (((u1 : Int) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_108 (v0 v1 : Int) (h0 : (v1 * v1) % 7 = 2) (h1 : v0 % 8 = 4) (h2 : v1 % 6 = 3) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_108_local0 v0 v1 (projectMod v1 3 6 2 h2 (by decide)) (projectMod v0 4 8 8 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_108_local1 v0 v1 (projectMod v1 3 6 3 h2 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_108

theorem law_109_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_109_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_109 (v0 v1 : Int) (h0 : (v0 * v0) % 11 = 1) (h1 : (v0 * v1) % 12 = 0) (h2 : (v0 + v1) % 5 = 3) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_109_local0 v0 v1 (projectMod (v0 * v1) 0 12 4 h1 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_109_local1 v0 v1 (projectMod (v0 * v1) 0 12 3 h1 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_109

theorem law_110_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 1) (h1 : (v0 * v0) % 9 = 1) : (v0 * v1) % 3 ≠ 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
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
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v0) % 9 = ((u0 : Int) * (u0 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr0_9
  have he2 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 1) → (((u0 : Int) * (u0 : Int)) % 9 = 1) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_110 (v0 v1 : Int) (h0 : (v0 * v0) % 9 = 1) (h1 : (v0 * v1) % 12 = 4) (h2 : v1 % 11 = 4) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_110_local1 v0 v1 (projectMod (v0 * v1) 4 12 3 h1 (by decide)) (projectMod (v0 * v0) 1 9 9 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_110

theorem law_111_local0 (v0 v1 : Int) (h0 : v0 % 2 = 0) (h1 : (v1 * v1) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 2).toNat
  have hu0 : (u0 : Int) = v0 % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 2 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 2 = (u0 : Int) % 2 := hr0_2
  have he1 : (v1 * v1) % 4 = ((u1 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr1_4 hr1_4
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 2).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % 2 = 0) → (((u1 : Int) * (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_111_local1 (v0 v1 : Int) (h0 : v1 % 9 = 0) (h1 : (v1 * v1) % 3 = 0) : (v0 * v1) % 3 = 0 := by
  let u0 := (v0 % 3).toNat
  have hu0 : (u0 : Int) = v0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 3 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 3)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : v1 % 9 = (u1 : Int) % 9 := hr1_9
  have he1 : (v1 * v1) % 3 = ((u1 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr1_3 hr1_3
  have he2 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 9).all (fun u1 => decide (((u1 : Int) % 9 = 0) → (((u1 : Int) * (u1 : Int)) % 3 = 0) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_111 (v0 v1 : Int) (h0 : (v1 * v1) % 12 = 0) (h1 : v0 % 10 = 8) (h2 : v1 % 9 = 0) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_111_local0 v0 v1 (projectMod v0 8 10 2 h1 (by decide)) (projectMod (v1 * v1) 0 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_111_local1 v0 v1 (projectMod v1 0 9 9 h2 (by decide)) (projectMod (v1 * v1) 0 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_111

theorem law_112_local0 (v0 v1 : Int) (h0 : v1 % 8 = 3) (h1 : (v0 * v0) % 4 = 1) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 8 = (u1 : Int) % 8 := hr1_8
  have he1 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 8 = 3) → (((u0 : Int) * (u0 : Int)) % 4 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_112 (v0 v1 : Int) (h0 : (v0 * v0) % 12 = 9) (h1 : (v0 + v1) % 7 = 6) (h2 : v1 % 8 = 3) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_112_local0 v0 v1 (projectMod v1 3 8 8 h2 (by decide)) (projectMod (v0 * v0) 9 12 4 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_112

theorem law_113_local0 (v0 v1 : Int) (h0 : v0 % 8 = 1) (h1 : (v0 + v1) % 4 = 2) : (v0 * v1) % 2 ≠ 0 := by
  let u0 := (v0 % 8).toNat
  have hu0 : (u0 : Int) = v0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 8 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : v0 % 8 = (u0 : Int) % 8 := hr0_8
  have he1 : (v0 + v1) % 4 = ((u0 : Int) + (u1 : Int)) % 4 := mod_sum _ _ _ _ _ hr0_4 hr1_4
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 4).all (fun u1 => decide (((u0 : Int) % 8 = 1) → (((u0 : Int) + (u1 : Int)) % 4 = 2) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_113 (v0 v1 : Int) (h0 : (v0 + v1) % 4 = 2) (h1 : v0 % 8 = 1) (h2 : v1 % 7 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_113_local0 v0 v1 (projectMod v0 1 8 8 h1 (by decide)) (projectMod (v0 + v1) 2 4 4 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_113

theorem law_114_local0 (v0 v1 : Int) (h0 : (v1 * v1) % 2 = 1) (h1 : (v0 * v1) % 8 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : (v1 * v1) % 2 = ((u1 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr1_2 hr1_2
  have he1 : (v0 * v1) % 8 = ((u0 : Int) * (u1 : Int)) % 8 := mod_prod _ _ _ _ _ hr0_8 hr1_8
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide ((((u1 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) * (u1 : Int)) % 8 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_114 (v0 v1 : Int) (h0 : (v0 * v1) % 8 = 1) (h1 : (v1 * v1) % 6 = 1) (h2 : v1 % 7 = 1) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_114_local0 v0 v1 (projectMod (v1 * v1) 1 6 2 h1 (by decide)) (projectMod (v0 * v1) 1 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_114

theorem law_115_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 1) : (v0 * v1) % 3 ≠ 0 := by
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
  have he0 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have he1 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 3).all (fun u0 => (List.range 3).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 3 = 1) → (((u0 : Int) * (u1 : Int)) % 3 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_115 (v0 v1 : Int) (h0 : (v0 * v1) % 3 = 1) (h1 : v0 % 5 = 4) (h2 : v1 % 8 = 2) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_115_local1 v0 v1 (projectMod (v0 * v1) 1 3 3 h0 (by decide))) (projectMod (v0 * v1) 0 6 3 ht (by decide))

#print axioms law_115

theorem law_116_local0 (v0 v1 : Int) (h0 : (v0 + v1) % 4 = 0) (h1 : (v0 * v0) % 4 = 1) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 + v1) % 4 = ((u0 : Int) + (u1 : Int)) % 4 := mod_sum _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he2 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) + (u1 : Int)) % 4 = 0) → (((u0 : Int) * (u0 : Int)) % 4 = 1) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_116 (v0 v1 : Int) (h0 : (v0 * v0) % 12 = 9) (h1 : (v1 * v1) % 11 = 4) (h2 : (v0 + v1) % 12 = 0) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_116_local0 v0 v1 (projectMod (v0 + v1) 0 12 4 h2 (by decide)) (projectMod (v0 * v0) 9 12 4 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_116

theorem law_117_local0 (v0 v1 : Int) (h0 : (v0 * v0) % 4 = 0) : (v0 * v1) % 2 = 0 := by
  let u0 := (v0 % 4).toNat
  have hu0 : (u0 : Int) = v0 % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 4 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 2)]
  have he0 : (v0 * v0) % 4 = ((u0 : Int) * (u0 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr0_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 2).all (fun u1 => decide ((((u0 : Int) * (u0 : Int)) % 4 = 0) → (((u0 : Int) * (u1 : Int)) % 2 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_117_local1 (v0 v1 : Int) (h0 : (v0 * v1) % 9 = 0) (h1 : (v0 * v0) % 3 = 1) : (v0 * v1) % 3 = 0 := by
  let u0 := (v0 % 9).toNat
  have hu0 : (u0 : Int) = v0 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm0 : u0 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu0]
    exact Int.emod_lt_of_pos _ (by decide)
  let u1 := (v1 % 9).toNat
  have hu1 : (u1 : Int) = v1 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hm1 : u1 ∈ List.range 9 := by
    apply List.mem_range.mpr
    apply Int.ofNat_lt.mp
    rw [hu1]
    exact Int.emod_lt_of_pos _ (by decide)
  have hr0_3 : v0 % 3 = (u0 : Int) % 3 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr0_9 : v0 % 9 = (u0 : Int) % 9 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have hr1_3 : v1 % 3 = (u1 : Int) % 3 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 9)]
  have hr1_9 : v1 % 9 = (u1 : Int) % 9 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (9:Int) ∣ 9)]
  have he0 : (v0 * v1) % 9 = ((u0 : Int) * (u1 : Int)) % 9 := mod_prod _ _ _ _ _ hr0_9 hr1_9
  have he1 : (v0 * v0) % 3 = ((u0 : Int) * (u0 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr0_3
  have he2 : (v0 * v1) % 3 = ((u0 : Int) * (u1 : Int)) % 3 := mod_prod _ _ _ _ _ hr0_3 hr1_3
  have hc : (List.range 9).all (fun u0 => (List.range 9).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 9 = 0) → (((u0 : Int) * (u0 : Int)) % 3 = 1) → (((u0 : Int) * (u1 : Int)) % 3 = 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he2]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1)

theorem law_117 (v0 v1 : Int) (h0 : (v0 * v0) % 12 = 4) (h1 : (v0 * v1) % 9 = 0) (h2 : v0 % 11 = 9) : (v0 * v1) % 6 = 0 := by
  have hlocal0 : (v0 * v1) % 2 = 0 := law_117_local0 v0 v1 (projectMod (v0 * v0) 4 12 4 h0 (by decide))
  have hrem0 : ((v0 * v1) % 6) % 2 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 6), hlocal0]
  have hlocal1 : (v0 * v1) % 3 = 0 := law_117_local1 v0 v1 (projectMod (v0 * v1) 0 9 9 h1 (by decide)) (projectMod (v0 * v0) 4 12 3 h0 (by decide))
  have hrem1 : ((v0 * v1) % 6) % 3 = 0 := by rw [Int.emod_emod_of_dvd _ (by decide : (3:Int) ∣ 6), hlocal1]
  have hlo : 0 ≤ (v0 * v1) % 6 := Int.emod_nonneg _ (by decide)
  have hhi : (v0 * v1) % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  omega

#print axioms law_117

theorem law_118_local0 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 3) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr0_4 : v0 % 4 = (u0 : Int) % 4 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 4)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 4)]
  have he0 : (v0 * v1) % 4 = ((u0 : Int) * (u1 : Int)) % 4 := mod_prod _ _ _ _ _ hr0_4 hr1_4
  have he1 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 4).all (fun u0 => (List.range 4).all (fun u1 => decide ((((u0 : Int) * (u1 : Int)) % 4 = 3) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he1]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0)

theorem law_118 (v0 v1 : Int) (h0 : (v0 * v1) % 4 = 3) (h1 : v0 % 3 = 2) (h2 : v1 % 11 = 0) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_118_local0 v0 v1 (projectMod (v0 * v1) 3 4 4 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_118

theorem law_119_local0 (v0 v1 : Int) (h0 : v1 % 4 = 3) (h1 : (v1 * v1) % 2 = 1) (h2 : (v0 - v1) % 8 = 6) : (v0 * v1) % 2 ≠ 0 := by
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
  have hr0_2 : v0 % 2 = (u0 : Int) % 2 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr0_8 : v0 % 8 = (u0 : Int) % 8 := by rw [hu0, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have hr1_2 : v1 % 2 = (u1 : Int) % 2 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (2:Int) ∣ 8)]
  have hr1_4 : v1 % 4 = (u1 : Int) % 4 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (4:Int) ∣ 8)]
  have hr1_8 : v1 % 8 = (u1 : Int) % 8 := by rw [hu1, Int.emod_emod_of_dvd _ (by decide : (8:Int) ∣ 8)]
  have he0 : v1 % 4 = (u1 : Int) % 4 := hr1_4
  have he1 : (v1 * v1) % 2 = ((u1 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr1_2 hr1_2
  have he2 : (v0 - v1) % 8 = ((u0 : Int) - (u1 : Int)) % 8 := mod_diff _ _ _ _ _ hr0_8 hr1_8
  have he3 : (v0 * v1) % 2 = ((u0 : Int) * (u1 : Int)) % 2 := mod_prod _ _ _ _ _ hr0_2 hr1_2
  have hc : (List.range 8).all (fun u0 => (List.range 8).all (fun u1 => decide (((u1 : Int) % 4 = 3) → (((u1 : Int) * (u1 : Int)) % 2 = 1) → (((u0 : Int) - (u1 : Int)) % 8 = 6) → (((u0 : Int) * (u1 : Int)) % 2 ≠ 0)))) = true := by decide
  have ht0 := List.all_eq_true.mp hc u0 hm0
  have ht1 := List.all_eq_true.mp ht0 u1 hm1
  rw [he3]
  exact (of_decide_eq_true ht1) (he0.symm.trans h0) (he1.symm.trans h1) (he2.symm.trans h2)

theorem law_119 (v0 v1 : Int) (h0 : (v0 - v1) % 8 = 6) (h1 : (v1 * v1) % 10 = 5) (h2 : v1 % 4 = 3) : (v0 * v1) % 6 ≠ 0 := by
  intro ht
  exact (law_119_local0 v0 v1 (projectMod v1 3 4 4 h2 (by decide)) (projectMod (v1 * v1) 5 10 2 h1 (by decide)) (projectMod (v0 - v1) 6 8 8 h0 (by decide))) (projectMod (v0 * v1) 0 6 2 ht (by decide))

#print axioms law_119
end RF281CRT
