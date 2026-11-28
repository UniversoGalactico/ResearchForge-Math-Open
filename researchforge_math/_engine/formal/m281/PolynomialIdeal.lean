import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace RF281Ideal
theorem identity_0_0 (x0 x1 : Int) : ((1 : Int) * (((-1 : Int) * ((x1 ^ 2))) + ((1 : Int) * ((x0 ^ 2))))) = (((1 : Int) * (1 : Int) * (((1 : Int) * (x1)) + ((1 : Int) * (x0))) * (((-1 : Int) * (x1)) + ((1 : Int) * (x0))))) := by
  grind
#print axioms identity_0_0
theorem divisibility_0 (m x0 x1 : Int) (h0 : m ^ 1 ∣ (((1 : Int) * (x1)) + ((1 : Int) * (x0)))) (h1 : m ^ 1 ∣ (((-1 : Int) * (x1)) + ((1 : Int) * (x0)))) : m ^ 2 ∣ (((-1 : Int) * ((x1 ^ 2))) + ((1 : Int) * ((x0 ^ 2)))) := by
  let f0 : Int := (((1 : Int) * (x1)) + ((1 : Int) * (x0)))
  have hh0 : m ^ 1 ∣ f0 := h0
  obtain ⟨u0, hu0⟩ := hh0
  let f1 : Int := (((-1 : Int) * (x1)) + ((1 : Int) * (x0)))
  have hh1 : m ^ 1 ∣ f1 := h1
  obtain ⟨u1, hu1⟩ := hh1
  have ht0 : ((1 : Int) * (1 : Int) * f0 * f1) = m ^ 2 * ((1 : Int) * (1 : Int) * m ^ 0 * u0 * u1) := by
    calc
      ((1 : Int) * (1 : Int) * f0 * f1) = ((1 : Int) * (1 : Int) * (m ^ 1 * u0) * f1) := congrArg (fun z : Int => ((1 : Int) * (1 : Int) * z * f1)) hu0
      _ = ((1 : Int) * (1 : Int) * (m ^ 1 * u0) * (m ^ 1 * u1)) := congrArg (fun z : Int => ((1 : Int) * (1 : Int) * (m ^ 1 * u0) * z)) hu1
      _ = m ^ 2 * ((1 : Int) * (1 : Int) * m ^ 0 * u0 * u1) := by grind
  refine ⟨(((1 : Int) * (1 : Int) * m ^ 0 * u0 * u1)), ?_⟩
  calc
    (((-1 : Int) * ((x1 ^ 2))) + ((1 : Int) * ((x0 ^ 2)))) = (((1 : Int) * (1 : Int) * f0 * f1)) := by
      dsimp [f0, f1]
      <;> grind
    _ = ((m ^ 2 * ((1 : Int) * (1 : Int) * m ^ 0 * u0 * u1))) := congrArg (fun z : Int => (z)) ht0
    _ = m ^ 2 * (((1 : Int) * (1 : Int) * m ^ 0 * u0 * u1)) := by grind
#print axioms divisibility_0
theorem identity_2_0 (x0 : Int) : ((2 : Int) * (((1 : Int) * (x0)))) = (((1 : Int) * (1 : Int) * (((2 : Int) * (x0))))) := by
  grind
#print axioms identity_2_0
theorem identity_3_0 (x0 : Int) : ((6 : Int) * (((1 : Int) * (x0)))) = (((1 : Int) * (1 : Int) * (((6 : Int) * (x0))))) := by
  grind
#print axioms identity_3_0
theorem identity_4_0 (x0 x1 : Int) : ((1 : Int) * (((2 : Int) * (x0 * (x1 ^ 2))) + ((1 : Int) * ((x0 ^ 2) * x1)))) = (((1 : Int) * (x0) * (((1 : Int) * (x0))) * (((1 : Int) * (x1)))) + ((2 : Int) * (x1) * (((1 : Int) * (x0))) * (((1 : Int) * (x1))))) := by
  grind
#print axioms identity_4_0
theorem divisibility_4 (m x0 x1 : Int) (h0 : m ^ 1 ∣ (((1 : Int) * (x0)))) (h1 : m ^ 1 ∣ (((1 : Int) * (x1)))) : m ^ 2 ∣ (((2 : Int) * (x0 * (x1 ^ 2))) + ((1 : Int) * ((x0 ^ 2) * x1))) := by
  let f0 : Int := (((1 : Int) * (x0)))
  have hh0 : m ^ 1 ∣ f0 := h0
  obtain ⟨u0, hu0⟩ := hh0
  let f1 : Int := (((1 : Int) * (x1)))
  have hh1 : m ^ 1 ∣ f1 := h1
  obtain ⟨u1, hu1⟩ := hh1
  have ht0 : ((1 : Int) * (x0) * f0 * f1) = m ^ 2 * ((1 : Int) * (x0) * m ^ 0 * u0 * u1) := by
    calc
      ((1 : Int) * (x0) * f0 * f1) = ((1 : Int) * (x0) * (m ^ 1 * u0) * f1) := congrArg (fun z : Int => ((1 : Int) * (x0) * z * f1)) hu0
      _ = ((1 : Int) * (x0) * (m ^ 1 * u0) * (m ^ 1 * u1)) := congrArg (fun z : Int => ((1 : Int) * (x0) * (m ^ 1 * u0) * z)) hu1
      _ = m ^ 2 * ((1 : Int) * (x0) * m ^ 0 * u0 * u1) := by grind
  have ht1 : ((2 : Int) * (x1) * f0 * f1) = m ^ 2 * ((2 : Int) * (x1) * m ^ 0 * u0 * u1) := by
    calc
      ((2 : Int) * (x1) * f0 * f1) = ((2 : Int) * (x1) * (m ^ 1 * u0) * f1) := congrArg (fun z : Int => ((2 : Int) * (x1) * z * f1)) hu0
      _ = ((2 : Int) * (x1) * (m ^ 1 * u0) * (m ^ 1 * u1)) := congrArg (fun z : Int => ((2 : Int) * (x1) * (m ^ 1 * u0) * z)) hu1
      _ = m ^ 2 * ((2 : Int) * (x1) * m ^ 0 * u0 * u1) := by grind
  refine ⟨(((1 : Int) * (x0) * m ^ 0 * u0 * u1) + ((2 : Int) * (x1) * m ^ 0 * u0 * u1)), ?_⟩
  calc
    (((2 : Int) * (x0 * (x1 ^ 2))) + ((1 : Int) * ((x0 ^ 2) * x1))) = (((1 : Int) * (x0) * f0 * f1) + ((2 : Int) * (x1) * f0 * f1)) := by
      dsimp [f0, f1]
      <;> grind
    _ = ((m ^ 2 * ((1 : Int) * (x0) * m ^ 0 * u0 * u1)) + ((2 : Int) * (x1) * f0 * f1)) := congrArg (fun z : Int => (z + ((2 : Int) * (x1) * f0 * f1))) ht0
    _ = ((m ^ 2 * ((1 : Int) * (x0) * m ^ 0 * u0 * u1)) + (m ^ 2 * ((2 : Int) * (x1) * m ^ 0 * u0 * u1))) := congrArg (fun z : Int => ((m ^ 2 * ((1 : Int) * (x0) * m ^ 0 * u0 * u1)) + z)) ht1
    _ = m ^ 2 * (((1 : Int) * (x0) * m ^ 0 * u0 * u1) + ((2 : Int) * (x1) * m ^ 0 * u0 * u1)) := by grind
#print axioms divisibility_4
theorem identity_5_0 (x0 : Int) : ((1 : Int) * (0 : Int)) = (0 : Int) := by
  grind
#print axioms identity_5_0
theorem divisibility_5 (m x0 : Int)  : m ^ 2 ∣ (0 : Int) := by
  refine ⟨(0 : Int), ?_⟩
  calc
    (0 : Int) = (0 : Int) := by
      grind
    _ = m ^ 2 * (0 : Int) := by grind
#print axioms divisibility_5
end RF281Ideal
