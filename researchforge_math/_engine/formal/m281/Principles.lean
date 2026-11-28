import Init

namespace RF281

-- The model-independent observational no-go theorem.
theorem collision_refutes_every_function {X V Y : Type}
    (observe : X → V) (property : X → Y) (a b : X)
    (same : observe a = observe b) (opposite : property a ≠ property b) :
    ¬ ∃ f : V → Y, ∀ x, f (observe x) = property x := by
  intro h
  obtain ⟨f, hf⟩ := h
  apply opposite
  calc
    property a = f (observe a) := (hf a).symm
    _ = f (observe b) := congrArg f same
    _ = property b := hf b

-- Nonempty products (e.g. bitwise meets of local truth patterns) stay in a closed set.
theorem fold_closed {X : Type} (combine : X → X → X) (allowed : X → Prop)
    (closed : ∀ a b, allowed a → allowed b → allowed (combine a b))
    (start : X) (hstart : allowed start) (tail : List X)
    (htail : ∀ x, x ∈ tail → allowed x) :
    allowed (tail.foldl combine start) := by
  induction tail generalizing start with
  | nil => exact hstart
  | cons x xs ih =>
    apply ih (combine start x)
    · exact closed start x hstart (htail x (by simp))
    · intro y hy
      exact htail y (by simp [hy])

-- Arithmetic slice of GTRE T6 for m=q*p, q,p distinct odd primes.
-- The equivalence of this predicate with graceful root-zero labelings is NOT
-- asserted as a Lean result here; it is the pre-existing mathematical T6 bridge.
def allowedOdd (q p k : Int) : Prop :=
    q - 2 ≤ k ∧ k ≤ p + q - 3 ∧ k % 2 = 1

theorem hybrid_arithmetic_slice (q p L : Int)
    (hq : q ≥ 7) (hp : p > 2*q + 2*L + 10) (hL : L ≥ 4)
    (hqodd : q % 2 = 1) (hpodd : p % 2 = 1) (hLeven : L % 2 = 0)
    (b : Int) (hbeven : b % 2 = 0) :
    (allowedOdd q p (p + q - 5) ∨ allowedOdd q p b) ∧
    ¬ (allowedOdd q p (p + q - 5 + L) ∨ allowedOdd q p (b - L)) := by
  constructor
  · left
    unfold allowedOdd
    omega
  · intro h
    rcases h with h | h <;> unfold allowedOdd at h <;> omega

-- Slice m=2p: below the exceptional top two leaf counts the T6 predicate is parity.
def allowedTwoPrime (p k : Int) : Prop :=
  (0 ≤ k ∧ k ≤ p - 1 ∧ k % 2 = 0) ∨ (p - 2 ≤ k ∧ k ≤ p - 1)

theorem prime_slice_parity (p a : Int) (_hp : p ≥ 5) (ha : 1 ≤ a) (hb : a ≤ p - 3) :
    (allowedTwoPrime p a ∨ allowedTwoPrime p (2*p-2-a)) ↔ a % 2 = 0 := by
  unfold allowedTwoPrime
  omega

#print axioms collision_refutes_every_function
#print axioms fold_closed
#print axioms hybrid_arithmetic_slice
#print axioms prime_slice_parity
end RF281
