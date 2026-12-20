module

public import RingResearch.NHAnswer
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Order.OrderIsoNat

@[expose] public section


/-!
# Descending chains of primes and minimal elements

The height theorem applies only to the commutative coefficient ring.
In the second lemma the predicate can, for example, specify the nonzero
two-sided prime ideals of a possibly noncommutative ring.
-/

namespace RingResearch.Height

theorem comm_dcc {H : Type} [CommRing H] [IsNoetherianRing H]
    (f : ℕ → Ideal H) (hf : StrictAnti f) (hp : ∀ i, (f i).IsPrime) : False := by
  apply not_strictAnti_of_wellFoundedLT (fun i => (f i).height)
  intro i j hij
  have := hp i
  have := hp j
  exact Ideal.height_strict_mono_of_isPrime_of_isPrime (hf hij)

/-- A descending chain condition on the elements satisfying P yields
a minimal such element below any prescribed one. -/
theorem minimal_of_dcc {α : Type*} [PartialOrder α] (P : α → Prop)
    (dcc : ∀ f : ℕ → α, StrictAnti f → (∀ i, P (f i)) → False)
    {x : α} (hx : P x) : ∃ y ≤ x, P y ∧ ∀ z < y, ¬ P z := by
  by_contra h
  let Y := {y : α // y ≤ x ∧ P y}
  have : NoMinOrder Y := by
    constructor
    intro y
    by_contra hmin
    apply h
    refine ⟨y.val, y.property.1, y.property.2, ?_⟩
    intro z hz hp
    exact hmin ⟨⟨z, hz.le.trans y.property.1, hp⟩, hz⟩
  obtain ⟨f, hf, _⟩ := Nat.exists_strictAnti' (⟨x, le_rfl, hx⟩ : Y)
  exact dcc (fun i => (f i).val) (fun _ _ hij => hf hij) (fun i => (f i).property.2)

end RingResearch.Height
