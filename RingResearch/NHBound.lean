module

public import RingResearch.NHOrder
public import RingResearch.NHBridge

@[expose] public section


/-!
# Finite height of each prime of the skew polynomial ring

Contraction reflects strict inclusion separately on the two strata
distinguished by membership of X. A chain crosses between them at most once.
-/

namespace RingResearch.Height.Poly

variable {H T : Type} [CommRing H] [Ring T] {σ : RingAut H}
    (E : Poly σ T) [IsNoetherianRing H]

theorem height_bound
    (hprime : ∀ J : Ideal T, Ordinary J → (J.comap E.C).IsPrime)
    (hstrict : ∀ U V : Ideal T, Ordinary U → Ordinary V → U < V →
      (E.X ∈ U ↔ E.X ∈ V) → U.comap E.C < V.comap E.C) :
    ∀ J : Ideal T, Ordinary J → ∃ N : ℕ, ∀ n : ℕ, ∀ f : Fin (n+1) → Ideal T,
      StrictMono f → (∀ i, Ordinary (f i)) → (∀ i, f i ≤ J) → n ≤ N := by
  classical
  let r (U : Ideal T) := (U.comap E.C).height.toNat + if E.X ∈ U then 1 else 0
  have step {U V : Ideal T} (hu : Ordinary U) (hv : Ordinary V) (lt : U < V) :
      r U < r V := by
    have := hprime U hu
    have := hprime V hv
    have fu : (U.comap E.C).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have fv : (V.comap E.C).height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    by_cases h : E.X ∈ U ↔ E.X ∈ V
    · have ht := Ideal.height_strict_mono_of_isPrime_of_isPrime (hstrict U V hu hv lt h)
      have hn : (U.comap E.C).height.toNat < (V.comap E.C).height.toNat := by
        apply (Nat.cast_lt (α := ENat)).mp
        rwa [ENat.natCast_toNat fu, ENat.natCast_toNat fv]
      simp only [r,h]
      exact Nat.add_lt_add_right hn _
    · have xu : E.X ∉ U := fun hx => h ⟨fun _ => lt.le hx, fun _ => hx⟩
      have xv : E.X ∈ V := by
        by_contra hn
        exact h ⟨fun hx => lt.le hx, fun hx => (hn hx).elim⟩
      have lc : U.comap E.C ≤ V.comap E.C := Ideal.comap_mono lt.le
      have hn := ENat.toNat_le_toNat (Ideal.height_mono lc) fv
      simpa only [r, ite_eq_right xu, ite_eq_left xv, Nat.add_zero] using Nat.lt_succ_of_le hn
  intro J hj
  refine ⟨r J, ?_⟩
  intro n f hf hp le
  have lower (k : ℕ) (hk : k < n+1) : k ≤ r (f ⟨k,hk⟩) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h : k < n+1 := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih h) (step (hp ⟨k,h⟩) (hp ⟨k+1,hk⟩)
        (hf (show (⟨k,h⟩ : Fin (n+1)) < ⟨k+1,hk⟩ from k.lt_succ_self))))
  let i : Fin (n+1) := ⟨n,n.lt_succ_self⟩
  apply (lower n n.lt_succ_self).trans
  change r (f i) ≤ r J
  rcases (le i).eq_or_lt with he | hl
  · exact le_of_eq (congrArg r he)
  · exact (step (hp i) hj hl).le

end RingResearch.Height.Poly
