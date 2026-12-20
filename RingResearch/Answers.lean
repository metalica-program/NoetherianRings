module

public import RingResearch.Domain

@[expose] public section


/-!
# Two-sided noetherian domains with unequal Krull dimensions

Here the poset of left ideals of A is the submodule lattice of the
left regular module. Right ideals use the opposite ring. All dimensions
are stated directly using the descending-chain definition in Deviation.
-/

namespace RingResearch

open Model

def Realizes (l r : Ord) : Prop :=
  ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
    ExactDev l (Ideal A) ∧ ExactDev r (Ideal Aᵐᵒᵖ)

theorem realizes_of_listing {P : Type} [PartialOrder P] (p : Listing P)
    {a : Ord} (ha : WellFoundedGT (Ups P)) (hd : ExactDev a (Ups P)) :
    Realizes 2 (a+1) := by
  have h := (twisted p).frame.formula roots Bits.levels p (law p) ha hd
  exact ⟨RingOf p, inferInstance, domain p, h⟩

theorem two_three : Realizes 2 3 := by
  obtain ⟨p⟩ := Listing.grid2
  have hd : ExactDev 2 (Ups (Grid 2)) := by simpa using Grid.dimension 2
  have h := realizes_of_listing p (Grid.acc 2) hd
  exact h

theorem two_omega_succ : Realizes 2 (Ordinal.omega0 + 1) := by
  obtain ⟨p⟩ := Listing.layers
  exact realizes_of_listing p Layers.acc Layers.dimension

def idealPull {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) : Ideal B ↪o Ideal A := by
  let F (I : Ideal B) : Ideal A :=
    { carrier := {x | e x ∈ I}
      zero_mem' := by change e 0 ∈ I; rw [map_zero]; exact I.zero_mem
      add_mem' := by
        intro x y hx hy
        change e (x+y) ∈ I
        rw [map_add]
        exact I.add_mem hx hy
      smul_mem' := by
        intro r x hx
        change e (r*x) ∈ I
        rw [map_mul]
        exact I.mul_mem_left _ hx }
  refine OrderEmbedding.ofMapLEIff F ?_
  intro I J
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact h (show x ∈ F I from hy)
  · exact fun h _ hx => h hx

theorem Realizes.flip {l r : Ord} (h : Realizes l r) : Realizes r l := by
  obtain ⟨A,_,hd,hl,hr,h₁,h₂⟩ := h
  let e := RingEquiv.opOp A
  have ha : WellFoundedGT (Ideal A) := isNoetherian_iff.mp (isNoetherianRing_iff.mp hl)
  have hn : IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ :=
    isNoetherianRing_iff.mpr (isNoetherian_iff.mpr (idealPull e).wellFoundedGT)
  exact ⟨Aᵐᵒᵖ,inferInstance,inferInstance,hr,hn,h₂,h₁.transfer (idealPull e) (idealPull e.symm)⟩

theorem omega_succ_two : Realizes (Ordinal.omega0 + 1) 2 := two_omega_succ.flip

/-- Problem 5: finite dimensions already differ. -/
theorem problem5 :
    ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
      ExactDev 2 (Ideal A) ∧ ExactDev 3 (Ideal Aᵐᵒᵖ) ∧ ¬Dev 2 (Ideal Aᵐᵒᵖ) := by
  obtain ⟨A,_,hd,hl,hr,ha,hb⟩ := two_three
  have hlt : (2 : Ord) < 3 := by simpa using (Nat.cast_lt (α := Ord)).mpr (by decide : 2 < 3)
  exact ⟨A,_,hd,hl,hr,ha,hb,fun h => hb.2 (.inr ⟨2,hlt,h⟩)⟩

/-- (T): the right dimension is 2 but the left has no finite bound. -/
theorem transfer_fails :
    ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
      ExactDev 2 (Ideal Aᵐᵒᵖ) ∧ ExactDev (Ordinal.omega0+1) (Ideal A) ∧
      ∀ n : ℕ, ¬Dev n (Ideal A) := by
  obtain ⟨A,_,hd,hl,hr,ha,hb⟩ := omega_succ_two
  refine ⟨A,_,hd,hl,hr,hb,ha,?_⟩
  intro n h
  have hlt : (n : Ord) < Ordinal.omega0 + 1 :=
    (Ordinal.natCast_lt_omega0 n).trans (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ _)
  exact ha.2 (.inr ⟨n,hlt,h⟩)

end RingResearch
