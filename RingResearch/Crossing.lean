module

public import RingResearch.Frame
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section


/-!
# Intersection of a nonzero ideal with the coefficient ring

Projection away from the identity component has smaller rank at a finite
stage. Injectivity of right multiplication gives a nonzero scalar.
-/

namespace RingResearch.Frame

variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A]
  {α : Action G H} (E : Frame α A)

noncomputable def build (U : Finset G) (v : U → H) : A :=
  ∑ g : U, E.term g.val (v g)

theorem coeff_build (U : Finset G) (v : U → H) (g : U) :
    E.coeff g.val (E.build U v) = v g := by
  classical
  rw [build, map_sum, Fintype.sum_eq_single g (fun h hne =>
    E.other (show g.val ≠ h.val from fun he => hne (Subtype.ext he.symm)) _), E.same]

theorem build_add (U : Finset G) (v w : U → H) :
    E.build U (v+w) = E.build U v + E.build U w := by
  simp only [build, Pi.add_apply, E.term_add, Finset.sum_add_distrib]

theorem build_smul (U : Finset G) (b : H) (v : U → H) :
    E.build U (b • v) = E.scalar b * E.build U v := by
  simp only [build, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, E.scalar_term]

theorem build_support (U : Finset G) (hu : ∀ g ∈ U, ∀ h ∈ U, g+h ∈ U)
    (x : A) (hx : ∀ g, g ∉ U → E.coeff g x = 0) (v : U → H) (k : G) (hk : k ∉ U) :
    E.coeff k (E.build U v * x) = 0 := by
  rw [build, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro g _
  rw [← E.expand x U hx, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro h hh
  rw [E.mul]
  exact E.other (show k ≠ g.val+h from fun he => hk (he ▸ hu _ g.property h hh)) _

noncomputable def reduced (U : Finset G) (x : A) :
    (U → H) →ₗ[H] {i : U // i.val ≠ 0} → H where
  toFun v i := E.coeff i.val.val (E.build U v * x)
  map_add' v w := by
    funext i
    rw [E.build_add,add_mul,map_add]
    rfl
  map_smul' b v := by
    funext i
    rw [E.build_smul,mul_assoc,E.coeff_scalar]
    rfl

theorem crossing [Binary G] [Nontrivial H] [IsDomain A] (I : Ideal A) (hi : I ≠ ⊥) :
    ∃ b : H, b ≠ 0 ∧ E.scalar b ∈ I := by
  classical
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff I).mp hi
  obtain ⟨s,hs⟩ := E.finite x
  obtain ⟨U,hsub,hzero,hu⟩ := Binary.closure s
  have hs' : ∀ g, g ∉ U → E.coeff g x = 0 := fun g hg => hs g fun h => hg (hsub h)
  let F := E.reduced U x
  have hni : ¬Function.Injective F := fun hinj =>
    (Fintype.card_subtype_lt (p := fun i : U => i.val ≠ 0)
      (x := ⟨0,hzero⟩) (fun h => h rfl)).not_ge (card_le_of_injective H F hinj)
  rw [injective_iff_map_eq_zero] at hni
  obtain ⟨v,hv⟩ := not_forall.mp hni
  obtain ⟨hF,hv⟩ := not_imp.mp hv
  let y := E.build U v * x
  have hscalar : E.scalar (E.coeff 0 y) = y := by
    apply E.ext
    intro g
    change E.coeff g (E.term 0 _) = _
    by_cases hg : g = 0
    · subst g; rw [E.same]
    rw [E.other hg]
    by_cases hgU : g ∈ U
    · exact (congrFun hF ⟨⟨g,hgU⟩,hg⟩).symm
    · exact (E.build_support U hu x hs' v g hgU).symm
  refine ⟨E.coeff 0 y,?_, hscalar.symm ▸ I.mul_mem_left (E.build U v) hx⟩
  intro h
  have hz : y = 0 := by rw [← hscalar,h,map_zero]
  have hz' : E.build U v = 0 :=
    mul_right_cancel₀ hne (show E.build U v * x = 0 * x by rw [zero_mul]; exact hz)
  exact hv (funext fun g => by rw [← E.coeff_build U v g,hz',map_zero]; rfl)

end RingResearch.Frame
