module

public import RingResearch.NHOrdinary
public import RingResearch.NHSpectrum
public import RingResearch.NHBound
public import RingResearch.NHReflect
public import RingResearch.NHSeparation

@[expose] public section


/-!
# A domain separating questions 4a and 4b, also satisfying 4c

The two-sided prime ideals in the DCC, finite height and height-one
clauses use ordinary primeness (see Height.ordinary_iff_product).
-/

namespace RingResearch
open Height Height.Nagata

theorem problem4b_separation :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
    ∃ P : Ideal R, Ordinary P ∧ P.IsMaximal ∧
      (∃ (k : Type) (_ : Field k) (φ : R →+* k), Function.Surjective φ ∧ RingHom.ker φ = P) ∧
      Tall P ∧ ¬ FiniteHeight P ∧
      (∀ Q : Ideal R, Ordinary Q → Q ≠ P → FiniteHeight Q) ∧
      (∀ Q : Ideal R, Ordinary Q → Q.IsPrime) ∧
      PrimeDCC R ∧
      (∀ Q : Ideal R, Ordinary Q → Q ≠ ⊥ → ∃ I ≤ Q, HeightOne I) := by
  let _ := natAction (σ u u_ne)
  let E := standard (σ u u_ne)
  let D := diagonal u u_ne w_inj w_ne
  let S := D.sep
  have := E.domain
  have ht := E.tall S (blocks u u_ne)
  have hb := E.ordinary_bound S (E.height_bound (ordinary_comap E) (contraction_strict E))
  have hd := dcc_except_one (RingHom.ker (E.aug S)) hb
  refine ⟨E.small S,inferInstance,inferInstance,E.left_noeth S,E.right_noeth S D.inverse.sep,
    RingHom.ker (E.aug S),ordinary_of_complete inferInstance (RingHom.ker_isPrime _),
    RingHom.ker_isMaximal_of_surjective _ (E.aug_surj S),
    ⟨K,inferInstance,E.aug S,E.aug_surj S,rfl⟩,ht,tall_infinite ht,hb,
    E.ordinary_complete S (Nagata.ordinary_complete E),hd,height_one_below hd⟩

end RingResearch
