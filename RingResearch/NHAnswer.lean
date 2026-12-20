module

public import RingResearch.NHFinite
public import RingResearch.NHFlags
public import Mathlib.Algebra.Field.Rat

@[expose] public section


/-!
# A two-sided Noetherian domain with a maximal ideal of infinite height

The same proper two-sided completely prime ideal P, with field quotient,
is above strictly increasing chains of completely prime ideals of every
finite length, each starting at zero. This asserts no infinite branch.
-/

noncomputable section
namespace RingResearch.Height
open MulOpposite

def Witness (k : Type) [Field k] : Prop :=
  ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧
    IsNoetherianRing Rᵐᵒᵖ ∧ ∃ φ : R →+* k, Function.Surjective φ ∧
      (RingHom.ker φ).IsTwoSided ∧ (RingHom.ker φ).IsPrime ∧
      (RingHom.ker φ).IsMaximal ∧ Tall (RingHom.ker φ)

theorem from_diagonal {k H ι : Type} [Field k] [CommRing H] [IsDomain H] [Algebra k H]
    [IsNoetherianRing H] {σ : RingAut H} (D : Diagonal k ι σ) (b : Blocks σ) :
    Witness k := by
  let _ := natAction σ
  let E := standard σ
  have := E.domain
  refine ⟨E.small D.sep,inferInstance,inferInstance,E.left_noeth D.sep,
    E.right_noeth D.sep D.inverse.sep,E.aug D.sep,E.aug_surj D.sep,
    inferInstance,RingHom.ker_isPrime _,?_,E.tall D.sep b⟩
  exact RingHom.ker_isMaximal_of_surjective _ (E.aug_surj D.sep)

namespace Nagata
open MvPolynomial

abbrev K := FractionRing (B ℚ)
def embed : B ℚ →+* K := algebraMap _ _
def u (i : Idx) := embed (X i)

theorem emb_inj : Function.Injective embed := IsFractionRing.injective _ _

theorem u_ne (i : Idx) : u i ≠ 0 := fun h => X_ne_zero i (emb_inj (h.trans (map_zero _).symm))

theorem weights (d : Exp) : wt u d = embed (monomial d 1) := by
  rw [monomial_eq,map_one,one_mul,map_finsuppProd]
  simp only [wt,u,map_pow]

theorem w_inj : Function.Injective (wt u) := by
  intro d e he
  rw [weights,weights] at he
  exact monomial_left_injective one_ne_zero (emb_inj he)

theorem w_ne (d : Exp) : wt u d ≠ 0 := by
  rw [weights,ne_eq,map_eq_zero_iff _ emb_inj,monomial_eq_zero]
  exact one_ne_zero

theorem witness : Witness K :=
  from_diagonal (diagonal u u_ne w_inj w_ne) (blocks u u_ne)

end Nagata
end RingResearch.Height

namespace RingResearch
open Height MulOpposite

theorem problem4b :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ IsNoetherianRing R ∧
      IsNoetherianRing Rᵐᵒᵖ ∧ ∃ (P : Ideal R), P.IsTwoSided ∧ P.IsPrime ∧
        P.IsMaximal ∧ (∃ (k : Type) (_ : Field k) (φ : R →+* k),
          Function.Surjective φ ∧ RingHom.ker φ = P) ∧
        ∀ n : ℕ, ∃ Q : Fin (n+1) → Ideal R, StrictMono Q ∧ Q 0 = ⊥ ∧
          ∀ i, (Q i).IsTwoSided ∧ (Q i).IsPrime ∧ Q i < P := by
  obtain ⟨R,ring,dom,left,right,φ,surj,two,prime,maximal,tall⟩ := Nagata.witness
  exact ⟨R,ring,dom,left,right,_,two,prime,maximal,⟨_,_,φ,surj,rfl⟩,tall⟩

end RingResearch
