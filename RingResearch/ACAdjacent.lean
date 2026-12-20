module

public import RingResearch.ACRetract

@[expose] public section


/-!
# A least nonzero idempotent ideal in a Noetherian factor

For J < K with K/J contained in every nonzero ideal of R/J, take
a maximal proper left submodule L of K containing J. The simple
module K/L has annihilator J, since K^2 = K rules out a larger one.
-/

namespace RingResearch.Infinite
open MulOpposite

variable {R : Type} [Ring R]

def fromLeft (J : Ideal R) [J.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {x | x.unop ∈ J}
  zero_mem' := J.zero_mem
  add_mem' := fun ha hb => J.add_mem ha hb
  smul_mem' a _ hx := J.mul_mem_right a.unop hx

instance fromLeft_two (J : Ideal R) [J.IsTwoSided] : (fromLeft J).IsTwoSided where
  mul_mem_of_left b ha := J.mul_mem_left b.unop ha

def fromRight (J : Ideal Rᵐᵒᵖ) [J.IsTwoSided] : Ideal R where
  carrier := {x | op x ∈ J}
  zero_mem' := J.zero_mem
  add_mem' := fun ha hb => J.add_mem ha hb
  smul_mem' a _ hx := J.mul_mem_right (op a) hx

instance fromRight_two (J : Ideal Rᵐᵒᵖ) [J.IsTwoSided] : (fromRight J).IsTwoSided where
  mul_mem_of_left b ha := J.mul_mem_left (op b) ha

structure Adjacent (J K : Ideal R) : Prop where
  less : J < K
  hit : ∀ H : Ideal R, H.IsTwoSided → J < H → K ≤ H
  idem : K ≤ K * K

namespace Adjacent
variable {J K : Ideal R} [J.IsTwoSided] (a : Adjacent J K)
include a

theorem rev [K.IsTwoSided] : Adjacent (fromLeft J) (fromLeft K) where
  less := lt_of_le_not_ge (fun _ hx => a.less.le hx)
    (fun e => a.less.not_ge (fun x hx => e (show op x ∈ fromLeft K from hx)))
  hit H _ h := by
    have hh : J < fromRight H := lt_of_le_not_ge
      (fun x hx => h.le (show op x ∈ fromLeft J from hx))
      (fun e => h.not_ge (fun x hx => e (show x.unop ∈ fromRight H from hx)))
    exact fun _ hx => a.hit (fromRight H) inferInstance hh hx
  idem := by
    have le : K * K ≤ fromRight (fromLeft K * fromLeft K) := by
      apply Ideal.mul_le.mpr
      intro x hx y hy
      change op (x*y) ∈ fromLeft K * fromLeft K
      rw [op_mul]
      exact Ideal.mul_mem_mul hy hx
    exact fun _ hx => le (a.idem hx)

theorem primitive [IsNoetherianRing R] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      IsSimpleModule R M ∧ Module.annihilator R M = J := by
  have : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  obtain ⟨L,hL⟩ := exists_maximal_of_wellFoundedGT (fun I : Ideal R => J ≤ I ∧ I < K)
    ⟨J,le_rfl,a.less⟩
  have cov : L ⋖ K := ⟨hL.1.2, fun I l k =>
    l.not_ge (hL.le_of_ge ⟨hL.1.1.trans l.le,k⟩ l.le)⟩
  let V : Submodule R K := Submodule.comap K.subtype L
  let M := K ⧸ V
  have simple : IsSimpleModule R M := (covBy_iff_quot_is_simple cov.le).mp cov
  refine ⟨M,inferInstance,inferInstance,simple,?_⟩
  have le : J ≤ Module.annihilator R M := by
    intro x hx
    apply Module.mem_annihilator.mpr
    intro y
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective V y
    rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
    exact hL.1.1 (J.mul_mem_right z.val hx)
  rcases le.eq_or_lt with e|h
  · exact e.symm
  · have hk := a.hit (Module.annihilator R M) inferInstance h
    have bad : K*K ≤ L := by
      refine Ideal.mul_le.mpr (fun x hx y hy => ?_)
      let z : K := ⟨y,hy⟩
      have he := Module.mem_annihilator.mp (hk hx) (Submodule.Quotient.mk z : M)
      rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero] at he
      exact he
    exact (hL.1.2.not_ge (a.idem.trans bad)).elim

end Adjacent
end RingResearch.Infinite
