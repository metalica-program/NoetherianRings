module

public import RingResearch.ACApply

@[expose] public section


/-!
# Realizing the operator relations on the whole field

Scalar multiplication acts in the opposite ring of additive endomorphisms.
X_i is the negative of the i-th derivation in that opposite ring. This is
why the structure coefficient in [X_i,X_j] is on the right of X_j.
-/

noncomputable section
namespace RingResearch.Infinite.Fields
open MulOpposite

variable {F : Type} [Field F]

def coeff (F : Type) [Field F] : F →+* (AddMonoid.End F)ᵐᵒᵖ where
  toFun a := op (AddMonoidHom.mulLeft a)
  map_zero' := unop_injective (AddMonoid.End.ext F fun x => zero_mul x)
  map_one' := unop_injective (AddMonoid.End.ext F fun x => one_mul x)
  map_add' a b := unop_injective (AddMonoid.End.ext F fun x => add_mul a b x)
  map_mul' a b := unop_injective (AddMonoid.End.ext F fun x =>
    show a*b*x = b*(a*x) by rw [mul_comm a b,mul_assoc])

variable (p : Fields F)

def family : Family (AddMonoid.End F)ᵐᵒᵖ F where
  toFields := p
  u := coeff F
  X i := -op (p.Xd i)
  on_field i f := by
    apply unop_injective
    apply AddMonoid.End.ext F
    intro x
    change f * (-(p.Xd i x)) - -(p.Xd i (f*x)) = p.Xd i f*x
    rw [p.leib i f x]; ring
  on_ops i n h := by
    apply unop_injective
    apply AddMonoid.End.ext F
    intro x
    change -(p.Xd n (-(p.Xd i x))) - -(p.Xd i (-(p.Xd n x))) =
      -((p.jet n).g 0 * (p.Xd i (p.h n) * (-(p.Xd n x))))
    rw [map_neg,map_neg,neg_neg,neg_neg,← neg_sub,p.law i n h x]; ring

include p in
theorem result [CharZero F] : Example := by
  let inst : Nontrivial (AddMonoid.End F)ᵐᵒᵖ :=
    ⟨0,1,fun h => zero_ne_one (α := F)
      (congrArg (fun a : (AddMonoid.End F)ᵐᵒᵖ => a.unop 1) h)⟩
  exact p.family.result

end RingResearch.Infinite.Fields
