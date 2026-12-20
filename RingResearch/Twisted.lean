module

public import RingResearch.Frame

@[expose] public section


/-!
# The ring of a normalized, not necessarily invertible, factor system
-/

namespace RingResearch

variable {G H : Type} [AddCommGroup G] [CommRing H] {α : Action G H}

structure Twist (α : Action G H) where
  C : G → G → H
  C_zero : ∀ g, C 0 g = 1
  zero_C : ∀ g, C g 0 = 1
  cocycle : ∀ g h k, C g h * C (g+h) k = α.act g (C h k) * C g (h+k)

namespace Twist
noncomputable section

def Algebra (_ : Twist α) : Type := G →₀ H

variable (D : Twist α)

instance : AddCommGroup D.Algebra := inferInstanceAs (AddCommGroup (G →₀ H))

def single (g : G) (x : H) : D.Algebra := Finsupp.single g x

def asFun (x : D.Algebra) : G →₀ H := x

@[simp] theorem asFun_single (g : G) (x : H) :
    D.asFun (D.single g x) = Finsupp.single g x := rfl

theorem induction {P : D.Algebra → Prop} (x : D.Algebra) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u+v)) (hs : ∀ g b, P (D.single g b)) : P x :=
  Finsupp.induction_linear (motive := P) (D.asFun x) hz ha hs

def mTerm (g : G) : H →+ ((G →₀ H) →+ (G →₀ H)) where
  toFun x := Finsupp.liftAddHom fun h =>
    (Finsupp.singleAddHom (g+h)).comp <|
      (AddMonoidHom.mulRight (D.C g h)).comp <|
        (AddMonoidHom.mulLeft x).comp (α.act g).toAddEquiv.toAddMonoidHom
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add,hx,hy]; exact (map_add _ _ _).symm
    | single h b =>
      rw [Finsupp.liftAddHom_apply_single]
      change Finsupp.single (g+h) (0 * α.act g b * D.C g h) = 0
      rw [zero_mul,zero_mul,Finsupp.single_zero]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add u v hu hv => rw [map_add,hu,hv]; exact (map_add _ _ _).symm
    | single h b =>
      rw [AddMonoidHom.add_apply, Finsupp.liftAddHom_apply_single,
        Finsupp.liftAddHom_apply_single,Finsupp.liftAddHom_apply_single]
      change Finsupp.single (g+h) ((x+y) * α.act g b * D.C g h) =
        Finsupp.single (g+h) (x * α.act g b * D.C g h) +
        Finsupp.single (g+h) (y * α.act g b * D.C g h)
      rw [add_mul,add_mul,Finsupp.single_add]

def multiply : (G →₀ H) →+ (G →₀ H) →+ (G →₀ H) :=
  Finsupp.liftAddHom D.mTerm

instance : Mul D.Algebra where
  mul x y := D.multiply (D.asFun x) (D.asFun y)

instance : One D.Algebra where
  one := D.single 0 1

theorem mul_single (g h : G) (x y : H) :
    D.single g x * D.single h y = D.single (g+h) (x * α.act g y * D.C g h) := by
  change D.multiply (Finsupp.single g x) (Finsupp.single h y) =
    Finsupp.single (g+h) (x * α.act g y * D.C g h)
  rw [multiply, Finsupp.liftAddHom_apply_single,mTerm]
  exact Finsupp.liftAddHom_apply_single _ h y

instance : NonUnitalNonAssocRing D.Algebra where
  zero_mul x := congrArg (fun f : (G →₀ H) →+ (G →₀ H) => f (D.asFun x))
    (map_zero D.multiply)
  mul_zero x := map_zero (D.multiply (D.asFun x))
  left_distrib x y z := map_add (D.multiply (D.asFun x)) (D.asFun y) (D.asFun z)
  right_distrib x y z := congrArg (fun f : (G →₀ H) →+ (G →₀ H) => f (D.asFun z))
    (map_add D.multiply (D.asFun x) (D.asFun y))

theorem assoc_single (g h k : G) (x y z : H) :
    D.single g x * D.single h y * D.single k z =
      D.single g x * (D.single h y * D.single k z) := by
  simp only [D.mul_single, add_assoc, α.act_add, map_mul]
  congr 1
  calc
    _ = x * α.act g y * α.act g (α.act h z) * (D.C g h * D.C (g+h) k) := by ac_rfl
    _ = _ := by rw [D.cocycle]; ac_rfl

theorem assoc (x y z : D.Algebra) : x*y*z=x*(y*z) := by
  induction x using D.induction with
  | hz => simp
  | ha u v hu hv => rw [add_mul,add_mul,hu,hv,add_mul]
  | hs g a =>
    induction y using D.induction with
    | hz => simp
    | ha u v hu hv => rw [mul_add,add_mul,hu,hv,add_mul,mul_add]
    | hs h b =>
      induction z using D.induction with
      | hz => simp
      | ha u v hu hv => rw [mul_add,hu,hv,mul_add,mul_add]
      | hs k c => exact D.assoc_single _ _ _ _ _ _

instance : Ring D.Algebra where
  mul_assoc := D.assoc
  one_mul x := by
    change D.single 0 1 * x = x
    induction x using D.induction with
    | hz => rw [mul_zero]
    | ha u v hu hv => rw [mul_add,hu,hv]
    | hs g b => rw [D.mul_single,D.C_zero,one_mul,mul_one,zero_add,α.act_zero]
  mul_one x := by
    change x * D.single 0 1 = x
    induction x using D.induction with
    | hz => rw [zero_mul]
    | ha u v hu hv => rw [add_mul,hu,hv]
    | hs g b => rw [D.mul_single,D.zero_C,map_one,mul_one,mul_one,add_zero]

def frame : Frame α D.Algebra where
  C := D.C
  C_zero := D.C_zero
  zero_C := D.zero_C
  term := D.single
  coeff g := Finsupp.applyAddHom g
  ext := fun {_ _} h => Finsupp.ext h
  finite x := ⟨(D.asFun x).support,fun _ h => Finsupp.notMem_support_iff.mp h⟩
  same _ _ := Finsupp.single_eq_same
  other := fun hne _ => Finsupp.single_eq_of_ne hne
  one := rfl
  mul := D.mul_single

end
end Twist
end RingResearch
