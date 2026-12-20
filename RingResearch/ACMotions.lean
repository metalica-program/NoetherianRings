module

public import RingResearch.ACMachine

@[expose] public section


/-!
# Checking the motion in both orientations
-/

noncomputable section
namespace RingResearch.Infinite
open MulOpposite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {T Z : A}
  {B E : Subring A} {i n : ℕ}

namespace Fields
variable (p : Fields F) {r : Chart u (p.K n) (p.K (n+1)) T B E}

theorem track (v : ∀ f, br (u f) T = u (p.Xd n f)) : Track r (p.jet n) where
  vert i := by rw [v,p.jet_vert]
  stay f hf := by rw [v]; exact scalar.mk (p.deriv n _ f hf)
  low k f hf := by rw [v]; exact scalar.mk (p.jet_low _ _ _ hf)

theorem parallel (hi : i < n) (hz : Z ∈ B)
    {a : F} (ha : a ∈ p.K n) (na : a ≠ 0)
    (e : ∀ f, br (u f) Z = u (a * p.Xd i f))
    (t : br Z T = u (a * p.Xd i (p.h n)) * u ((p.jet n).g 0) * T) :
    Parallel r (p.jet n) (p.W n) (p.h n) (p.delta n) Z (a * p.Xd i (p.h n)) where
  old := hz
  coeff := (p.K n).mul_mem ha (p.deriv _ _ _ (p.hm n))
  nz := mul_ne_zero na (p.nz i n hi)
  move := by rw [br_eq] at t; exact (sub_eq_iff_eq_add.mp t).trans (add_comm _ _)
  diff k f hf := by
    have x := p.deriv i (n+1) f ((p.jet n).sl _ hf)
    refine ⟨_,(p.K _).mul_mem ((p.jet n).kl ha) x,e f,?_⟩
    intro l
    rw [(p.jet n).qlin k l a ((p.jet n).ks _ ha) _ x,p.detect i n hi k f hf,mul_assoc]
  eval := e _
  base := Guards.of_field fun f hf => by
    rw [e]; exact scalar.mk ((p.K _).mul_mem ha (p.deriv i n _ hf))
  whole := Guards.of_field fun f hf => by
    rw [e]; exact scalar.mk ((p.K _).mul_mem ((p.jet n).kl ha) (p.deriv i _ _ hf))
  fresh f hf := by rw [e,p.extra i n hi _ hf,← mul_assoc,map_mul]

end Fields

namespace Family
variable [Nontrivial A] [CharZero F] (p : Family A F)

theorem right_motion (hi : i < n) :
    Parallel (p.shifted n) (p.jet n) (p.W n) (p.h n) (p.delta n)
      (p.Z i n) (p.Xd i (p.h n)) := by
  rw [← one_mul (p.Xd i (p.h n))]
  refine p.toFields.parallel hi (p.zp hi) (p.K n).one_mem one_ne_zero ?_ ?_
  · intro f
    rw [Z,correction,map_sub,p.on_field,← map_mul,scalar.br,sub_zero,one_mul]
  · rw [p.zmove hi,one_mul]; rfl

theorem shifted_action (hi : i < n) (f : F) :
    br (p.u f) (p.tower.bend i n) = p.u (p.Xd i f) := by
  obtain ⟨w,hw,he⟩ := p.bend_form hi
  obtain ⟨a,_,rfl⟩ := scalar_in.mp hw
  rw [he,map_add,p.on_field,scalar.br,add_zero]

theorem left_motion (hi : i < n) :
    Parallel (p.reversed n) (p.jet n) (p.W n) (p.h n) (p.delta n)
      (op (p.tower.bend i n)) (-(p.Xd i (p.h n))) := by
  rw [← neg_one_mul (p.Xd i (p.h n))]
  refine p.toFields.parallel (r := p.reversed n) (Z := op (p.tower.bend i n)) hi
    (p.tower.bend_in _ _ hi) ((p.K n).neg_mem (p.K n).one_mem)
    (neg_ne_zero.mpr one_ne_zero) ?_ ?_
  · intro f
    rw [opp_apply,br_op,p.shifted_action hi,opp_apply,neg_one_mul,map_neg,op_neg]
  · have eq : br (p.tower.bend i n) (p.X n) = p.X n*p.correction i n := by
      have hh := p.tower.bend_mul i n hi
      change p.tower.bend i n * p.X n = p.X n * p.tower.bend i (n+1) at hh
      rw [br_eq,hh,p.bend_next hi,mul_sub,sub_sub_cancel]
    rw [br_vert,eq,correction,neg_one_mul,map_neg,opp_apply,opp_apply,neg_mul,neg_mul,
      mul_neg,neg_neg,← op_mul,← op_mul,scalar.mul_comm p.u ((p.jet n).g 0)]

theorem right_track (n) : Track (p.shifted n) (p.jet n) := p.toFields.track (p.on_field n)

omit [Nontrivial A] in
theorem left_track (n) : Track (p.reversed n) (p.jet n) := by
  apply p.toFields.track
  intro f
  rw [opp_apply,br_vert,p.on_field,opp_apply]

end Family
end RingResearch.Infinite
