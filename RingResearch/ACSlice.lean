module

public import RingResearch.ACOrder

@[expose] public section


/-!
# The centralizer of a coordinate

A locally nilpotent commutator with a slice gives the elementary division
and contraction facts needed for both sides. No global domain assumption
on the ambient endomorphism ring is used.
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A]

def central (T : Subring A) (t : A) : Subring A where
  carrier := {x | x ∈ T ∧ br t x = 0}
  zero_mem' := ⟨T.zero_mem,map_zero _⟩
  one_mem' := ⟨T.one_mem,br_zero.mpr (by simp)⟩
  add_mem' := fun hx hy => ⟨T.add_mem hx.1 hy.1,by rw [map_add,hx.2,hy.2,add_zero]⟩
  neg_mem' := fun hx => ⟨T.neg_mem hx.1,by rw [map_neg,hx.2,neg_zero]⟩
  mul_mem' := fun hx hy => ⟨T.mul_mem hx.1 hy.1,
    by rw [br_prod,hx.2,hy.2,zero_mul,mul_zero,add_zero]⟩

theorem central_iff {T : Subring A} {t x} :
    x ∈ central T t ↔ x ∈ T ∧ br t x = 0 := Iff.rfl

theorem central_le (T : Subring A) (t) : central T t ≤ T := fun _ h => h.1

theorem Rational.central {T : Subring A} (h : Rational T) (t) :
    Rational (Infinite.central T t) := by
  intro n hn
  obtain ⟨c,hc,e⟩ := h n hn
  refine ⟨c,⟨hc,br_zero.mpr ?_⟩,e⟩
  apply h.cancel hn
  rw [nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,e,one_mul,← mul_assoc,
    (Nat.cast_commute n t).eq,mul_assoc,e,mul_one]

theorem cut_op (h x : A) (n) :
    cut (op h) n (op x) = (-1 : Aᵐᵒᵖ)^n * op (cut h n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cut_succ,ih,br_prod,show br (op h) ((-1 : Aᵐᵒᵖ)^n) = 0 from
      br_zero.mpr ((Commute.neg_left (Commute.one_left _)).pow_left _).eq,zero_mul,
      zero_add,cut_succ,br_eq,br_eq,op_sub,op_mul,op_mul,pow_succ,mul_assoc,neg_one_mul,
      neg_sub]

theorem cut_op_neg (h x : A) (n) :
    cut (-op h) n (op x) = op (cut h n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cut_succ,ih,cut_succ,br_eq,br_eq,op_sub,op_mul,op_mul,mul_neg,neg_mul,neg_sub_neg]

structure Slice (T : Subring A) (t x : A) : Prop where
  tin : t ∈ T
  xin : x ∈ T
  one : br t x = 1
  finite : ∀ z ∈ T, FiniteOrder t z
  rat : Rational T

namespace Slice
variable {T : Subring A} {t x : A} (s : Slice T t x)
include s

theorem rev : Slice T.op (-op t) (op x) where
  tin := T.op.neg_mem s.tin
  xin := s.xin
  one := by
    change cut (-op t) 1 (op x) = 1
    rw [cut_op_neg,show cut t 1 x = 1 from s.one,op_one]
  finite z hz := by
    obtain ⟨n,hn⟩ := s.finite z.unop hz
    refine ⟨n,?_⟩
    rw [← op_unop z,cut_op_neg,hn,op_zero]
  rat := s.rat.op

theorem lead {y n} (hy : cut t (n+1) y = 0) :
    cut t (n+1) (y*x) = (n+1) • cut t n y := by
  have hx : cut t (1+1) x = 0 := by
    rw [cut_succ,show cut t 1 x = 1 from s.one,br_zero]; simp
  rw [cut_top n 1 hy hx,show cut t 1 x = 1 from s.one,mul_one,
    Nat.choose_symm_add,Nat.choose_one_right]

theorem disjoint {z} (hz : z ∈ T) (he : br t (z*x) = 0) : z = 0 := by
  by_contra ne
  obtain ⟨n,nz,hn⟩ := (s.finite _ hz).top ne
  have e := cut_after (show cut t 1 (z*x) = 0 from he) (show 1 ≤ n+1 by omega)
  rw [s.lead hn] at e
  exact nz (s.rat.cancel (Nat.succ_ne_zero n) (e.trans (smul_zero _).symm))

theorem disjoint' {z} (hz : z ∈ T) (he : br t (x*z) = 0) : z = 0 := by
  apply op_injective
  rw [op_zero]
  apply s.rev.disjoint (show op z ∈ T.op from hz)
  rw [← op_mul]
  change cut (-op t) 1 _ = 0
  rw [cut_op_neg,show cut t 1 (x*z) = 0 from he,op_zero]

theorem clean (hc : Clean (central T t)) : Clean T := by
  intro a ha b hb he
  by_cases na : a = 0
  · exact Or.inl na
  by_cases nb : b = 0
  · exact Or.inr nb
  obtain ⟨i,nz,hi⟩ := (s.finite _ ha).top na
  obtain ⟨j,nw,hj⟩ := (s.finite _ hb).top nb
  have h := cut_top i j hi hj
  rw [he,map_zero] at h
  exact (hc.prod ⟨cut_mem s.tin ha _,hi⟩ ⟨cut_mem s.tin hb _,hj⟩ nz nw
    (s.rat.cancel (Nat.choose_pos (Nat.le_add_right i j)).ne'
      (h.symm.trans (smul_zero _).symm))).elim

theorem powers (n) : cut t n (x^n) = n.factorial • (1:A) ∧ cut t (n+1) (x^n) = 0 := by
  induction n with
  | zero => exact ⟨by simp,by rw [pow_zero,cut_succ,cut_zero,br_zero]; simp⟩
  | succ n ih =>
    rw [pow_succ]
    have h := s.lead ih.2
    rw [ih.1,← mul_smul,← Nat.factorial_succ] at h
    refine ⟨h,?_⟩
    rw [cut_succ,h,map_nsmul,show br t 1 = 0 by rw [br_zero]; simp,smul_zero]

theorem divide {z} (hz : z ∈ T) : ∃ a ∈ central T t, ∃ b ∈ T, z = a+b*x := by
  obtain ⟨n,hn⟩ := s.finite _ hz
  induction n generalizing z with
  | zero => exact ⟨z,⟨hz,hn⟩,0,T.zero_mem,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,ec⟩ := (s.rat.central t).unit (Nat.succ_ne_zero n)
    have zc : cut t (n+1) z ∈ central T t := ⟨cut_mem s.tin hz _,hn⟩
    obtain ⟨d,hd,ed⟩ := (s.rat.central t).unit (Nat.factorial_pos n).ne'
    let b := cut t (n+1) z * c * d * x^n
    have bo := (central T t).mul_mem ((central T t).mul_mem zc hc) hd
    have hb : b ∈ T := T.mul_mem bo.1 (T.pow_mem s.xin _)
    have hb' : cut t (n+1) b = 0 := by
      unfold b
      rw [cut_l bo.2,(s.powers n).2,mul_zero]
    have ez : cut t (n+1) (z-b*x) = 0 := by
      rw [map_sub,s.lead hb',sub_eq_zero]
      unfold b
      rw [cut_l bo.2,(s.powers n).1,mul_smul_comm,mul_one,← smul_mul_assoc,
        ed,← smul_mul_assoc,ec]
    obtain ⟨a,ha,f,hf,ef⟩ := ih (T.sub_mem hz (T.mul_mem hb s.xin)) ez
    exact ⟨a,ha,f+b,T.add_mem hf hb,by rw [add_mul,← add_assoc,← ef,sub_add_cancel]⟩

end Slice
end RingResearch.Infinite
