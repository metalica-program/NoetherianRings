module

public import RingResearch.ACFit

@[expose] public section


/-!
# Transport of coordinates under one-sided conjugation
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A] {K B D E : Subring A} {T : A}

def transport (T : A) (B : Subring A) : Subring A where
  carrier := {d | ∃ b ∈ B, d*T = T*b}
  one_mem' := ⟨1,B.one_mem,by simp⟩
  zero_mem' := ⟨0,B.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a+b,B.add_mem ha hb,by rw [add_mul,ea,eb,mul_add]⟩
  neg_mem' := by
    rintro x ⟨a,ha,ea⟩
    exact ⟨-a,B.neg_mem ha,by rw [neg_mul,ea,mul_neg]⟩
  mul_mem' := by
    rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a*b,B.mul_mem ha hb,by rw [mul_assoc,eb,← mul_assoc,ea,mul_assoc]⟩

structure Rail (D B : Subring A) (T : A) : Prop where
  go : ∀ d ∈ D, ∃ b ∈ B, d*T = T*b
  back : ∀ b ∈ B, ∃ d ∈ D, d*T = T*b

theorem Rail.of_le (p : D ≤ transport T B) (q : B.op ≤ transport (op T) D.op) :
    Rail D B T := by
  refine ⟨fun _ h => p h,?_⟩
  intro b hb
  obtain ⟨d,hd,he⟩ := q (show op b ∈ B.op from hb)
  exact ⟨d.unop,hd,(congrArg unop he).symm⟩

theorem Rail.cross {b d t : A} (he : d*T = T*b) (ht : t*T = T*t) :
    br t d * T = T * br t b := by
  rw [br_eq,br_eq,sub_mul,mul_assoc,ht,← mul_assoc,he,mul_assoc t,he,mul_sub,
    ← mul_assoc t,ht,mul_assoc T,mul_assoc T t]

theorem Rail.restrict (w : Rail D B T) (cl : Clean E) (te : T ∈ E) (nt : T ≠ 0)
    (de : D ≤ E) (be : B ≤ E) {t} (ht : t ∈ E) (e : t*T = T*t) :
    Rail (central D t) (central B t) T := by
  constructor
  · intro d hd
    obtain ⟨b,hb,he⟩ := w.go _ hd.1
    refine ⟨b,⟨hb,?_⟩,he⟩
    have hh := Rail.cross he e
    rw [hd.2,zero_mul] at hh
    exact (cl te (br_mem ht (be hb)) hh.symm).resolve_left nt
  · intro b hb
    obtain ⟨d,hd,he⟩ := w.back _ hb.1
    refine ⟨d,⟨hd,?_⟩,he⟩
    have hh := Rail.cross he e
    rw [hb.2,mul_zero] at hh
    exact (cl (br_mem ht (de hd)) te hh).resolve_right nt

theorem Frame.transport (f : Frame E K D)
    (cl : Clean E) (te : T ∈ E) (nt : T ≠ 0) (kt : ∀ t ∈ K, t*T = T*t)
    (w : Rail D B T) (be : B ≤ E) : Frame E K B := by
  induction f generalizing B with
  | base ke =>
    have eq : B = K := by
      apply le_antisymm
      · intro b hb
        obtain ⟨d,hd,he⟩ := w.back b hb
        have e := cl.left_cancel (ke hd) (be hb) te nt ((kt _ hd).symm.trans he)
        rwa [← e]
      · intro d hd
        obtain ⟨b,hb,he⟩ := w.go d hd
        have e := cl.left_cancel (ke hd) (be hb) te nt ((kt _ hd).symm.trans he)
        rwa [e]
    rw [eq]; exact .base ke
  | @step D t x kd de ht hx s _ ih =>
    have kb : K ≤ B := by
      intro d hd
      obtain ⟨b,hb,he⟩ := w.go d (kd hd)
      have e := cl.left_cancel (de (kd hd)) (be hb) te nt ((kt _ hd).symm.trans he)
      rwa [e]
    obtain ⟨b,hb,he⟩ := w.go x hx
    have h' := Rail.cross he (kt t ht)
    rw [s.one,one_mul] at h'
    have sc : Slice E t b :=
      ⟨s.tin,be hb,cl.left_cancel (br_mem s.tin (be hb)) E.one_mem te nt
        (h'.symm.trans (mul_one T).symm),s.finite,s.rat⟩
    exact .step kb be ht hb sc (ih (w.restrict cl te nt de be s.tin (kt _ ht))
      ((central_le _ _).trans be))

end RingResearch.Infinite
