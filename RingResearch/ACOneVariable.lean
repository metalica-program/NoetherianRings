module

public import RingResearch.ACPool

@[expose] public section


/-!
# A rational function with zero partial derivative omits that variable

Write f b = a with a,b polynomial in t. If D f = 0, differentiate until
b has nonzero constant value. A polynomial annihilated by D is constant,
since its nonconstant part is t times a polynomial and D t = 1.
-/

namespace RingResearch.Infinite

variable {F : Type} [Field F] {d : F →+ F} {K : Subfield F} {t x : F}

def frac (P : Subring F) : Subfield F where
  carrier := {a | ∃ b ∈ P, b ≠ 0 ∧ a*b ∈ P}
  zero_mem' := ⟨1,P.one_mem,one_ne_zero,by simp⟩
  one_mem' := ⟨1,P.one_mem,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,na,xa⟩ ⟨b,hb,nb,yb⟩
    refine ⟨a*b,P.mul_mem ha hb,mul_ne_zero na nb,?_⟩
    rw [add_mul,← mul_assoc,← mul_assoc y,mul_right_comm y a b]
    exact P.add_mem (P.mul_mem xa hb) (P.mul_mem yb ha)
  mul_mem' := by
    rintro x y ⟨a,ha,na,xa⟩ ⟨b,hb,nb,yb⟩
    exact ⟨a*b,P.mul_mem ha hb,mul_ne_zero na nb,
      by rw [mul_mul_mul_comm]; exact P.mul_mem xa yb⟩
  neg_mem' := by
    rintro x ⟨a,ha,na,xa⟩
    exact ⟨a,ha,na,by rw [neg_mul]; exact P.neg_mem xa⟩
  inv_mem' := by
    rintro x ⟨a,ha,na,xa⟩
    by_cases h : x = 0
    · exact ⟨1,P.one_mem,one_ne_zero,by simp [h]⟩
    · exact ⟨x*a,xa,mul_ne_zero h na,by rwa [← mul_assoc,inv_mul_cancel₀ h,one_mul]⟩

theorem frac.base {P : Subring F} (hx : x ∈ P) : x ∈ frac P :=
  ⟨1,P.one_mem,one_ne_zero,by rwa [mul_one]⟩

def uni (K : Subfield F) (t : F) := Subring.closure (insert t (K : Set F))

namespace uni

theorem base (t : F) (hx : x ∈ K) : x ∈ uni K t := Subring.subset_closure (Or.inr hx)

theorem gen (K : Subfield F) (t : F) : t ∈ uni K t := Subring.subset_closure (Or.inl rfl)

theorem split (hx : x ∈ uni K t) :
    ∃ a ∈ K, ∃ b ∈ uni K t, x = a+b*t := by
  let P := uni K t
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with rfl|hy
    · exact ⟨0,K.zero_mem,1,P.one_mem,by simp⟩
    · exact ⟨y,hy,0,P.zero_mem,by simp⟩
  | zero => exact ⟨0,K.zero_mem,0,P.zero_mem,by simp⟩
  | one => exact ⟨1,K.one_mem,0,P.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,e,he,rfl⟩ := hy
    exact ⟨_,K.add_mem ha hc,_,P.add_mem hb he,by ring⟩
  | neg x _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    exact ⟨_,K.neg_mem ha,_,P.neg_mem hb,by ring⟩
  | mul x y _ hy ix iy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ix
    obtain ⟨c,hc,e,he,rfl⟩ := iy
    exact ⟨_,K.mul_mem ha hc,_,P.add_mem (P.mul_mem (base t ha) he) (P.mul_mem hb hy),by ring⟩

variable (l : Leib d) (k : ∀ a ∈ K, d a = 0) (dt : d t = 1)
include l k dt

theorem stable (hx : x ∈ uni K t) : d x ∈ uni K t := by
  let P := uni K t
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with rfl|hy
    · rw [dt]; exact P.one_mem
    · rw [k _ hy]; exact P.zero_mem
  | zero => rw [map_zero]; exact P.zero_mem
  | one => rw [l.one]; exact P.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
  | neg _ _ hx => rw [map_neg]; exact P.neg_mem hx
  | mul x y hx hy ix iy =>
    rw [l]; exact P.add_mem (P.mul_mem ix hy) (P.mul_mem hx iy)

theorem short (hx : x ∈ uni K t) : Short d x := by
  have aux {z} (hz : z ∈ uni K t) : ∀ a, Short d a → Short d (a*z) := by
    induction hz using Subring.closure_induction with
    | mem y hy =>
      intro a ha
      apply ha.mul_affine l
      rcases hy with rfl|hy
      · rw [dt,l.one]
      · rw [k _ hy,map_zero]
    | zero =>
      intro a _
      rw [mul_zero]; exact Short.killed (map_zero _)
    | one => intro a ha; rwa [mul_one]
    | add _ _ _ _ ix iy =>
      intro a ha
      rw [mul_add]; exact (ix a ha).add (iy a ha)
    | neg _ _ ix =>
      intro a ha
      obtain ⟨n,hn⟩ := ix _ ha
      exact ⟨n,by rw [mul_neg,map_neg,hn,neg_zero]⟩
    | mul _ _ _ _ ix iy =>
      intro a ha
      rw [← mul_assoc]; exact iy _ (ix _ ha)
  simpa using aux hx 1 (Short.killed l.one)

theorem constant [CharZero F] (hx : x ∈ uni K t) (dx : d x = 0) : x ∈ K := by
  obtain ⟨a,ha,b,hb,rfl⟩ := split hx
  by_cases nb : b = 0
  · rwa [nb,zero_mul,add_zero]
  obtain ⟨n,hn,he⟩ := (short l k dt hb).last nb
  have h := rep_later (show rep d 1 (a+b*t) = 0 from dx) (by omega : 1 ≤ n+1)
  rw [map_add,rep_later (show rep d 1 a = 0 from k a ha) (by omega : 1 ≤ n+1),
    zero_add,l.affine (by rw [dt,l.one]),he,zero_mul,zero_add,dt,mul_one,nsmul_eq_mul] at h
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hn h).elim

theorem rational [CharZero F] (hx : x ∈ frac (uni K t)) (dx : d x = 0) : x ∈ K := by
  obtain ⟨b,hb,nb,xb⟩ := hx
  obtain ⟨n,hn,he⟩ := (short l k dt hb).last nb
  have aux {y} (hy : y ∈ uni K t) (i) : rep d i y ∈ uni K t := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [rep_succ]; exact stable l k dt ih
  have eq (i) : rep d i (x*b) = x * rep d i b := by
    induction i with
    | zero => rfl
    | succ i ih => rw [rep_succ,ih,l,dx,zero_mul,zero_add]; rfl
  have e : rep d (n+1) (x*b) = 0 := by rw [eq,he,mul_zero]
  have h := K.div_mem (constant l k dt (aux xb n) e) (constant l k dt (aux hb n) he)
  rwa [eq,mul_div_cancel_right₀ _ hn] at h

end uni
end RingResearch.Infinite
