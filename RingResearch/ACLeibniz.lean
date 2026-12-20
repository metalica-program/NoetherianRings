module

public import RingResearch.ACAxis

@[expose] public section


/-!
# Scalar derivations, and a test for noncancellation

If D c = 1 and a nonzero f is killed by some power of D, then c f
cannot be a constant of D. We use this to avoid a choice by enumeration.
-/

namespace RingResearch.Infinite

variable {F : Type} [Field F] {d : F →+ F} {x y : F}

def Leib (d : F →+ F) := ∀ a b, d (a*b) = d a*b + a*d b

theorem Leib.one (h : Leib d) : d 1 = 0 := by
  have e := h 1 1
  rw [one_mul,mul_one,one_mul] at e
  exact (add_left_cancel ((add_zero (d 1)).trans e)).symm

theorem Leib.inv (h : Leib d) (a : F) : d a⁻¹ = -(a⁻¹ * d a * a⁻¹) := by
  by_cases e : a = 0
  · simp [e]
  have t := h a a⁻¹
  rw [mul_inv_cancel₀ e,h.one] at t
  calc
    d a⁻¹ = a⁻¹ * (a*d a⁻¹) := by rw [← mul_assoc,inv_mul_cancel₀ e,one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right t.symm,mul_neg,mul_assoc]

theorem Leib.comm (p : Leib d) {e : F →+ F} (q : Leib e) :
    Leib (d.comp e - e.comp d) := by
  intro a b
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,q a b,p a b,
    map_add,p (e a) b,p a (e b),q (d a) b,q a (d b)]
  ring

theorem Leib.scale (p : Leib d) (c : F) : Leib (c • d) := by
  intro a b
  simp only [AddMonoidHom.smul_apply,smul_eq_mul,p a b]
  ring

theorem Leib.sub (p : Leib d) {e : F →+ F} (q : Leib e) : Leib (d-e) := by
  intro a b
  simp only [AddMonoidHom.sub_apply,p a b,q a b]
  ring

def rep (d : F →+ F) : ℕ → F →+ F
  | 0 => AddMonoidHom.id _
  | n+1 => d.comp (rep d n)

@[simp] theorem rep_zero (d : F →+ F) (x) : rep d 0 x = x := rfl

theorem rep_succ (d : F →+ F) (n x) : rep d (n+1) x = d (rep d n x) := rfl

theorem rep_later {n m} (h : rep d n x = 0) (le : n ≤ m) : rep d m x = 0 := by
  induction le with
  | refl => exact h
  | step _ ih => rw [rep_succ,ih,map_zero]

def Short (d : F →+ F) (x : F) := ∃ n, rep d (n+1) x = 0

theorem Short.killed (h : d x = 0) : Short d x := ⟨0,h⟩

theorem Short.add (h : Short d x) (k : Short d y) : Short d (x+y) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  refine ⟨n+m,?_⟩
  rw [map_add,rep_later hn (by omega : n+1 ≤ n+m+1),
    rep_later hm (by omega : m+1 ≤ n+m+1),add_zero]

theorem Short.smul (h : Short d x) (n : ℕ) : Short d (n • x) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [map_nsmul,hm,smul_zero]⟩

theorem Short.last (h : Short d x) (ne : x ≠ 0) :
    ∃ n, rep d n x ≠ 0 ∧ rep d (n+1) x = 0 := by
  obtain ⟨n,hn⟩ := h
  induction n with
  | zero => exact ⟨0,ne,hn⟩
  | succ n ih =>
    by_cases e : rep d (n+1) x = 0
    · exact ih e
    · exact ⟨_,e,hn⟩

theorem Leib.affine (p : Leib d) (h : d (d y) = 0) (x) (n : ℕ) :
    rep d (n+1) (x*y) = rep d (n+1) x*y + (n+1) • (rep d n x*d y) := by
  induction n with
  | zero => rw [Nat.zero_add,one_smul]; exact p x y
  | succ n ih =>
    rw [rep_succ,ih,map_add,p _ y,map_nsmul,p _ (d y),h,mul_zero,add_zero,
      ← rep_succ,← rep_succ,add_smul (n+1) 1,one_smul,add_assoc,add_comm (_ • _)]

theorem Short.mul_affine (h : Short d x) (p : Leib d) (k : d (d y) = 0) :
    Short d (x*y) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+1,?_⟩
  rw [p.affine k,rep_succ d (n+1),hn,map_zero,zero_mul,zero_mul,smul_zero,add_zero]

theorem Short.survive [CharZero F] (h : Short d x) (p : Leib d)
    (k : d y = 1) (ne : x ≠ 0) (n : ℕ) {z} (hz : d z = 0) :
    z + (n+1) • (x*y) ≠ 0 := by
  obtain ⟨m,hm,hz'⟩ := h.last ne
  intro e
  have eq := congrArg (rep d (m+1)) e
  rw [map_add,rep_later (show rep d 1 z = 0 from hz) (by omega : 1 ≤ m+1),zero_add,
    map_nsmul,p.affine (by rw [k,p.one]),hz',zero_mul,zero_add,k,mul_one,map_zero,
    nsmul_eq_mul,nsmul_eq_mul] at eq
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hm) eq

end RingResearch.Infinite
