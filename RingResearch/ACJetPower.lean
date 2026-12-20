module

public import RingResearch.ACJets

@[expose] public section


/-!
# The highest new jet after reordering a vertical power

Only one branch of the commutator expansion can reach the highest
index. Its sign is determined by the number of crossings.
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T Z Y : A} {c : F} {r : Chart u K L T B E} {j : Jets K L}

theorem Track.read (a : Track r j) {b : A} (hb : b ∈ B) {f : F} (hf : f ∈ L)
    {D : F →+ F} (m i n : ℕ) (low : ∀ k < i+n, D (j.g k * f) = 0) :
    Sends (scan B u L T D) (b*T^m*u (j.g i)*T^n*u f)
      ((-1 : A)^n * (b*T^m*u (D (j.g (i+n)*f)))) := by
  induction n generalizing i m with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,mul_one,mul_assoc,← map_mul]
    exact scan.term hb _ _ (L.mul_mem (j.gl _) hf)
  | succ n ih =>
    have head := ih (m+1) i (fun k hk => low k (by omega))
    have tail := ih m (i+1) (fun k hk => low k (by omega))
    rw [low (i+n) (by omega),map_zero,mul_zero,mul_zero] at head
    rw [show i+1+n = i+(n+1) by omega] at tail
    have eq : b*T^m*u (j.g i)*T^(n+1)*u f =
        b*T^(m+1)*u (j.g i)*T^n*u f - b*T^m*u (j.g (i+1))*T^n*u f := by
      rw [← a.vert i,br_eq,pow_succ' T n,pow_succ T m]; noncomm_ring
    rw [eq,pow_succ' (-1 : A),mul_assoc (-1 : A),neg_one_mul]
    simpa only [zero_sub] using head.sub tail

theorem Motion.cross (m : Motion r j Z c) (b : A) (e n : ℕ) (f : F) :
    b*T^(e+1)*Z*T^n*u f = b*T^e*Z*T^(n+1)*u f +
      b*u c*T^e*u (j.g 0)*T^(n+1)*u f := by
  rw [← r.move_coeff m.coeff,pow_succ T e,pow_succ' T n]
  have h : b*(T^e*T)*Z = b*T^e*(T*Z) := by simp only [mul_assoc]
  rw [h,m.move]; noncomm_ring

theorem Motion.read (m : Motion r j Z c) (a : Track r j)
    {b : A} (hb : b ∈ B) {f : F} (hf : f ∈ L)
    {D : F →+ F} (kill : D f = 0) (e n : ℕ)
    (low : ∀ k < e+1+n, D (j.g k * f) = 0) :
    Sends (scan B u L T D) (b*T^(e+1)*Z*T^n*u f)
      ((-1 : A)^(e+1+n) * (b*u c*u (D (j.g (e+1+n)*f)))) := by
  have hc := B.mul_mem hb (r.frame.kb (scalar.mk m.coeff))
  induction e generalizing n with
  | zero =>
    rw [m.cross,pow_zero,mul_one,mul_one,show 0+1+n = n+1 by omega]
    have h := scan.term (u := u) (T := T) (B.mul_mem hb m.old) D (n+1) hf
    rw [kill,map_zero,mul_zero] at h
    have hh := a.read hc hf (D := D) 0 0 (n+1) (fun k hk => low k (by omega))
    rw [pow_zero,mul_one,Nat.zero_add] at hh
    exact h.add' hh
  | succ e ih =>
    rw [m.cross]
    have h := ih (n+1) (fun k hk => low k (by omega))
    have hh := a.read hc hf (D := D) (e+1) 0 (n+1) (fun k hk => low k (by omega))
    rw [low _ (by omega : 0+(n+1) < e+1+1+n),map_zero,mul_zero,mul_zero] at hh
    rw [show e+1+1+n = e+1+(n+1) by omega]
    exact h.add0 hh

end RingResearch.Infinite
