module

public import RingResearch.ACDifferentiate

@[expose] public section


/-!
# Removing the field extension, then looking at the highest vertical power
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T Z Y : A} {c : F} {r : Chart u K L T B E} {j : Jets K L}
  {V : AddSubgroup A}

namespace Motion
variable (m : Motion r j Z c) (a : Track r j)
include m a

theorem descend [Nontrivial A] [CharZero F] (cv : ClosedR E V)
    {n} (defn : Defined u L (j.S n) T B E V) : Defined u L K T B E V := by
  induction n with
  | zero => rwa [j.base] at defn
  | succ n ih =>
    have d := m.derivative a (Or.inl rfl : Shifted u j Z Z c) cv defn
    exact ih (defn.descend (cv.smaller r.field) (j.sl _) (j.con n)
      (fun s p f hp hf hv => d s p f hp hf (cv hv (r.sub m.old))))

theorem reduced [Nontrivial A] [CharZero F] (s : Shifted u j Z Y c)
    (cv : ClosedR E V) (defn : Defined u L K T B E V)
    {z} (hz : z ∈ E) (hv : z*Y ∈ V) : ∃ w ∈ rows u K T B, z-w ∈ V := by
  obtain ⟨n,hn⟩ := j.bounded (r.full hz)
  clear hz
  induction n generalizing z with
  | zero => rw [j.base] at hn; exact ⟨z,hn,by rw [sub_self]; exact V.zero_mem⟩
  | succ n ih =>
    have d := m.derivative a s cv (defn.mono (j.ks (n+1)))
    obtain ⟨x,hx,he⟩ := (j.con n).reduce (cv.smaller ((scalar.le (j.sl _)).trans r.field))
      Y (fun _ h => cv h (m.inside s)) d hn hv
    have vx : x*Y ∈ V := by
      have h := cv he (m.inside s)
      rw [sub_mul] at h
      simpa using V.sub_mem hv h
    obtain ⟨w,hw,e⟩ := ih vx hx
    exact ⟨w,hw,by simpa using V.add_mem he e⟩

theorem low_atom (s : Shifted u j Z Y c) {b} (hb : b ∈ B) {e n : ℕ} (he : e < n) :
    Sends (scan B u L T (j.J n)) (b*T^e*Y) 0 := by
  have low (k) (hk : k ≤ e) : j.J n (j.g k*1) = 0 := by
    rw [mul_one,j.jlow n k (by omega)]
  have h := m.shift_read s hb L.one_mem (low 0 (Nat.zero_le e)) e
    (m.vanish a hb L.one_mem (j.jone n) e low)
  rwa [map_one,mul_one] at h

theorem low_sum (s : Shifted u j Z Y c) {x n} (hx : x ∈ block u K T B n) :
    Sends (scan B u L T (j.J n)) (x*Y) 0 := by
  refine block.ind (Q := fun w => Sends (scan B u L T (j.J n)) (w*Y) 0)
    (by rw [zero_mul]; exact Sends.zero _) ?_ hx
  intro b hb e he f hf z ih
  rw [add_mul,r.move_coeff hf]
  exact (m.low_atom a s (B.mul_mem hb (r.frame.kb (scalar.mk hf))) he).add0 ih

theorem high_atom (s : Shifted u j Z Y c) {b} (hb : b ∈ B) {n : ℕ}
    (pos : n = 0 → Y = Z + u c * u (j.g 0)) :
    Sends (scan B u L T (j.J n)) (b*T^n*Y) ((-1:A)^n * (b*u c)) := by
  cases n with
  | zero =>
    rw [pos rfl,pow_zero,pow_zero,one_mul,mul_one,mul_add,← mul_assoc]
    have e := scan.term (u := u) (T := T) (B.mul_mem hb m.old) (j.J 0) 0 L.one_mem
    rw [pow_zero,mul_one,map_one,mul_one,j.jone,map_zero,mul_zero] at e
    have h := scan.term (u := u) (T := T) (B.mul_mem hb (r.frame.kb (scalar.mk m.coeff)))
      (j.J 0) 0 (j.gl 0)
    rw [pow_zero,mul_one,j.jtop,map_one,mul_one] at h
    exact e.add' h
  | succ e =>
    have low (k) (hk : k < e+1+0) : j.J (e+1) (j.g k * 1) = 0 := by
      rw [mul_one,j.jlow _ _ hk]
    have h := m.read a hb L.one_mem (j.jone (e+1)) e 0 low
    rw [pow_zero,mul_one,Nat.add_zero,mul_one,j.jtop,map_one,mul_one,mul_one] at h
    rw [← mul_one (b*T^(e+1)*Z),← map_one u] at h
    have t := m.shift_read s hb L.one_mem (low 0 (by omega)) (e+1) h
    rwa [map_one,mul_one] at t

end Motion
end RingResearch.Infinite
