module

public import RingResearch.ACJetPower

@[expose] public section


/-!
# Detecting the coefficient derivative in the next row
-/

namespace RingResearch.Infinite
variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T Z Y : A} {c : F} {r : Chart u K L T B E} {j : Jets K L}
  {V : AddSubgroup A}

namespace Motion
variable (m : Motion r j Z c)
include m

theorem vanish (a : Track r j) {b : A} (hb : b ∈ B) {f : F} (hf : f ∈ L)
    {D : F →+ F} (kill : D f = 0) (e : ℕ)
    (low : ∀ k ≤ e, D (j.g k * f) = 0) :
    Sends (scan B u L T D) (b*T^e*Z*u f) 0 := by
  cases e with
  | zero =>
    have h := scan.term (u := u) (T := T) (B.mul_mem hb m.old) D 0 hf
    rw [kill,map_zero,mul_zero,pow_zero,mul_one] at h
    rwa [pow_zero,mul_one]
  | succ e =>
    have h := m.read a hb hf kill e 0 (fun k hk => low _ (by omega))
    rw [pow_zero,mul_one,Nat.add_zero,low _ le_rfl,map_zero,mul_zero,mul_zero] at h
    exact h

theorem shift_read (s : Shifted u j Z Y c) {b : A} (hb : b ∈ B) {f : F} (hf : f ∈ L)
    {D : F →+ F} (kill : D (j.g 0*f) = 0) (e : ℕ) {w}
    (h : Sends (scan B u L T D) (b*T^e*Z*u f) w) :
    Sends (scan B u L T D) (b*T^e*Y*u f) w := by
  rcases s with rfl | rfl
  · exact h
  have t := scan.term (u := u) (T := T)
    (B.mul_mem hb (r.frame.kb (scalar.mk m.coeff))) D e (L.mul_mem (j.gl 0) hf)
  rw [kill,map_zero,mul_zero,← r.move_coeff m.coeff,map_mul,← mul_assoc] at t
  rw [mul_add,add_mul,← mul_assoc (b*T^e) (u c)]
  exact h.add0 t

theorem coefficient (a : Track r j) (s : Shifted u j Z Y c) {b : A} (hb : b ∈ B)
    {n} {f} (hf : f ∈ j.S (n+1)) (l e : ℕ) :
    Sends (scan B u L T (j.Q n l)) (b*T^e*u f*Y) (-(b*T^e*u (j.P n l f)*u c)) := by
  have fl := j.sl _ hf
  obtain ⟨d,hd,ed,eq⟩ := m.diff n f hf
  have hq (k) : j.Q n l (j.g k*f) = 0 := by
    rw [mul_comm,j.qlin n l _ hf _ (j.gl k),j.qg,mul_zero]
  have h := m.shift_read s hb fl (hq 0) e
    (m.vanish a hb fl (j.qkill n l f hf) e (fun k _ => hq k))
  have id : br (u f) Y = u d := by
    rcases s with rfl|rfl
    · exact ed
    · rw [map_add,ed,← map_mul,scalar.br,add_zero]
  have h' := h.sub (scan.term hb (j.Q n l) e hd)
  rw [zero_sub,eq l,mul_comm c,map_mul,← mul_assoc (b*T^e) _ (u c),← id,br_eq] at h'
  have he : b*T^e*Y*u f - b*T^e*(Y*u f-u f*Y) = b*T^e*u f*Y := by noncomm_ring
  rw [he] at h'
  exact h'

theorem derivative [Nontrivial A] [CharZero F] (a : Track r j) (s : Shifted u j Z Y c)
    (cv : ClosedR E V) {n} (defn : Defined u L (j.S (n+1)) T B E V) :
    Derived u (j.S (n+1)) (atoms T B) (j.P n) (fun z => z*Y ∈ V) V := by
  intro I p f hp hf hv l
  have h (i) (hi : i ∈ I) :
      Sends (scan B u L T (j.Q n l)) (p i*u (f i)*Y) (-(p i*u (j.P n l (f i))*u c)) := by
    obtain ⟨b,hb,e,he⟩ := hp i hi
    rw [← he]
    exact m.coefficient a s hb (hf i hi) l e
  have hh : Sends (scan B u L T (j.Q n l)) (vec u I p f * Y)
      (-(vec u I p (fun i => j.P n l (f i)) * u c)) := by
    simp only [vec,Finset.sum_mul,← Finset.sum_neg_distrib]
    exact Sends.sum h
  have he := r.toNormal.ring (rows.mono (j.sl _) (vec.mem hp hf))
  have ht := defn.scanTo (cv.smaller r.field) (j.sl _) (j.qlin n l) (j.qmem n l)
    (E.mul_mem he (m.inside s)) hv
  exact m.cancel cv (V.neg_mem_iff.mp (hh.mem
    (r.scan_fun ((j.qlin n l).smaller (j.ks _))) ht))

end Motion
end RingResearch.Infinite
