module

public import RingResearch.ACDefined

@[expose] public section


/-!
# The field data needed at a single stage

S 0 is the old field, S 1 adds the vertical coordinate, then each
successor adds one full row of jets. Here g i denotes g_(1,i+1).
P differentiates in the last row, Q in the next row, and J in the
indicated jet of the first row.
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {B E : Subring A} {T Z Y : A} {c : F}

structure Jets (K L : Subfield F) where
  S : ℕ → Subfield F
  g : ℕ → F
  P : ℕ → ℕ → F → F
  Q : ℕ → ℕ → F →+ F
  J : ℕ → F →+ F
  base : S 0 = K
  step : Monotone S
  sl : ∀ r, S r ≤ L
  all : ∀ f ∈ L, ∃ r, f ∈ S r
  gl : ∀ i, g i ∈ L
  con : ∀ r, Constants (S r) (S (r+1)) (P r)
  qlin : ∀ r l, LinearOn (S (r+1)) L (Q r l)
  qmem : ∀ r l, ∀ f ∈ L, Q r l f ∈ L
  qkill : ∀ r l, ∀ f ∈ S (r+1), Q r l f = 0
  qg : ∀ r l i, Q r l (g i) = 0
  jlin : ∀ n, LinearOn K L (J n)
  jmem : ∀ n, ∀ f ∈ L, J n f ∈ L
  jone : ∀ n, J n 1 = 0
  jlow : ∀ n i, i < n → J n (g i) = 0
  jtop : ∀ n, J n (g n) = 1

theorem Jets.ks (j : Jets K L) (n) : K ≤ j.S n := by
  have h := j.step (Nat.zero_le n)
  rwa [j.base] at h

theorem Jets.kl (j : Jets K L) : K ≤ L := (j.ks 0).trans (j.sl 0)

structure Track (r : Chart u K L T B E) (j : Jets K L) : Prop where
  vert : ∀ i, br (u (j.g i)) T = u (j.g (i+1))
  stay : ∀ f ∈ L, br (u f) T ∈ scalar u L
  low : ∀ n, ∀ f ∈ j.S n, br (u f) T ∈ scalar u (j.S n)

structure Motion (r : Chart u K L T B E) (j : Jets K L) (Z : A) (c : F) : Prop where
  old : Z ∈ B
  coeff : c ∈ K
  nz : c ≠ 0
  move : T*Z = Z*T + u c * u (j.g 0) * T
  diff : ∀ n, ∀ f ∈ j.S (n+1), ∃ d ∈ L, br (u f) Z = u d ∧
    ∀ l, j.Q n l d = c * j.P n l f

def Shifted (u : F →+* A) (j : Jets K L) (Z Y : A) (c : F) :=
  Y = Z ∨ Y = Z + u c * u (j.g 0)

variable {r : Chart u K L T B E} {j : Jets K L}

theorem Motion.inside (m : Motion r j Z c) (a : Shifted u j Z Y c) : Y ∈ E := by
  rcases a with rfl|rfl
  · exact r.sub m.old
  · exact E.add_mem (r.sub m.old) (E.mul_mem (r.field (scalar.mk (j.kl m.coeff)))
      (r.field (scalar.mk (j.gl 0))))

theorem Chart.move_coeff (r : Chart u K L T B E) (hc : c ∈ K) (b : A) (e : ℕ) :
    b*T^e*u c = b*u c*T^e := by
  rw [mul_assoc,← (Commute.pow_right (show Commute (u c) T from r.kt _ hc) e).eq,← mul_assoc]

theorem Motion.cancel (m : Motion r j Z c) {V : AddSubgroup A} (cv : ClosedR E V)
    {a} (h : a*u c ∈ V) : a ∈ V := by
  have h' := cv h (r.field (scalar.mk (j.kl (K.inv_mem m.coeff))))
  rwa [mul_assoc,← map_mul,mul_inv_cancel₀ m.nz,map_one,mul_one] at h'

theorem Jets.bounded (j : Jets K L) {z} (hz : z ∈ rows u L T B) :
    ∃ n, z ∈ rows u (j.S n) T B := by
  refine rows.ind (Q := fun a => ∃ n, a ∈ rows u (j.S n) T B)
    ⟨0,(rows _ _ _ _).zero_mem⟩ ?_ hz
  rintro b hb e f hf a ⟨n,hn⟩
  obtain ⟨m,hm⟩ := j.all _ hf
  exact ⟨max n m,(rows _ _ _ _).add_mem
    (rows.term hb _ (j.step (le_max_right _ _) hm)) (rows.mono (j.step (le_max_left _ _)) hn)⟩

end RingResearch.Infinite
