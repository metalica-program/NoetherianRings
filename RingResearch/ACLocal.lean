module

public import RingResearch.ACPartner

@[expose] public section


/-!
# Reduction to the classification of right ideals after one extension

Both orientations use an embedded copy B of the preceding stage. In the
ordinary action this is the conjugate, in the opposite action the original.
-/

namespace RingResearch.Infinite

variable {A : Type} [Ring A]

structure Classification (B E : Subring A) (X : A) (i : ℕ)
    (Y : ℕ → A) (q : A) : Prop where
  separate : ∀ V : AddSubgroup A, ClosedR E V → q ∈ V →
    ∀ d ∈ B, ∀ y ∈ E, d + y*X ∈ V → y ∈ V
  inject : ∀ V : AddSubgroup A, ClosedR E V → q ∈ V →
    ∀ j < i, ∀ y ∈ E, y * Y j ∈ V → y ∈ V
  reflect : ∀ V W : AddSubgroup A, ClosedR E V → ClosedR E W → q ∈ V → q ∈ W →
    (∀ d ∈ B, d ∈ V → d ∈ W) → ∀ y ∈ E, y ∈ V → y ∈ W

namespace Stair
variable {s : Stair A}

structure Shift (s : Stair A) (B : ℕ → Subring A) (f : ℕ → A → A) : Prop where
  toBase : ∀ i, ∀ d ∈ s.D i, f i d ∈ B i
  onto : ∀ i, ∀ b ∈ B i, ∃ d ∈ s.D i, f i d = b
  image : ∀ i, ∀ d ∈ s.D i, f i d ∈ s.D (i+1)
  move : ∀ i, ∀ d ∈ s.D i, s.push i d = s.push i 1 * f i d

namespace Shift
variable {B : ℕ → Subring A} {f : ℕ → A → A} (t : Shift s B f)

include t in
theorem move_mul (i) (w : A) {d} (hd : d ∈ s.D i) :
    s.push i (w*d) = s.push i w * f i d := by
  rw [s.mult,t.move _ _ hd,← mul_assoc,← s.mult_one]

include t in
theorem step {i : ℕ} {p w q : A} (hq : q ∈ s.D i) (he : p*w = w*q)
    (c : Classification (B i) (s.D (i+1)) (s.X i) i
      (fun j => s.chi j (i+1)) (f i q)) : s.Step i w p := by
  let u := s.push i w
  have hu : p*u = u*f i q := by
    unfold u
    rw [← s.mult,he,t.move_mul _ _ hq]
  have key {V : AddSubgroup A} (h : p*s.push i w ∈ V) :
      f i q ∈ V.comap (AddMonoidHom.mulLeft u) := by
    change u*f i q ∈ V
    rwa [← hu]
  constructor
  · intro V cv pv a ha z hz hy
    obtain ⟨d,hd,rfl⟩ := in_principal.mp ha
    obtain ⟨y,hy',rfl⟩ := in_principal.mp hz
    apply c.separate _ (cv.pre u) (key pv) _ (t.toBase _ _ hd) y hy'
    change u * (f i d + y * s.X i) ∈ V
    rw [mul_add,← mul_assoc,← t.move_mul _ _ hd] 
    exact hy
  · intro V cv pv j hj z hz hy
    obtain ⟨y,hy',rfl⟩ := in_principal.mp hz
    apply c.inject _ (cv.pre u) (key pv) j hj y hy'
    change u * (y * s.chi j (i+1)) ∈ V
    rw [← mul_assoc]
    exact hy
  · intro V W cv cw pv pw pre z hz hy
    obtain ⟨y,hy',rfl⟩ := in_principal.mp hz
    refine c.reflect _ _ (cv.pre u) (cw.pre u) (key pv) (key pw) ?_ y hy' hy
    intro b hb
    obtain ⟨d,hd,rfl⟩ := t.onto _ _ hb
    have h := pre (w*d) (in_principal.mpr ⟨d,hd,rfl⟩)
    rw [t.move_mul _ _ hd] at h
    exact h

def orbit (f : ℕ → A → A) (n : ℕ) (p : A) : ℕ → A
  | 0 => p
  | k+1 => f (n+k) (orbit f n p k)

include t in
theorem orbit_in {n p} (hp : p ∈ s.D n) (k) : orbit f n p k ∈ s.D (n+k) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact t.image _ _ ih

include t in
theorem across {n p} (hp : p ∈ s.D n) (k) :
    p * s.walk n k 1 = s.walk n k 1 * orbit f n p k := by
  induction k with
  | zero => exact (mul_one p).trans (one_mul p).symm
  | succ k ih =>
    change p * s.push (n+k) (s.walk n k 1) = s.push (n+k) (s.walk n k 1) * _
    rw [← s.mult,ih,t.move_mul _ _ (t.orbit_in hp k)]
    rfl

include t in
theorem tests (safe : ℕ → A → Prop)
    (ext : ∀ i, ∀ q ∈ s.D i, safe i q →
      Classification (B i) (s.D (i+1)) (s.X i) i
        (fun j => s.chi j (i+1)) (f i q))
    (preserve : ∀ j i, j < i → ∀ q ∈ s.D j, safe i q → safe i (f j q))
    (x : ∀ j i, j < i → safe i (s.X j))
    (ev : ∀ n, ∀ p ∈ s.D n, p ≠ 0 → ∀ i, n < i → safe i p) : s.Tests := by
  have test (n p) (hp : p ∈ s.D n) (hs : ∀ i ≥ n, safe i p) : s.Good n 1 p := by
    intro k
    refine t.step (t.orbit_in hp k) (t.across hp k) (ext _ _ (t.orbit_in hp k) ?_)
    have h (l i) (le : n+l ≤ i) : safe i (orbit f n p l) := by
      induction l with
      | zero => exact hs i le
      | succ l ih =>
        exact preserve _ _ (by omega : n+l < i) _ (t.orbit_in hp l) (ih (by omega))
    exact h _ _ le_rfl
  constructor
  · exact fun j => test (j+1) _ (s.xin j) (fun i hi => x j i hi)
  · intro p hp nz
    obtain ⟨n,hn⟩ := s.bounded _ _ hp
    rw [zero_add] at hn
    exact ⟨n+1,test _ p (s.dn _ hn) (fun i hi => ev n p hn nz i hi)⟩

end Shift
end Stair
end RingResearch.Infinite
