module

public import RingResearch.ACStage

@[expose] public section


/-!
# From one step of the tower to splitting at every finite depth
-/

namespace RingResearch.Infinite.Stair

variable {A : Type} [Ring A] (s : Stair A)

/-- These are exactly the local properties needed for ascending flags. -/
structure Step (i : ℕ) (w p : A) : Prop where
  separate : ∀ V : AddSubgroup A, ClosedR (s.D (i+1)) V → p * s.push i w ∈ V →
    ∀ a ∈ principal w (s.D i), ∀ z ∈ principal (s.push i w) (s.D (i+1)),
      s.push i a + z * s.X i ∈ V → z ∈ V
  inject : ∀ V : AddSubgroup A, ClosedR (s.D (i+1)) V → p * s.push i w ∈ V →
    ∀ b < i, ∀ z ∈ principal (s.push i w) (s.D (i+1)), z * s.chi b (i+1) ∈ V → z ∈ V
  reflect : ∀ V W : AddSubgroup A, ClosedR (s.D (i+1)) V → ClosedR (s.D (i+1)) W →
    p * s.push i w ∈ V → p * s.push i w ∈ W →
    (∀ a ∈ principal w (s.D i), s.push i a ∈ V → s.push i a ∈ W) →
    ∀ z ∈ principal (s.push i w) (s.D (i+1)), z ∈ V → z ∈ W

def walk (n : ℕ) : ℕ → A →+ A
  | 0 => AddMonoidHom.id A
  | k+1 => (s.push (n+k)).comp (walk n k)

def Good (n : ℕ) (w p : A) := ∀ k, s.Step (n+k) (s.walk n k w) p

theorem walk_succ (n k) (w : A) :
    s.walk n (k+1) w = s.walk (n+1) k (s.push n w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.push (n+(k+1)) _ = s.push (n+1+k) _
    rw [ih,show n+(k+1) = n+1+k by omega]

theorem good_succ {n w p} (g : s.Good n w p) : s.Good (n+1) (s.push n w) p := by
  intro k
  have h := g (k+1)
  rw [s.walk_succ,show n+(k+1) = n+1+k by omega] at h
  exact h

theorem next_p {i w p} {V : AddSubgroup A} (hv : ClosedR (s.S i) V)
    (pv : p*w ∈ V) : p*s.push i w ∈ s.next i V := by
  rw [← s.mult]
  exact s.push_mem hv pv

theorem cancel {i k w p} (g : s.Good i w p)
    {V : AddSubgroup A} (hv : ClosedR (s.S i) V) (pv : p*w ∈ V)
    {a b} (hi : b < i) {z : A} (ha : a ∈ principal w (s.D i))
    (hz : s.Depth i w k z) (hy : a + z * s.chi b i ∈ V)
    (test : ∀ u ∈ principal w (s.D i), a + u * s.chi b i ∈ V → u ∈ V) : z ∈ V := by
  induction k generalizing i w V a b z with
  | zero => exact test z hz hy
  | succ k ih =>
    obtain ⟨u,hu,t,ht,rfl⟩ := hz
    rw [add_mul,s.move _ _ hi,← add_assoc] at hy
    have nh := s.next_closed i V
    have np := s.next_p hv pv
    have gn := s.good_succ g
    have h₁ := (principal w (s.D i)).add_mem ha (closed_princ _ _ hu (s.cin _ _ hi))
    have h₂ := s.push_mem hv hy
    rw [map_add,s.back,← s.first i] at h₂
    have hm := ih gn nh np (Nat.lt_succ_self i) (s.in_new h₁)
      (s.depth_mul ht (Nat.lt_succ_of_lt hi)) h₂ (by
        rw [s.first]
        exact (g 0).separate _ (nh.smaller (s.ds _)) np _ h₁)
    have h₃ : a + u * s.chi b i ∈ V := by simpa using V.sub_mem hy (s.put_mem hm)
    have h₄ := ih gn nh np (Nat.lt_succ_of_lt hi)
      (principal (s.push i w) (s.D (i+1))).zero_mem ht (by simpa using hm) (by
        intro x hx h
        rw [zero_add] at h
        exact (g 0).inject _ (nh.smaller (s.ds _)) np _ hi x hx h)
    exact V.add_mem (test _ hu h₃) (s.put_mem h₄)

theorem split {i k w p} (g : s.Good i w p)
    {V : AddSubgroup A} (hv : ClosedR (s.S i) V) (pv : p*w ∈ V)
    {a z : A} (ha : a ∈ principal w (s.D i))
    (hz : s.Depth (i+1) (s.push i w) k z) (hy : a + s.put i z ∈ V) :
    a ∈ V ∧ z ∈ s.next i V := by
  have h := s.push_mem hv hy
  rw [map_add,s.back,← s.first i] at h
  have nh := s.next_closed i V
  have np := s.next_p hv pv
  have hh := s.cancel (s.good_succ g) nh np (Nat.lt_succ_self i) (s.in_new ha) hz h (by
    rw [s.first]; exact (g 0).separate _ (nh.smaller (s.ds _)) np _ ha)
  exact ⟨by simpa using V.sub_mem hy (s.put_mem hh),hh⟩

end RingResearch.Infinite.Stair
