module

public import RingResearch.ACFlags

@[expose] public section


/-!
# Recovering both Noetherian conditions from the local tests
-/

namespace RingResearch.Infinite.Stair

variable {A : Type} [Ring A] (s : Stair A)

/-- The horizontal part of every cyclic quotient at the first step. -/
def FirstKernel (i : ℕ) (B : Subring A) : Prop :=
  ∀ V : AddSubgroup A, ClosedR (s.D (i+1)) V → s.X i ∈ V →
    ∀ b ∈ s.D (i+1), b * s.X i ∈ V → ∃ d ∈ B, b - d ∈ V

theorem all_kernel {i} {B : Subring A} (g : s.Good (i+1) 1 (s.X i))
    (f : s.FirstKernel i B)
    {V : AddSubgroup A} (hv : ClosedR (s.S (i+1)) V) (xv : s.X i ∈ V)
    {z} (hz : z ∈ s.S (i+1)) (h : z * s.X i ∈ V) : ∃ d ∈ B, z - d ∈ V := by
  have hx : s.X i * 1 ∈ V := by rwa [mul_one]
  obtain ⟨k,hk⟩ := s.depth hz
  cases k with
  | zero =>
    exact f V (hv.smaller (s.ds _)) xv _ (principal_le (s.D _).one_mem hk) h
  | succ k =>
    obtain ⟨a,ha,y,hy,rfl⟩ := hk
    have de := s.depth_mul hy (show i < i+1+1 by omega)
    have h₁ := closed_princ _ _ ha (s.xin i)
    rw [add_mul,← s.first i,s.move i (i+1) (Nat.lt_succ_self i)] at h
    rw [s.first i] at h
    obtain ⟨ah,yh⟩ := s.split g hv hx h₁ de h
    obtain ⟨d,hd,ad⟩ := f V (hv.smaller (s.ds _)) xv a
      (principal_le (s.D _).one_mem ha) ah
    have nh := s.next_closed (i+1) V
    have np := s.next_p hv hx
    have yn := s.cancel (s.good_succ g) nh np (show i < i+1+1 by omega)
      (principal _ _).zero_mem hy (by simpa only [zero_add] using yh) (by
        intro u hu uu
        rw [zero_add] at uu
        exact (g 0).inject _ (nh.smaller (s.ds _)) np _ (Nat.lt_succ_self _) u hu uu)
    refine ⟨d,hd,?_⟩
    rw [add_sub_right_comm]
    exact V.add_mem ad (s.put_mem yn)

structure Tests : Prop where
  x : ∀ i, s.Good (i+1) 1 (s.X i)
  eventually : ∀ p ∈ s.S 0, p ≠ 0 → ∃ n, s.Good n 1 p

theorem descent (g : s.Tests)
    (step : ∀ i, ∀ p ∈ s.S i, Cyclic (s.S (i+1)) p → Cyclic (s.S i) p) :
    Regular (s.S 0) := by
  apply regular_of_cyclic
  intro p hp nz
  have hm : Monotone s.S := monotone_nat_of_le_succ s.sn
  obtain ⟨n,hn⟩ := g.eventually p hp nz
  have hc := s.cyclic hn
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact ih (step n p (hm (Nat.zero_le _) hp) hc)

theorem ordinary (g : s.Tests)
    (f : ∀ i, s.FirstKernel i (s.D i))
    (prod : ∀ i, ∀ t ∈ s.S (i+1), s.X i * t ∈ s.S i) :
    Regular (s.S 0) := by
  apply s.descent g
  intro i p _ h
  have r : Restrict (s.S (i+1)) (s.S i) (s.D i) (s.X i) := by
    refine ⟨s.ds i,s.sn i,s.ds _ (s.xin i),?_,s.reg i,?_⟩
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := in_principal.mp hz
      exact prod i t ht
    · exact fun _ hv hx _ hz hy => s.all_kernel (g.x i) (f i) hv hx hz hy
  exact r.pull h (s.cyclic (g.x i))

structure Partner (T R D B : Subring A) (X : A) : Prop where
  reg : Regular B
  bt : B ≤ T
  decompose : ∀ z ∈ R, ∃ d ∈ D, ∃ t ∈ T, d + t*X = z
  tx : ∀ t ∈ T, t*X ∈ R
  original : ∀ d ∈ D, ∃ b ∈ B, X*d = b*X
  other : ∀ b ∈ B, ∃ d ∈ D, b*X = X*d

theorem reversed (g : s.Tests)
    (f : ∀ i, ∃ B, s.FirstKernel i B ∧
      Partner (s.S (i+1)) (s.S i) (s.D i) B (s.X i)) : Regular (s.S 0) := by
  apply s.descent g
  intro i p _ h
  obtain ⟨B,fb,b⟩ := f i
  let T := s.S (i+1)
  let R := s.S i
  let X := s.X i
  have xt : X ∈ T := s.ds _ (s.xin i)
  let S : Subring A := {
    carrier := {y | y ∈ T ∧ ∃ d ∈ R, y*X = X*d}
    zero_mem' := ⟨T.zero_mem,0,R.zero_mem,by simp⟩
    one_mem' := ⟨T.one_mem,1,R.one_mem,by simp⟩
    add_mem' := by
      rintro y z ⟨yt,a,ha,ea⟩ ⟨zt,d,hd,ed⟩
      exact ⟨T.add_mem yt zt,a+d,R.add_mem ha hd,by rw [add_mul,ea,ed,mul_add]⟩
    mul_mem' := by
      rintro y z ⟨yt,a,ha,ea⟩ ⟨zt,d,hd,ed⟩
      exact ⟨T.mul_mem yt zt,a*d,R.mul_mem ha hd,by rw [mul_assoc,ed,← mul_assoc,ea,mul_assoc]⟩
    neg_mem' := by
      rintro y ⟨yt,d,hd,ed⟩
      exact ⟨T.neg_mem yt,-d,R.neg_mem hd,by rw [neg_mul,ed,mul_neg]⟩
  }
  have r : Restrict T S B X := by
    refine ⟨?_,fun _ hy => hy.1,xt,?_,b.reg,?_⟩
    · intro y hy
      obtain ⟨d,hd,he⟩ := b.other _ hy
      exact ⟨b.bt hy,d,s.ds i hd,he⟩
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := in_principal.mp hz
      exact ⟨T.mul_mem xt ht,t*X,b.tx t ht,mul_assoc _ _ _⟩
    · exact fun _ hv hx _ hz hy => s.all_kernel (g.x i) fb hv hx hz hy
  refine r.mirror (s.reg i) (s.ds i) ((s.ds i).trans (s.sn i)) b.tx b.decompose ?_
    (fun _ hy => hy.2) h
  intro d hd
  obtain ⟨a,ha,he⟩ := b.original d hd
  exact ⟨a,b.bt ha,he⟩

end RingResearch.Infinite.Stair
