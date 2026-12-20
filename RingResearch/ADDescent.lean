module

public import RingResearch.ADPull
public import RingResearch.ADStage

@[expose] public section


/-!
# Every nonzero principal cyclic quotient has finite dimension
-/

namespace RingResearch.Infinite.Stair
variable {A : Type} [Ring A] (s : Stair A)

theorem small_descent (g : s.Tests) (d : ∀ i, Small (s.D i))
    (step : ∀ i, ∀ p ∈ s.S i, Cyclic (s.S (i+1)) p → SmallC (s.S (i+1)) p →
      Cyclic (s.S i) p ∧ SmallC (s.S i) p) :
    ∀ p ∈ s.S 0, p ≠ 0 → SmallC (s.S 0) p := by
  intro p hp nz
  have hm : Monotone s.S := monotone_nat_of_le_succ s.sn
  obtain ⟨n,hn⟩ := g.eventually p hp nz
  have hc := s.cyclic hn
  have hd := s.small_cyclic hn (d _)
  clear hn
  induction n with
  | zero => exact hd
  | succ n ih =>
    obtain ⟨cp,dp⟩ := step n p (hm (Nat.zero_le _) hp) hc hd
    exact ih cp dp

theorem small_ordinary (g : s.Tests) (d : ∀ i, Small (s.D i))
    (f : ∀ i, s.FirstKernel i (s.D i))
    (prod : ∀ i, ∀ t ∈ s.S (i+1), s.X i * t ∈ s.S i) :
    ∀ p ∈ s.S 0, p ≠ 0 → SmallC (s.S 0) p := by
  apply s.small_descent g d
  intro i p hp h ep
  have r : Restrict (s.S (i+1)) (s.S i) (s.D i) (s.X i) := by
    refine ⟨s.ds i,s.sn i,s.ds _ (s.xin i),?_,s.reg i,?_⟩
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := in_principal.mp hz
      exact prod i t ht
    · exact fun _ hv hx _ hz hy => s.all_kernel (g.x i) (f i) hv hx hz hy
  exact ⟨r.pull h (s.cyclic (g.x i)),r.small_pull (d i) hp h (s.cyclic (g.x i)) ep
    (s.small_cyclic (g.x i) (d _))⟩

theorem small_reversed (g : s.Tests) (d : ∀ i, Small (s.D i))
    (f : ∀ i, ∃ B, Small B ∧ s.FirstKernel i B ∧
      Partner (s.S (i+1)) (s.S i) (s.D i) B (s.X i)) :
    ∀ p ∈ s.S 0, p ≠ 0 → SmallC (s.S 0) p := by
  apply s.small_descent g d
  intro i p _ h ep
  obtain ⟨B,db,fb,b⟩ := f i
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
  have inv : ∀ z ∈ s.D i, ∃ a ∈ T, X*z = a*X := by
    intro z hz
    obtain ⟨a,ha,he⟩ := b.original z hz
    exact ⟨a,b.bt ha,he⟩
  exact ⟨r.mirror (s.reg i) (s.ds i) ((s.ds i).trans (s.sn i)) b.tx b.decompose inv
      (fun _ hy => hy.2) h,
    r.small_mirror db (d i) (s.ds i) ((s.ds i).trans (s.sn i)) b.tx b.decompose inv
      (fun _ hy => hy.2) h ep⟩

end RingResearch.Infinite.Stair
