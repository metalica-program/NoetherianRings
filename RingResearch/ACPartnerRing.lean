module

public import RingResearch.ACFinite

@[expose] public section


/-!
# The two old subrings of one finite stage
-/

namespace RingResearch.Infinite.Family
open MulOpposite

variable {A F : Type} [Ring A] [Field F] (p : Family A F)

def correction (i n : ℕ) := p.u (p.Xd i (p.h n)) * p.u ((p.jet n).g 0)

def Z (i n : ℕ) := p.X i - p.correction i n

def partner (n : ℕ) : Subring A :=
  Subring.closure {z | z ∈ p.k n ∨ ∃ i < n, p.Z i n = z}

theorem cp {i n} (h : i < n) : p.correction i n ∈ p.k (n+1) :=
  p.factor h (Nat.lt_succ_self _)

theorem across {i n} (h : i < n) : p.X i*p.X n = p.X n*p.Z i n := by
  have he := p.on_ops _ _ h
  change p.X i*p.X n - p.X n*p.X i = -(p.X n * p.correction i n) at he
  rw [Z,mul_sub]
  exact sub_eq_iff_eq_add.mp he |>.trans (by rw [sub_eq_add_neg,add_comm])

theorem zmove {i n} (h : i < n) : br (p.Z i n) (p.X n) = p.correction i n * p.X n := by
  rw [br_eq,← p.across h,Z,sub_mul,sub_sub_cancel]

theorem zguard (i n l) : Guards (p.k l) (p.Z i n) := by
  apply (p.all_field l i).sub
  apply Guards.of_central
  intro y hy
  rw [correction,← map_mul]
  obtain ⟨f,_,rfl⟩ := scalar_in.mp hy
  exact scalar.br _ _ _

theorem kp (n) : p.k n ≤ p.partner n := fun _ h => Subring.subset_closure (Or.inl h)

theorem zp {i n} (h : i < n) : p.Z i n ∈ p.partner n :=
  Subring.subset_closure (Or.inr ⟨i,h,rfl⟩)

theorem pe (n) : p.partner n ≤ p.D (n+1) := by
  apply Subring.closure_le.mpr
  rintro z (hz|⟨i,hi,rfl⟩)
  · exact p.mono (Nat.le_succ _) (p.kd _ hz)
  · exact (p.D _).sub_mem (p.dx (by omega)) (p.kd _ (p.cp hi))

theorem rail (n) : Rail (p.D n) (p.partner n) (p.X n) := by
  apply Rail.of_le
  · apply p.seg_le
    · exact fun _ hz => ⟨_,p.kp n hz,p.old le_rfl hz⟩
    · exact fun _ _ hi => ⟨_,p.zp hi,p.across hi⟩
  · suffices le : p.partner n ≤ (transport (op (p.X n)) (p.D n).op).unop from
      fun _ hz => le hz
    apply Subring.closure_le.mpr
    rintro z (hz|⟨i,hi,rfl⟩)
    · exact ⟨op z,p.kd n hz,congrArg op (p.old le_rfl hz).symm⟩
    · exact ⟨op (p.X i),p.dx hi,congrArg op (p.across hi).symm⟩

theorem original_fits (n) : Fits (p.k (n+1)) (p.X n) (p.D n) (p.D (n+1)) := by
  intro R le ht hz
  apply p.seg_le le
  intro i _ hi
  by_cases e : i = n
  · rwa [e]
  have h : i < n := by omega
  apply hz (p.X i) (p.dx h) (p.all_field _ _)
  rw [br_flip,p.on_ops _ _ h,neg_neg]
  exact R.mul_mem ht (le (p.cp h))

theorem partner_fits (n) : Fits (p.k (n+1)) (p.X n) (p.partner n) (p.D (n+1)) := by
  intro R le ht hz
  apply p.seg_le le
  intro i _ hi
  by_cases e : i = n
  · rwa [e]
  have h : i < n := by omega
  have he := hz _ (p.zp h) (p.zguard _ _ _) (by rw [p.zmove h]; exact R.mul_mem (le (p.cp h)) ht)
  simpa [Z] using R.add_mem he (le (p.cp h))

theorem original_norm (n) : Normal p.u (p.K (n+1)) (p.X n) (p.D n) (p.D (n+1)) :=
  (p.original_fits n).normal (p.mono (Nat.le_succ n)) (p.kd _) (p.dx (Nat.lt_succ_self _))
    (p.all_field _ _)

theorem partner_norm (n) : Normal p.u (p.K (n+1)) (p.X n) (p.partner n) (p.D (n+1)) :=
  (p.partner_fits n).normal (p.pe _) (p.kd _) (p.dx (Nat.lt_succ_self _)) (p.all_field _ _)

def chart [CharZero F] (n) :
    Chart p.u (p.K n) (p.K (n+1)) (p.X n) (p.D n) (p.D (n+1)) where
  toNormal := p.original_norm n
  t := p.t n
  kl := (p.jet n).kl
  kt _ hc := p.old le_rfl (scalar.mk hc)
  frame := p.frame (Nat.le_succ _)
  slice := p.slice (Nat.zero_le _) (Nat.lt_succ_self _)

def shifted [CharZero F] [Nontrivial A] (n) :
    Chart p.u (p.K n) (p.K (n+1)) (p.X n) (p.partner n) (p.D (n+1)) where
  toNormal := p.partner_norm n
  t := p.t n
  kl := (p.jet n).kl
  kt _ hc := p.old le_rfl (scalar.mk hc)
  frame := (p.chart n).frame.transport (p.good _).1 (p.chart n).vert (p.xne n)
    (fun _ h => p.old le_rfl h) (p.rail n) (p.pe n)
  slice := (p.chart n).slice

def reversed [CharZero F] (n) :
    Chart (opp p.u) (p.K n) (p.K (n+1)) (-op (p.X n)) (p.D n).op (p.D (n+1)).op :=
  (p.chart n).reverse (p.original_fits n) (p.all_field _ _)

end RingResearch.Infinite.Family
