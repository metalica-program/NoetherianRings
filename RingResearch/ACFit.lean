module

public import RingResearch.ACTransport

@[expose] public section


/-!
# A generation criterion giving both orientations of the normal form
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {S B E : Subring A} {T x y : A}

theorem br_op (x y : A) : br (op x) (op y) = -op (br x y) := by
  rw [br_eq,br_eq,op_sub,op_mul,op_mul,neg_sub]

theorem br_neg (t x : A) : br (-t) x = -br t x := by
  rw [br_eq,br_eq,neg_mul,mul_neg,neg_sub_neg,neg_sub]

theorem br_vert (x y : A) : br (op x) (-op y) = op (br x y) := by
  rw [map_neg,br_op,neg_neg]

theorem Guards.rev (g : Guards S x) : Guards S.op (op x) := by
  intro y hy
  rw [← op_unop y,br_op]
  exact S.op.neg_mem (g _ hy)

theorem Guards.neg (g : Guards S x) : Guards S (-x) := by
  intro y hy
  rw [br_neg]; exact S.neg_mem (g _ hy)

def Fits (S : Subring A) (T : A) (B E : Subring A) : Prop :=
  ∀ R : Subring A, S ≤ R → T ∈ R →
    (∀ z ∈ B, Guards S z → br z T ∈ R → z ∈ R) → E ≤ R

theorem Fits.rev (f : Fits S T B E) : Fits S.op (-op T) B.op E.op := by
  intro R le ht old
  have rt : T ∈ R.unop := show op T ∈ R from R.neg_mem_iff.mp ht
  have re : E ≤ R.unop := by
    apply f _ (fun _ h => le h) rt
    intro z hz g h
    apply old (op z) hz g.rev
    rw [br_vert]; exact h
  exact fun _ h => re h

theorem Fits.normal (f : Fits (scalar u L) T B E) (be : B ≤ E)
    (le : scalar u L ≤ E) (te : T ∈ E) (g : Guards (scalar u L) T) :
    Normal u L T B E := by
  refine ⟨be,le,te,rows.full ?_⟩
  have ht := rows.actT (U := (B : Set A)) (fun _ hf => g.field hf)
  apply f _ (action_le.mpr rows.closed) ht
  intro z hz gz zt
  exact rows.actB hz ht zt (fun _ hf => action_le.mpr rows.closed (gz _ (scalar.mk hf)))

theorem Fits.reverse (f : Fits (scalar u L) T B E) (be : B ≤ E) (le : scalar u L ≤ E)
    (te : T ∈ E) (g : Guards (scalar u L) T) :
    Normal (opp u) L (-op T) B.op E.op := by
  refine Fits.normal ?_ (Subring.op_le_op_iff.mpr be) ?_ (E.op.neg_mem te) ?_
  · rw [scalar.opp_eq]
    exact f.rev
  · rw [scalar.opp_eq]; exact Subring.op_le_op_iff.mpr le
  · rw [scalar.opp_eq]; exact g.rev.neg

def Chart.reverse (r : Chart u K L T B E) (f : Fits (scalar u L) T B E)
    (g : Guards (scalar u L) T) :
    Chart (opp u) K L (-op T) B.op E.op where
  toNormal := f.reverse r.sub r.field r.vert g
  t := r.t
  kl := r.kl
  kt c hc := by
    rw [opp_apply,mul_neg,neg_mul,← op_mul,← op_mul,r.kt c hc]
  frame := by rw [scalar.opp_eq]; exact r.frame.rev
  slice := by
    have h := r.slice
    refine ⟨h.tin,E.op.neg_mem h.xin,?_,?_,h.rat.op⟩
    · rw [opp_apply,br_vert,h.one,op_one]
    · intro z hz
      obtain ⟨n,hn⟩ := h.finite z.unop hz
      exact ⟨n,by rw [opp_apply,← op_unop z,cut_op,hn,op_zero,mul_zero]⟩

end RingResearch.Infinite
