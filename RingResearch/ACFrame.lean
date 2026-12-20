module

public import RingResearch.ACGenerate

@[expose] public section


/-!
# Successive slices and relations between coefficient vectors

A frame is an ordered system of coordinates for the old operator ring B.
Each slice can also be used in E, where we will attach a new variable.
-/

namespace RingResearch.Infinite
open MulOpposite

variable {A : Type} [Ring A] {E K B : Subring A} {t x : A}

theorem Slice.shrink (s : Slice E t x) (le : B ≤ E) (ht : t ∈ B) (hx : x ∈ B)
    (rat : Rational B) : Slice B t x :=
  ⟨ht,hx,s.one,fun _ h => s.finite _ (le h),rat⟩

theorem Slice.div_left (s : Slice B t x) {a : A} (ha : a ∈ B) :
    ∃ d ∈ central B t, ∃ b ∈ B, a = d+x*b := by
  obtain ⟨d,hd,b,hb,he⟩ := s.rev.divide (show op a ∈ B.op from ha)
  rw [Slice.central_op] at hd
  exact ⟨d.unop,hd,b.unop,hb,congrArg unop he⟩

theorem Slice.div_bound (s : Slice B t x) {a : A} (ha : a ∈ B) {n}
    (he : cut t (n+2) a = 0) : ∃ d ∈ central B t, ∃ b ∈ B, cut t (n+1) b = 0 ∧ a = d+x*b := by
  obtain ⟨d,hd,b,hb,rfl⟩ := s.div_left ha
  refine ⟨d,hd,b,hb,?_,rfl⟩
  rw [map_add,cut_after (show cut t 1 d = 0 from hd.2) (by omega : 1 ≤ n+2),zero_add] at he
  by_contra ne
  have nb : b ≠ 0 := fun e => ne (by rw [e,map_zero])
  obtain ⟨k,hk,hk'⟩ := (s.finite b hb).top nb
  have hl : n+1 ≤ k := not_lt.mp (fun h => ne (cut_after hk' h))
  have hx : cut t (1+1) x = 0 := by
    rw [cut_succ,show cut t 1 x = 1 from s.one,br_zero]; simp
  have hh := cut_top 1 k hx hk'
  rw [cut_after he (by omega : n+2 ≤ 1+k),show cut t 1 x = 1 from s.one,
    one_mul,Nat.choose_one_right] at hh
  exact hk (s.rat.cancel (show 1+k ≠ 0 by omega) (hh.symm.trans (smul_zero _).symm))

inductive Frame (E K : Subring A) : Subring A → Prop
  | base (le : K ≤ E) : Frame E K K
  | step {B : Subring A} {t x : A} (kb : K ≤ B) (be : B ≤ E) (ht : t ∈ K)
      (hx : x ∈ B) (s : Slice E t x) (old : Frame E K (central B t)) : Frame E K B

namespace Frame

theorem kb (f : Frame E K B) : K ≤ B := by
  cases f with
  | base => exact le_rfl
  | step h => exact h

theorem be (f : Frame E K B) : B ≤ E := by
  cases f with
  | base h => exact h
  | step _ h => exact h

theorem rev (f : Frame E K B) : Frame E.op K.op B.op := by
  induction f with
  | base h => exact .base (Subring.op_le_op_iff.mpr h)
  | @step C t x kb be ht hx s _ ih =>
    exact .step (t := -op t) (x := op x) (Subring.op_le_op_iff.mpr kb) (Subring.op_le_op_iff.mpr be)
      (K.op.neg_mem ht) hx s.rev (by rw [Slice.central_op]; exact ih)

theorem reduce (f : Frame E K B)
    {U : AddSubgroup A} (cl : ∀ a ∈ K, ∀ y ∈ U, br a y ∈ U)
    {z} (hz : z ∈ B) (hu : z ∈ U) (ne : z ≠ 0) : ∃ a ∈ K, a ∈ U ∧ a ≠ 0 := by
  induction f generalizing z with
  | base => exact ⟨z,hz,hu,ne⟩
  | @step B t x kb be ht hx s _ ih =>
    obtain ⟨n,nz,h⟩ := (s.finite z (be hz)).top ne
    have mem (j) : cut t j z ∈ U := by
      induction j with
      | zero => exact hu
      | succ _ h' => exact cl _ ht _ h'
    exact ih ⟨cut_mem (kb ht) hz n,h⟩ (mem n) nz

end Frame

def multPair (a : A) (z : A × A) : A × A := (a*z.1,a*z.2)

def spread (S : Set A) (G : AddSubgroup (A × A)) : AddSubgroup (A × A) :=
  AddSubgroup.closure {z | ∃ a ∈ S, ∃ w ∈ G, multPair a w = z}

theorem spread.mul {S : Set A} {G : AddSubgroup (A × A)} {a w} (ha : a ∈ S) (hw : w ∈ G) :
    multPair a w ∈ spread S G := AddSubgroup.subset_closure ⟨_,ha,_,hw,rfl⟩

theorem spread.ind {S : Set A} {G : AddSubgroup (A × A)} {p : A × A → Prop}
    (gen : ∀ a ∈ S, ∀ w ∈ G, p (multPair a w)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y)) (neg : ∀ x, p x → p (-x))
    {z} (hz : z ∈ spread S G) : p z := by
  induction hz using AddSubgroup.closure_induction with
  | mem z h => obtain ⟨a,ha,w,hw,rfl⟩ := h; exact gen a ha w hw
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | neg a _ ha => exact neg a ha

def Functional (G : AddSubgroup (A × A)) : Prop := ∀ w ∈ G, w.1 = 0 → w.2 = 0

theorem Functional.eq {G : AddSubgroup (A × A)} (g : Functional G)
    {u v : A × A} (hu : u ∈ G) (hv : v ∈ G) (he : u.1 = v.1) : u.2 = v.2 :=
  sub_eq_zero.mp (g _ (G.sub_mem hu hv) (sub_eq_zero.mpr he))

end RingResearch.Infinite
