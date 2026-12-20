module

public import RingResearch.ADWindow
public import RingResearch.ACScalar

@[expose] public section


/-!
# Dimension bounds for the finite stages and the protected cyclic quotients
-/

namespace RingResearch.Infinite
open Set Filter Order

variable {A F : Type} [Ring A] [Field F] {T K E : Subring A}

theorem scalar.dim (u : F →+* A) (K : Subfield F) : Small (scalar u K) := by
  let B := scalar u K
  let f : Rights B → Prop := fun W => ∃ x ∈ W.val, x ≠ 0
  refine ⟨0,Dev.pullStrict (dev_of_wf (X := Prop) _) (g := f) ?_⟩
  intro V W l
  refine lt_of_le_not_ge (fun ⟨x,hx,nx⟩ => ⟨x,l.le (show x ∈ V.val from hx),nx⟩) ?_
  intro h
  apply l.not_ge
  intro y hy
  by_cases z : y = 0
  · rw [z]; exact V.val.zero_mem
  obtain ⟨x,hx,nx⟩ := h ⟨y,hy,z⟩
  obtain ⟨b,hb,e⟩ := scalar.inverse (V.property.2.1 hx) nx
  have one : (1:A) ∈ V.val := e ▸ V.property.2.2 hx hb
  simpa using V.property.2.2 one (W.property.2.1 hy)

theorem Slice.dim {t x : A} (s : Slice T t x)
    (h : Regular (central T t)) (hd : Small (central T t)) : Small T := by
  obtain ⟨n,hn⟩ := hd
  have := h.wf
  let f (W : Rights T) : ℕ →o Rights (central T t) :=
    ⟨fun i => ⟨heads T t W.val i,
      heads_closed (W.property.2.2.smaller (central_le T t)) i⟩,
      fun _ _ le => s.heads_mono W.property.2.2 le⟩
  refine ⟨n+1,?_⟩
  unfold Dim
  rw [Nat.cast_succ,← succ_eq_add_one]
  refine (flag_dev hn).pullStrict (g := f) ?_
  intro U V lt
  have le : U.val ≤ V.val := lt.le
  exact lt_of_le_not_ge (fun i => heads_le le i)
    (fun h' => lt.not_ge (s.heads_detect le V.property.2.1 (fun j => h' j)))

theorem Frame.dim (f : Frame E K T) (rat : Rational K) (r : Regular K)
    (d : Small K) : Regular T ∧ Small T := by
  induction f with
  | base => exact ⟨r,d⟩
  | @step B t x kb be ht hx s _ ih =>
    have sub := s.shrink be (kb ht) hx (rat.inc kb)
    exact ⟨sub.ascend ih.1,sub.dim ih.1 ih.2⟩

theorem Stair.small_cyclic (s : Stair A) {n p}
    (g : s.Good n 1 p) (d : Small (s.D n)) : SmallC (s.S n) p := by
  obtain ⟨m,hm⟩ := d
  have := (s.reg n).wf
  let f (V : Win (s.S n) (principal p (s.S n)) (s.S n).toAddSubgroup) :
      ℕ →o Rights (s.D n) :=
    ⟨fun i => ⟨s.flag n V.val i,bot_le,inf_le_left,s.flag_cl V.property.2.2 i⟩,
      fun _ _ le => s.flag_incr V.property.2.2 le⟩
  refine ⟨m+1,?_⟩
  unfold Dim
  rw [Nat.cast_succ,← succ_eq_add_one]
  refine (flag_dev hm).pullStrict (g := f) ?_
  intro U V lt
  have le : U.val ≤ V.val := lt.le
  exact lt_of_le_not_ge (fun i => s.flag_mon _ i le)
    (fun h' => lt.not_ge (s.detect g V.property U.property (fun j => h' j)))

end RingResearch.Infinite
