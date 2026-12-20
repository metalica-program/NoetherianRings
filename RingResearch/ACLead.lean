module

public import RingResearch.ACContract

@[expose] public section


/-!
# Ascending chains via the leading coefficient in a slice

For a right ideal of T these ideals of the coefficient ring increase with
degree. For a coefficient submodule containing a monic right ideal, they
are full in all sufficiently large degrees.
-/

namespace RingResearch.Infinite

variable {A : Type} [Ring A]

def heads (T : Subring A) (t : A) (V : AddSubgroup A) (n : ℕ) :=
  (central T t).toAddSubgroup ⊓ V.map (cut t n)

variable {T : Subring A} {t x : A} {V W : AddSubgroup A}

theorem heads_le (h : V ≤ W) (n) : heads T t V n ≤ heads T t W n :=
  inf_le_inf le_rfl (AddSubgroup.map_mono h)

theorem heads_closed (cv : ClosedR (central T t) V) (n) :
    InWindow (central T t) ⊥ (central T t).toAddSubgroup (heads T t V n) := by
  refine ⟨bot_le,inf_le_left,?_⟩
  intro a ha b hb
  obtain ⟨y,hy,he⟩ := AddSubgroup.mem_map.mp ha.2
  exact ⟨(central T t).mul_mem ha.1 hb,
    AddSubgroup.mem_map.mpr ⟨y*b,cv hy hb,by rw [cut_r hb.2,he]⟩⟩

namespace Slice
variable (s : Slice T t x)
include s

theorem heads_mono (cv : ClosedR T V) : Monotone (heads T t V) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp ha.2
  apply (s.rat.central t).mem (heads_closed (cv.smaller (central_le T t)) _).2.2
    (Nat.succ_ne_zero n)
  exact ⟨(central T t).toAddSubgroup.nsmul_mem ha.1 _,
    AddSubgroup.mem_map.mpr ⟨y*x,cv hy s.xin,s.lead ha.1.2⟩⟩

theorem heads_detect (le : V ≤ W) (wt : W ≤ T.toAddSubgroup)
    (h : ∀ n, heads T t W n ≤ heads T t V n) : W ≤ V := by
  intro z hz
  obtain ⟨n,hn⟩ := s.finite _ (wt hz)
  induction n generalizing z with
  | zero =>
    have he := h 0 (show z ∈ heads T t W 0 from
      ⟨⟨wt hz,hn⟩,AddSubgroup.mem_map.mpr ⟨_,hz,rfl⟩⟩)
    obtain ⟨a,ha,rfl⟩ := AddSubgroup.mem_map.mp he.2
    exact ha
  | succ n ih =>
    have he := h (n+1) (show cut t (n+1) z ∈ heads T t W (n+1) from
      ⟨⟨cut_mem s.tin (wt hz) _,hn⟩,AddSubgroup.mem_map.mpr ⟨_,hz,rfl⟩⟩)
    obtain ⟨a,ha,ea⟩ := AddSubgroup.mem_map.mp he.2
    have hh := ih (W.sub_mem hz (le ha)) (by rw [map_sub,ea,sub_self])
    exact (sub_add_cancel z a) ▸ V.add_mem hh ha

theorem ascend (h : Regular (central T t)) : Regular T := by
  intro f hf w
  obtain ⟨n,hn⟩ := h.grid (fun i => heads T t (f i))
    (fun i => heads_closed ((w i).2.2.smaller (central_le T t)))
    (fun _ _ _ e => heads_le (hf e) _) (fun i => s.heads_mono (w i).2.2)
  exact ⟨n,fun m hm => le_antisymm (hf hm)
    (s.heads_detect (hf hm) (w m).2.1 (fun j => (hn _ hm j).ge))⟩

theorem finite_quotient (h : Regular T) {p : A} {d} {c : A}
    (hc : c ∈ central T t) (he : cut t d p * c = 1) :
    Noeth (central T t) (principal p T) T.toAddSubgroup := by
  intro f hf w
  have full (j) (hj : d ≤ j) (i) : (central T t).toAddSubgroup ≤ heads T t (f i) j := by
    refine le_trans ?_ (heads_le (w i).1 _)
    refine le_trans ?_ (s.heads_mono (closed_princ T p) hj)
    intro a ha
    refine ⟨ha,AddSubgroup.mem_map.mpr ⟨p*(c*a),
      in_principal.mpr ⟨c*a,T.mul_mem hc.1 ha.1,rfl⟩,?_⟩⟩
    rw [cut_r ((central T t).mul_mem hc ha).2,← mul_assoc,he,one_mul]
  have bound (k : ℕ) : ∃ n, ∀ m ≥ n, ∀ j < k, heads T t (f n) j = heads T t (f m) j := by
    induction k with
    | zero => exact ⟨0,fun _ _ j hj => by omega⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨l,hl⟩ := s.regular h (fun i => heads T t (f i) k)
        (fun _ _ e => heads_le (hf e) _) (fun i => heads_closed (w i).2.2 _)
      refine ⟨max n l,fun m hm j hj => ?_⟩
      by_cases e : j = k
      · subst j
        exact (hl _ (le_max_right n l)).symm.trans (hl _ (by omega))
      · exact (hn _ (le_max_left n l) j (by omega)).symm.trans (hn _ (by omega) _ (by omega))
  obtain ⟨n,hn⟩ := bound d
  refine ⟨n,fun m hm => le_antisymm (hf hm) (s.heads_detect (hf hm) (w m).2.1 ?_)⟩
  intro j
  by_cases e : j < d
  · exact (hn m hm j e).ge
  · exact le_trans inf_le_left (full j (by omega) n)

end Slice
end RingResearch.Infinite
