module

public import RingResearch.ACOneVariable

@[expose] public section


/-!
# Descent to the variables actually needed by a rational expression
-/

noncomputable section
namespace RingResearch.Infinite.Space

variable {I F : Type} [Field F] (p : Space I F) {s t : Set I} {f : F}

theorem support (hf : f ∈ p.pool s) :
    ∃ w : Finset I, (w : Set I) ⊆ s ∧ f ∈ p.pool w := by
  classical
  induction hf using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨{i},by simpa, p.var (by simp)⟩
  | one => exact ⟨∅,by simp,(p.pool _).one_mem⟩
  | add _ _ _ _ hh hk =>
    obtain ⟨a,ha,ea⟩ := hh
    obtain ⟨b,hb,eb⟩ := hk
    exact ⟨a ∪ b,by simpa only [Finset.coe_union] using Set.union_subset ha hb,
      (p.pool _).add_mem (p.sub (by simp) ea) (p.sub (by simp) eb)⟩
  | neg _ _ h =>
    obtain ⟨w,hw,e⟩ := h
    exact ⟨w,hw,(p.pool _).neg_mem e⟩
  | inv _ _ h =>
    obtain ⟨w,hw,e⟩ := h
    exact ⟨w,hw,(p.pool _).inv_mem e⟩
  | mul _ _ _ _ hh hk =>
    obtain ⟨a,ha,ea⟩ := hh
    obtain ⟨b,hb,eb⟩ := hk
    exact ⟨a ∪ b,by simpa only [Finset.coe_union] using Set.union_subset ha hb,
      (p.pool _).mul_mem (p.sub (by simp) ea) (p.sub (by simp) eb)⟩

variable [CharZero F]

theorem remove {i} (hi : i ∉ t) (h : s ⊆ insert i t) (hf : f ∈ p.pool s)
    (he : p.partialD i f = 0) : f ∈ p.pool t := by
  have le : p.pool s ≤ frac (uni (p.pool t) (p.X i)) := by
    apply p.pool_le
    intro j hj
    apply frac.base
    rcases h hj with rfl | ht
    · exact uni.gen _ _
    · exact uni.base _ (p.var ht)
  exact uni.rational (p.pd i) (fun _ hw => p.erase hi hw) (p.same i) (le hf) he

theorem restrict (hf : f ∈ p.pool s) (e : ∀ i ∈ s, i ∉ t → p.partialD i f = 0) :
    f ∈ p.pool t := by
  classical
  obtain ⟨w,hw,h⟩ := p.support hf
  induction w using Finset.strongInductionOn with
  | _ w ih =>
    by_cases b : (w : Set I) ⊆ t
    · exact p.sub b h
    obtain ⟨i,hi,ne⟩ := Set.not_subset.mp b
    have sub : (↑(w.erase i) : Set I) ⊆ (w : Set I) := fun _ h => Finset.mem_of_mem_erase h
    apply ih (w.erase i) (Finset.erase_ssubset hi) (sub.trans hw)
    apply p.remove (i := i) (by simp) _ h (e _ (hw hi) ne)
    intro j hj
    by_cases e' : j = i
    · exact Or.inl e'
    · exact Or.inr (Finset.mem_erase.mpr ⟨e',hj⟩)

theorem constant (e : ∀ i ∉ t, p.partialD i f = 0) : f ∈ p.pool t :=
  p.restrict (p.total f) (fun i _ => e i)

end RingResearch.Infinite.Space
