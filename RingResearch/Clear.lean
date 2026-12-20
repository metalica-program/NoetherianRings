module

public import RingResearch.Localization

@[expose] public section


/-!
# Clearing denominators on the correct side
-/

namespace RingResearch.Model
noncomputable section

theorem common (f : Bits → H) (s : Finset Bits) :
    ∃ u : S, ∀ g ∈ s, ∃ b : B, f g * inc u.val = inc b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun g hg => (Finset.notMem_empty g hg).elim⟩
  | @insert g s _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨b,v,hv⟩ := denom (f g)
    refine ⟨u*v,?_⟩
    intro h hh
    change ∃ a, f h * inc (u.val * v.val) = inc a
    rw [map_mul]
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact ⟨b * u.val, by rw [mul_comm (inc u.val),← mul_assoc,hv,map_mul]⟩
    · obtain ⟨c,hc⟩ := hu h hh
      exact ⟨c * v.val, by rw [← mul_assoc,hc,map_mul]⟩

variable {P : Type} [PartialOrder P] (p : Listing P)

def polySum (s : Finset Bits) (f : Bits → B) : RingOf p :=
  ∑ g ∈ s, (twisted p).frame.term g (inc (f g))

theorem as_sum (x : RingOf p) (hx : x ≠ 0)
    (hi : ∀ g, ∃ b : B, (twisted p).frame.coeff g x = inc b) :
    ∃ s : Finset Bits, ∃ f : Bits → B, s.Nonempty ∧ (∀ g ∈ s, f g ≠ 0) ∧
      x = polySum p s f := by
  classical
  obtain ⟨t,ht⟩ := (twisted p).frame.finite x
  choose f hf using hi
  let s := t.filter (fun g => f g ≠ 0)
  have hs : ∀ g, g ∉ s → (twisted p).frame.coeff g x = 0 := by
    intro g hg
    by_cases hg' : g ∈ t
    · have hf' : f g = 0 := by
        by_contra h
        exact hg (Finset.mem_filter.mpr ⟨hg',h⟩)
      rw [hf,hf',map_zero]
    · exact ht g hg'
  have he : x = polySum p s f := by
    rw [polySum,← (twisted p).frame.expand x s hs]
    exact Finset.sum_congr rfl fun g _ => by rw [hf]
  refine ⟨s,f,?_,fun g hg => (Finset.mem_filter.mp hg).2,he⟩
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  exact hx (by rw [he,polySum,h,Finset.sum_empty])

theorem left_clear (x : RingOf p) :
    ∃ u : RingOf p, IsUnit u ∧ ∀ g, ∃ b, (twisted p).frame.coeff g (u*x) = inc b := by
  obtain ⟨s,hs⟩ := (twisted p).frame.finite x
  obtain ⟨u,hu⟩ := common (fun g => (twisted p).frame.coeff g x) s
  refine ⟨(twisted p).frame.scalar (inc u.val),(unit u).map _,?_⟩
  intro g
  rw [(twisted p).frame.coeff_scalar,mul_comm]
  by_cases hg : g ∈ s
  · exact hu g hg
  · exact ⟨0,by rw [hs g hg,zero_mul,map_zero]⟩

theorem right_clear (x : RingOf p) :
    ∃ u : RingOf p, IsUnit u ∧ ∀ g, ∃ b, (twisted p).frame.coeff g (x*u) = inc b := by
  obtain ⟨s,hs⟩ := (twisted p).frame.finite x
  obtain ⟨u,hu⟩ := common (fun g => action.act g ((twisted p).frame.coeff g x)) s
  refine ⟨(twisted p).frame.scalar (inc u.val),(unit u).map _,?_⟩
  intro g
  rw [(twisted p).frame.coeff_mul_scalar]
  by_cases hg : g ∈ s
  · obtain ⟨b,hb⟩ := hu g hg
    have he := congrArg (action.act g) hb
    rw [map_mul,action.twice,act_inc g b] at he
    exact ⟨ρ.act g b,he⟩
  · exact ⟨0,by rw [hs g hg,zero_mul,map_zero]⟩

end
end RingResearch.Model
