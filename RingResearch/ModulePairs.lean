module

public import RingResearch.ModuleVersion

@[expose] public section


/-! # All three pairs in the actual successive-quotient definition. -/

namespace RingResearch

def ModulePair (l r : Ord) : Prop :=
  ∃ (A : Type) (_ : Ring A), IsDomain A ∧ IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
    KrullEq A l A ∧ KrullEq Aᵐᵒᵖ r Aᵐᵒᵖ

theorem Realizes.modulePair {l r : Ord} (h : Realizes l r) : ModulePair l r := by
  obtain ⟨A,ring,hd,hl,hr,h₁,h₂⟩ := h
  exact ⟨A,ring,hd,hl,hr,krullEq_iff.mpr h₁,krullEq_iff.mpr h₂⟩

theorem problem5_pairs :
    ModulePair 2 3 ∧ ModulePair 2 (Ordinal.omega0 + 1) ∧ ModulePair (Ordinal.omega0 + 1) 2 :=
  ⟨two_three.modulePair,two_omega_succ.modulePair,omega_succ_two.modulePair⟩

end RingResearch
