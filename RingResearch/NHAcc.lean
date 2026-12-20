module

public import RingResearch.NHHoriz

@[expose] public section


/-!
# Ascending chain condition for the kernel of X-1
-/

namespace RingResearch.Height

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}

theorem stop_sum {f : ℕ → AddSubgroup T} (hf : Monotone f) (L : AddSubgroup T)
    (hi : Stops (fun n => f n ⊓ L)) (hs : Stops (fun n => f n ⊔ L)) : Stops f := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨s,hs⟩ := hs
  let d := max i s
  have id' : i ≤ d := le_max_left _ _
  have sd : s ≤ d := le_max_right _ _
  refine ⟨d,?_⟩
  intro n hn
  apply le_antisymm (hf hn)
  intro x hx
  have he : f n ⊔ L = f d ⊔ L := (hs n (sd.trans hn)).symm.trans (hs d sd)
  have hx' : x ∈ f d ⊔ L := he ▸ (le_sup_left : f n ≤ f n ⊔ L) hx
  obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx'
  have hi' : f n ⊓ L = f d ⊓ L := (hi n (id'.trans hn)).symm.trans (hi d id')
  have hz' : z ∈ f n ⊓ L := ⟨by simpa using (f n).sub_mem hx (hf hn hy),hz⟩
  rw [hi'] at hz'
  exact (f d).add_mem hy hz'.1

theorem stop_tail {X : Type} {f : ℕ → X} {d : ℕ}
    (h : Stops fun n => f (d+n)) : Stops f := by
  obtain ⟨i,hi⟩ := h
  refine ⟨d+i,?_⟩
  intro n hn
  simpa only [Nat.add_sub_of_le (show d ≤ n by omega)] using hi (n-d) (by omega)

namespace Poly

variable (E : Poly σ T)

def Stable (k : Type) [Field k] [Algebra k H] (V : AddSubgroup T) : Prop :=
  ∀ (c : k) (z : T), z ∈ V → E.scalar k c * z ∈ V

theorem stop_line {U : AddSubgroup T} {v : T} {f : ℕ → AddSubgroup T}
    (hf : Monotone f) (sf : ∀ n, E.Stable k (f n)) (uf : ∀ n, U ≤ f n)
    (fv : ∀ n, ∀ z ∈ f n, ∃ c, z - E.scalar k c * v ∈ U) : Stops f := by
  by_cases h : ∃ i, v ∈ f i
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,fun n hn => le_antisymm (hf hn) ?_⟩
    intro z hz
    obtain ⟨c,hc⟩ := fv n z hz
    simpa using (f i).add_mem (uf i hc) (sf i c v hi)
  · refine ⟨0,fun n _ => le_antisymm (hf (Nat.zero_le _)) ?_⟩
    intro z hz
    obtain ⟨c,hc⟩ := fv n z hz
    by_cases nz : c = 0
    · rw [nz,map_zero,zero_mul,sub_zero] at hc
      exact uf 0 hc
    · have h₁ : E.scalar k c * v ∈ f n := by simpa using (f n).sub_mem hz (uf n hc)
      have h₂ := sf n c⁻¹ _ h₁
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nz,map_one,one_mul] at h₂
      exact (h ⟨n,h₂⟩).elim

theorem stop_kernel [IsNoetherianRing H] (S : Separates k σ) (U : Ideal T)
    {f : ℕ → AddSubgroup T} (hf : Monotone f) (sf : ∀ n, E.Stable k (f n))
    (uf : ∀ n, U.toAddSubgroup ≤ f n) (wf : ∀ n, ∀ z ∈ f n, E.w * z ∈ U) : Stops f := by
  have := E.noeth
  have wfgt : WellFounded (fun x y : Ideal T => y < x) := wellFounded_gt
  induction U using wfgt.induction generalizing f with
  | h U ih =>
    by_cases ex : ∃ v, E.w * v ∈ U ∧ v ∉ U
    · obtain ⟨L,v,ul,vl,hl⟩ := E.layer S U ex
      apply stop_sum hf L.toAddSubgroup
      · refine E.stop_line (v := v) (U := U.toAddSubgroup) (k := k)
          (fun _ _ h => inf_le_inf (hf h) le_rfl) ?_ ?_ ?_
        · exact fun n c z hz => ⟨sf n c z hz.1,L.mul_mem_left _ hz.2⟩
        · exact fun n => le_inf (uf n) (Submodule.toAddSubgroup_mono ul.le)
        · exact fun n z hz => hl z hz.2 (wf n z hz.1)
      · refine ih L ul (fun _ _ h => sup_le_sup (hf h) le_rfl) ?_ (fun _ => le_sup_right) ?_
        · intro n c z hz
          obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
          rw [mul_add]
          exact AddSubgroup.mem_sup.mpr ⟨_,sf n c x hx,_,L.mul_mem_left _ hy,rfl⟩
        · intro n z hz
          obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
          rw [mul_add]
          exact L.add_mem (ul.le (wf n x hx)) (L.mul_mem_left _ hy)
    · refine ⟨0,fun n _ => le_antisymm (hf (Nat.zero_le _)) ?_⟩
      intro z hz
      apply uf 0
      by_contra nz
      exact ex ⟨z,wf n z hz,nz⟩

end Poly
end RingResearch.Height
