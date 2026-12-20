module

public import RingResearch.NHAcc

@[expose] public section


/-!
# Transfer from T to k+(X-1)T on each side
-/

namespace RingResearch.Height

variable {H T R k : Type} [CommRing H] [Ring T] [Ring R] [Field k] [Algebra k H]
  {σ : RingAut H}

theorem noeth_inside (e : R →+* T) (einj : Function.Injective e)
    (h : ∀ f : ℕ → AddSubgroup T, Monotone f →
      (∀ n, ∀ r : R, ∀ x ∈ f n, e r * x ∈ f n) →
      (∀ n, ∀ x ∈ f n, ∃ r, e r = x) → Stops f) : IsNoetherianRing R := by
  rw [isNoetherianRing_iff,isNoetherian_iff,wellFoundedGT_iff_monotone_chain_condition]
  intro I
  let f (n : ℕ) := (I n).toAddSubgroup.map e.toAddMonoidHom
  have mf : Monotone f := fun _ _ h =>
    AddSubgroup.map_mono (Submodule.toAddSubgroup_mono (I.monotone h))
  have cf (n) (r : R) (x) (hx : x ∈ f n) : e r * x ∈ f n := by
    obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact AddSubgroup.mem_map.mpr ⟨r*y,(I n).smul_mem r hy,map_mul e r y⟩
  have ef (n) (x) (hx : x ∈ f n) : ∃ r, e r = x := by
    obtain ⟨y,_,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact ⟨y,rfl⟩
  obtain ⟨d,hd⟩ := h f mf cf ef
  exact ⟨d,fun n hn => Submodule.toAddSubgroup_injective
    (AddSubgroup.map_injective (f := e.toAddMonoidHom) einj (hd n hn))⟩

namespace Poly
variable (E : Poly σ T) [IsNoetherianRing H]

theorem stop_over (S : Separates k σ) {f : ℕ → AddSubgroup T} (hf : Monotone f)
    (sf : ∀ n, E.Stable k (f n)) (U : ℕ → Ideal T) (um : Monotone U)
    (uf : ∀ n, (U n).toAddSubgroup ≤ f n) (wf : ∀ n, ∀ z ∈ f n, E.w * z ∈ U n) :
    Stops f := by
  have := E.noeth
  obtain ⟨d,hd⟩ := stop_of_acc um
  apply stop_tail (d := d)
  apply E.stop_kernel S (U d) (fun _ _ h => hf (Nat.add_le_add_left h d)) (fun n => sf _)
  · exact fun n => (uf d).trans (hf (Nat.le_add_right _ n))
  · intro n z hz
    rw [hd (d+n) (Nat.le_add_right _ _)]
    exact wf _ z hz

theorem stop_right_form (S : Separates k σ) {f : ℕ → AddSubgroup T}
    (hf : Monotone f) (sf : ∀ n, E.Stable k (f n))
    (cf : ∀ n t, ∀ x ∈ f n, t * E.w * x ∈ f n) : Stops f := by
  let U (n : ℕ) : Ideal T := Ideal.span ((f n).map (AddMonoidHom.mulLeft E.w) : Set T)
  have um : Monotone U := fun _ _ h => Ideal.span_mono (AddSubgroup.map_mono (hf h))
  refine E.stop_over S hf sf U um ?_ ?_
  · intro n z hz
    have aux : ∀ t : T, t * z ∈ f n := by
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
        intro t
        exact mul_assoc t E.w y ▸ cf n t y hy
      | zero => intro t; simp
      | add x y _ _ hx hy =>
        intro t
        rw [mul_add]
        exact (f n).add_mem (hx t) (hy t)
      | smul a x _ ih =>
        intro t
        exact mul_assoc t a x ▸ ih (t*a)
    simpa using aux 1
  · exact fun n z hz => Ideal.subset_span (AddSubgroup.mem_map.mpr ⟨z,hz,rfl⟩)

theorem stop_left_form (S : Separates k σ) {f : ℕ → AddSubgroup T}
    (hf : Monotone f) (sf : ∀ n, E.Stable k (f n))
    (cf : ∀ n t, ∀ x ∈ f n, E.w * t * x ∈ f n)
    (ef : ∀ n, ∀ x ∈ f n, ∃ (c : k) (t : T), E.scalar k c + E.w * t = x) :
    Stops f := by
  let U (n : ℕ) : Ideal T := Ideal.span (f n : Set T)
  have um : Monotone U := fun _ _ h => Ideal.span_mono (hf h)
  let W := AddMonoidHom.mulLeft E.w
  let g (n : ℕ) := (f n).comap W
  have gm : Monotone g := fun _ _ h => AddSubgroup.comap_mono (hf h)
  have gs (n) : E.Stable k (g n) := by
    intro c z hz
    change E.w * (E.scalar k c * z) ∈ f n
    rw [← mul_assoc,E.w_comm S,mul_assoc]
    exact sf n c _ hz
  have gu (n) : (U n).toAddSubgroup ≤ g n := by
    intro z hz
    have aux : ∀ t : T, E.w * t * z ∈ f n := by
      induction hz using Submodule.span_induction with
      | mem x hx => exact fun t => cf n t x hx
      | zero => intro t; simp
      | add x y _ _ hx hy =>
        intro t
        rw [mul_add]
        exact (f n).add_mem (hx t) (hy t)
      | smul a x _ ih =>
        intro t
        change E.w * t * (a * x) ∈ f n
        rw [← mul_assoc,mul_assoc E.w]
        exact ih (t*a)
    change E.w * z ∈ f n
    simpa using aux 1
  obtain ⟨d,hd⟩ := E.stop_over S gm gs U um gu (fun _ _ h => Ideal.subset_span h)
  apply stop_sum hf W.range
  · refine ⟨d,fun n hn => le_antisymm (inf_le_inf (hf hn) le_rfl) ?_⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨t,rfl⟩ := AddMonoidHom.mem_range.mp hz'
    have ht : t ∈ g n := hz
    rw [← hd n hn] at ht
    exact ⟨ht,AddMonoidHom.mem_range.mpr ⟨t,rfl⟩⟩
  · refine E.stop_line (k := k) (v := 1) (U := W.range)
      (fun _ _ h => sup_le_sup (hf h) le_rfl) ?_ (fun _ => le_sup_right) ?_
    · intro n c z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
      obtain ⟨t,rfl⟩ := AddMonoidHom.mem_range.mp hy
      rw [mul_add]
      apply AddSubgroup.mem_sup.mpr
      refine ⟨_,sf n c _ hx,_,AddMonoidHom.mem_range.mpr ⟨E.scalar k c * t,rfl⟩,?_⟩
      change _ + E.w * (E.scalar k c * t) = _ + E.scalar k c * (E.w * t)
      rw [← mul_assoc,E.w_comm S,mul_assoc]
    · intro n z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
      obtain ⟨c,t,rfl⟩ := ef n x hx
      refine ⟨c,?_⟩
      rw [mul_one,add_assoc,add_sub_cancel_left]
      exact W.range.add_mem (AddMonoidHom.mem_range.mpr ⟨t,rfl⟩) hy

end Poly
end RingResearch.Height
