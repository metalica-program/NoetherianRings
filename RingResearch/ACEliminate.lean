module

public import RingResearch.ACVector

@[expose] public section


/-!
# Descent of coefficients by elimination

A finite relation can be differentiated in the coefficient slot. Normalizing
one term first ensures the derived relation has fewer terms. This argument
also treats solutions of a homogeneous equation modulo a right ideal.
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L : Subfield F}
  {P : Set A} {V W : AddSubgroup A}

structure Constants (K L : Subfield F) (D : ℕ → F → F) : Prop where
  stay : ∀ n, ∀ f ∈ L, D n f ∈ L
  one : ∀ n, D n 1 = 0
  only : ∀ f ∈ L, (∀ n, D n f = 0) → f ∈ K

def Derived (u : F →+* A) (L : Subfield F) (P : Set A) (D : ℕ → F → F)
    (Q : A → Prop) (V : AddSubgroup A) :=
  ∀ (s : Finset ℕ) (p : ℕ → A) (f : ℕ → F),
    (∀ i ∈ s, p i ∈ P) → (∀ i ∈ s, f i ∈ L) → Q (vec u s p f) →
    ∀ n, vec u s p (fun i => D n (f i)) ∈ V

namespace Constants
variable {D : ℕ → F → F} (h : Constants K L D)
include h

theorem descend (cv : ClosedR (scalar u L) V) (cw : ClosedR (scalar u L) W)
    (low : ∀ z ∈ V, z ∈ spanR (scalar u K) P → z ∈ W)
    (diff : Derived u L P D (· ∈ V) V)
    {z} (hz : z ∈ spanR (scalar u L) P) (hv : z ∈ V) : z ∈ W := by
  obtain ⟨s,p,f,hp,hf,rfl⟩ := vec.present hz
  clear hz
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases ex : ∃ i ∈ s, f i ≠ 0
    · obtain ⟨j,hj,nj⟩ := ex
      let g (i) := f i * (f j)⁻¹
      have lg (i) (hi : i ∈ s) : g i ∈ L := L.mul_mem (hf _ hi) (L.inv_mem (hf _ hj))
      have vg : vec u s p g ∈ V := by
        unfold g
        rw [vec.scale]
        exact cv hv (scalar.mk (L.inv_mem (hf _ hj)))
      suffices hw : vec u s p g ∈ W by
        have hh := cw hw (scalar.mk (hf _ hj))
        unfold g at hh
        rwa [vec.scale,mul_assoc,← map_mul,inv_mul_cancel₀ nj,map_one,mul_one] at hh
      by_cases ex' : ∃ i ∈ s, ∃ n, D n (g i) ≠ 0
      · obtain ⟨i,hi,n,ne⟩ := ex'
        let d (k) := D n (g k)
        have ld (k) (hk : k ∈ s) := h.stay n _ (lg k hk)
        have dj : d j = 0 := by unfold d g; rw [mul_inv_cancel₀ nj,h.one]
        have vd : vec u s p d ∈ V := diff s p g hp lg vg n
        have wd : vec u s p d ∈ W := by
          rw [vec.remove u p hj dj] at vd ⊢
          exact ih _ (Finset.erase_ssubset hj) d
            (fun k hk => hp k (Finset.mem_of_mem_erase hk))
            (fun k hk => ld k (Finset.mem_of_mem_erase hk)) vd
        let a := g i / d i
        have la : a ∈ L := L.div_mem (lg i hi) (ld i hi)
        have hd : vec u s p g - vec u s p d * u a ∈ W := by
          rw [← vec.clear u p g (g := d) hi ne]
          apply ih _ (Finset.erase_ssubset hi) _ (fun k hk => hp k (Finset.mem_of_mem_erase hk))
          · intro k hk
            have e := Finset.mem_of_mem_erase hk
            exact L.sub_mem (lg _ e) (L.mul_mem (ld _ e) la)
          · rw [vec.clear u p g (g := d) hi ne]
            exact V.sub_mem vg (cv vd (scalar.mk la))
        exact (sub_add_cancel (vec u s p g) (vec u s p d * u a)) ▸ W.add_mem hd (cw wd (scalar.mk la))
      · exact low _ vg (vec.mem hp (fun i hi =>
          h.only _ (lg i hi) (fun n => Classical.byContradiction fun ne => ex' ⟨i,hi,n,ne⟩)))
    · have e : vec u s p f = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [show f i = 0 from Classical.byContradiction fun ne => ex ⟨i,hi,ne⟩,map_zero,mul_zero]
      rw [e]; exact W.zero_mem

theorem reduce (cv : ClosedR (scalar u L) V) (Y : A)
    (cy : ∀ a ∈ V, a*Y ∈ V) (diff : Derived u L P D (fun a => a*Y ∈ V) V)
    {z} (hz : z ∈ spanR (scalar u L) P) (hv : z*Y ∈ V) :
    ∃ w ∈ spanR (scalar u K) P, z-w ∈ V := by
  obtain ⟨s,p,f,hp,hf,rfl⟩ := vec.present hz
  clear hz
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases ex : ∃ i ∈ s, ∃ n, D n (f i) ≠ 0
    · obtain ⟨i,hi,n,ne⟩ := ex
      let d (k) := D n (f k)
      have ld (k) (hk : k ∈ s) : d k ∈ L := h.stay n _ (hf k hk)
      have vd : vec u s p d ∈ V := diff s p f hp hf hv n
      let a := f i / d i
      have la : a ∈ L := L.div_mem (hf i hi) (ld i hi)
      have vc := cv vd (scalar.mk la)
      have vl : (vec u s p f - vec u s p d * u a)*Y ∈ V := by
        rw [sub_mul]; exact V.sub_mem hv (cy _ vc)
      rw [← vec.clear u p f (g := d) hi ne] at vl
      obtain ⟨w,hw,hh⟩ := ih _ (Finset.erase_ssubset hi) (fun k => f k - d k * a)
        (fun k hk => hp k (Finset.mem_of_mem_erase hk))
        (fun k hk => L.sub_mem (hf k (Finset.mem_of_mem_erase hk))
          (L.mul_mem (ld k (Finset.mem_of_mem_erase hk)) la)) vl
      rw [vec.clear u p f (g := d) hi ne,sub_right_comm] at hh
      exact ⟨w,hw,(sub_add_cancel (vec u s p f - w) (vec u s p d * u a)) ▸ V.add_mem hh vc⟩
    · exact ⟨_,vec.mem hp (fun i hi =>
        h.only _ (hf i hi) (fun n => Classical.byContradiction fun ne => ex ⟨i,hi,n,ne⟩)),by
        rw [sub_self]; exact V.zero_mem⟩

end Constants
end RingResearch.Infinite
