module

public import RingResearch.ACSlice

@[expose] public section


/-!
# Right spans, and Noetherian descent to the kernel of a derivation
-/

namespace RingResearch.Infinite

variable {A : Type} [Ring A]

def spanR (T : Subring A) (U : Set A) : AddSubgroup A :=
  AddSubgroup.closure {z | ∃ u ∈ U, ∃ t ∈ T, u*t = z}

theorem spanR.mul {T : Subring A} {U : Set A} {u t : A} (hu : u ∈ U) (ht : t ∈ T) :
    u*t ∈ spanR T U := AddSubgroup.subset_closure ⟨u,hu,t,ht,rfl⟩

theorem spanR.base {T : Subring A} {U : Set A} {u} (hu : u ∈ U) : u ∈ spanR T U := by
  simpa using spanR.mul hu T.one_mem

theorem spanR.le {T : Subring A} {U : Set A} {V : AddSubgroup A}
    (h : ∀ u ∈ U, ∀ t ∈ T, u*t ∈ V) : spanR T U ≤ V := by
  apply (AddSubgroup.closure_le V).mpr
  rintro _ ⟨u,hu,t,ht,rfl⟩
  exact h _ hu _ ht

theorem spanR.le' {T : Subring A} {U : Set A} {V : AddSubgroup A}
    (cv : ClosedR T V) (le : ∀ u ∈ U, u ∈ V) : spanR T U ≤ V :=
  spanR.le (fun _ hu _ ht => cv (le _ hu) ht)

theorem spanR.closed (T : Subring A) (U : Set A) : ClosedR T (spanR T U) := by
  intro z hz y hy
  suffices hh : spanR T U ≤ (spanR T U).comap (AddMonoidHom.mulRight y) from hh hz
  apply spanR.le
  intro u hu t ht
  change u*t*y ∈ spanR T U
  rw [mul_assoc]; exact spanR.mul hu (T.mul_mem ht hy)

theorem spanR.mono {T : Subring A} {U V : Set A} (le : U ⊆ V) :
    spanR T U ≤ spanR T V := spanR.le' (spanR.closed T _) (fun _ hu => spanR.base (le hu))

namespace Slice

variable {T : Subring A} {t x : A} (s : Slice T t x)
include s

theorem contract {U : AddSubgroup A} (cu : ClosedR (central T t) U)
    (ut : U ≤ (central T t).toAddSubgroup) {z} (hz : z ∈ spanR T U)
    (zc : z ∈ central T t) : z ∈ U := by
  have h : spanR T U ≤ U ⊔ T.toAddSubgroup.map (AddMonoidHom.mulRight x) := by
    apply spanR.le
    intro u hu y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := s.divide hy
    exact AddSubgroup.mem_sup.mpr ⟨_,cu hu ha,u*b*x,
      AddSubgroup.mem_map.mpr ⟨u*b,T.mul_mem (ut hu).1 hb,rfl⟩,by rw [mul_assoc,mul_add]⟩
  obtain ⟨u,hu,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp (h hz)
  obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hw
  change u+y*x ∈ U
  have he : br t (u+y*x) = 0 := zc.2
  rw [map_add,(ut hu).2,zero_add] at he
  rw [s.disjoint hy he,zero_mul,add_zero]
  exact hu

theorem regular (reg : Regular T) : Regular (central T t) := by
  intro f mf w
  let g (n : ℕ) := spanR T (f n)
  have mg : Monotone g := fun _ _ h => spanR.mono (mf h)
  have wg (n) : InWindow T ⊥ T.toAddSubgroup (g n) :=
    ⟨bot_le,spanR.le' (closed_self T) (fun _ hu => ((w n).2.1 hu).1),spanR.closed _ _⟩
  obtain ⟨n,hn⟩ := reg _ mg wg
  refine ⟨n,fun m hm => le_antisymm (mf hm) ?_⟩
  intro z hz
  apply s.contract (w n).2.2 (w n).2.1 _ ((w m).2.1 hz)
  change z ∈ g n
  rw [hn m hm]
  exact spanR.base hz

end Slice
end RingResearch.Infinite
