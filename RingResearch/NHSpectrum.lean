module

public import RingResearch.NHBridge
public import RingResearch.NHDegree
public import RingResearch.NHContract
public import RingResearch.NHVariable

@[expose] public section


/-!
# Ordinary prime ideals of the skew ring in the height example

An ordinary prime is determined by its contraction and the single bit X ∈ J.
Both cases give prime contractions, and all ordinary primes are completely prime.
-/

namespace RingResearch.Height.Nagata

local notation "τ" => σ u u_ne
variable {T : Type} [Ring T] (E : Poly τ T)

theorem ext_description (J : Ideal T) (hp : Ordinary J) (hx : E.X ∉ J) :
    ∃ h : Invariant τ (J.comap E.C), J = E.extIdeal (J.comap E.C) h := by
  have := hp.1
  obtain ⟨y,v,hy,hv,hv',he⟩ := variable_exists E J hp.2.1
  refine ⟨E.invariant_comap_of_prime J hp.2.2 hx, le_antisymm ?_ ?_⟩
  · intro f h i
    exact E.degree_separation J hp.2.2 hx y hy v hv hv' (fixed u u_ne) he h i
  · intro f h
    obtain ⟨n,hn⟩ := E.finite f
    rw [← E.expand (n := n) hn]
    apply J.sum_mem
    intro i _
    rw [E.term_eq]
    exact J.mul_mem_right _ (show E.C (E.coeff i f) ∈ J from h i)

theorem ordinary_comap (J : Ideal T) (hp : Ordinary J) : (J.comap E.C).IsPrime := by
  have := hp.1
  by_cases hx : E.X ∈ J
  · exact E.prime_comap_of_X J hp.2.2 hx hp.2.1
  · exact prime_contract E J hp.2.1 hp.2.2 (E.invariant_comap_of_prime J hp.2.2 hx)

include E in
theorem ordinary_complete (J : Ideal T) (hp : Ordinary J) : J.IsPrime := by
  have := hp.1
  by_cases hx : E.X ∈ J
  · exact E.prime_of_X J hp.2.2 hx hp.2.1
  · obtain ⟨hi,he⟩ := ext_description E J hp hx
    exact he.symm ▸ E.ext_prime hi (ordinary_comap E J hp)

theorem contraction_strict (U V : Ideal T) (hu : Ordinary U) (hv : Ordinary V)
    (lt : U < V) (same : E.X ∈ U ↔ E.X ∈ V) : U.comap E.C < V.comap E.C := by
  refine lt_of_le_not_ge (fun _ ha => lt.le ha) ?_
  intro h
  apply lt.not_ge
  intro f hf
  have := hu.1
  have := hv.1
  by_cases hx : E.X ∈ U
  · exact (E.mem_iff_of_X U hx f).mpr (h ((E.mem_iff_of_X V (same.mp hx) f).mp hf))
  · obtain ⟨hi,he⟩ := ext_description E U hu hx
    obtain ⟨hj,hf'⟩ := ext_description E V hv (mt same.mpr hx)
    have hh : f ∈ E.extIdeal (V.comap E.C) hj := hf' ▸ hf
    have hg : f ∈ E.extIdeal (U.comap E.C) hi := fun i => h (hh i)
    exact he.symm ▸ hg

end RingResearch.Height.Nagata
