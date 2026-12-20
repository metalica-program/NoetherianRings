module

public import RingResearch.Crossing
public import RingResearch.Fibers

@[expose] public section


/-!
# The dimension formula under an explicit hypothesis on structure constants
-/

namespace RingResearch

variable {G H A X : Type} [AddCommGroup G] [CommRing H] [Ring A] [PartialOrder X]
  {α : Action G H} {a : Ord}

structure Levels (G : Type) [AddCommGroup G] where
  l : G → ℕ
  onto : Function.Surjective l
  base : l 0 = 0
  finite : ∀ n, {g | l g ≤ n}.Finite
  max_add : ∀ g h, l (g+h) ≤ max (l g) (l h)

namespace Frame

variable (E : Frame α A) (D : Roots α) (L : Levels G) (p : Listing X)

/-- The exponent at position z vanishes exactly when equality holds in
the triangle inequality for z, z+g, z+g+h. -/
def Geodesic : Prop :=
  ∀ z g h, (¬D.c z ∣ E.C g h) ↔
    p.d (L.l z) (L.l (z+g)) + p.d (L.l (z+g)) (L.l (z+g+h)) =
      p.d (L.l z) (L.l (z+g+h))

theorem drop_twice [Binary G] (s g b : G) : s+g+b+s = g+b := by
  rw [add_assoc s g b, add_comm s (g+b), add_assoc, Binary.twice, add_zero]

theorem left_law [Binary G] (h : E.Geodesic D L p) (b : G) :
    E.Law D b L.l (p.LeftEdge (L.l b)) := by
  intro s g
  rw [h, drop_twice, show g+b+g = b by rw [add_comm g b, add_assoc, Binary.twice,add_zero]]
  rfl

theorem right_law [Binary G] (h : E.Geodesic D L p) (b : G) :
    E.opposite.Law D b L.l (p.RightEdge (L.l b)) := by
  intro s g
  rw [E.op_C, ← D.shift, α.dvd_iff, h]
  rw [add_comm b g, add_comm (g+b) s, add_assoc s g b]
  rfl

theorem scalar_cover [Binary G] [Nontrivial H] [IsDomain A]
    (h : ∀ b, Bound a (Above (E.scalar (D.c b)))) (I : Ideal A) (hi : I ≠ ⊥) :
    ∃ x ∈ I, Bound a (Above x) := by
  obtain ⟨x,hx,hm⟩ := E.crossing I hi
  obtain ⟨u,hu,s,hs⟩ := D.factor x hx
  rw [hs,map_mul] at hm
  obtain ⟨v,hv⟩ := (hu.map E.scalar).exists_left_inv
  have hi' := I.mul_mem_left v hm
  rw [← mul_assoc,hv,one_mul] at hi'
  rw [map_list_prod, List.map_map] at hi'
  exact ⟨_,hi',Above.list (p := E.scalar ∘ D.c) h s⟩

theorem from_laws [Binary G] [Nontrivial H] [IsDomain A]
    (r : ℕ → ℕ → ℕ → Prop)
    (h : ∀ b, E.Law D b L.l (r (L.l b)))
    (hr : ∀ n i, r n i i)
    (hbd : ∀ n, Bound a (Closed (r n))) (hex : ExactDev a (Closed (r 0))) :
    IsNoetherianRing A ∧ ExactDev (a+1) (Ideal A) := by
  have hu : ∀ b, Bound a (Above (E.scalar (D.c b))) :=
    fun b => (hbd _).pull (E.recordMap D b (h b) L.onto (hr _))
  have hc : E.scalar (D.c 0) ≠ 0 := fun he =>
    (D.prime _).ne_zero (E.scalar_inj (he.trans (map_zero _).symm))
  have he : ExactDev a (Closed (r (L.l 0))) := by rw [L.base]; exact hex
  exact Above.conclude (E.scalar_cover D hu) hc
    (he.transfer (E.recordMap D 0 (h 0) L.onto (hr _)) (E.realizeMap D 0 (h 0) L.onto))

/-- The right Krull dimension is by definition that of the opposite ring on the left. -/
theorem formula [Binary G] [Nontrivial H] [IsDomain A]
    (h : E.Geodesic D L p) (ha : WellFoundedGT (Ups X)) (hd : ExactDev a (Ups X)) :
    IsNoetherianRing A ∧ IsNoetherianRing Aᵐᵒᵖ ∧
      ExactDev 2 (Ideal A) ∧ ExactDev (a+1) (Ideal Aᵐᵒᵖ) := by
  have hl := E.from_laws D L p.LeftEdge (E.left_law D L p h)
    (fun n i => by rw [Listing.LeftEdge, p.d_self, zero_add]) p.left_bound p.left_exact
  have hr := E.opposite.from_laws D L p.RightEdge (E.right_law D L p h)
    (fun n i => by rw [Listing.RightEdge, p.d_self, add_zero])
    (fun n => p.right_bound n ha hd.1) (p.right_exact hd)
  exact ⟨hl.1,hr.1,by simpa only [one_add_one_eq_two] using hl.2,hr.2⟩

end Frame
end RingResearch
