module

public import RingResearch.ACGuard

@[expose] public section


/-!
# Generators for the centralizer of the chosen direction

A tangent operator kills the new variables and the old coordinate h.
The Jacobi identity shows that taking the commutator with C preserves
these properties. This avoids any assumption that K is central in B.
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K L W : Subfield F}
  {B E : Subring A} {T C z : A} {h : F} {r : Chart u K L T B E} {j : Jets K L}

structure Tangent (r : Chart u K L T B E) (W : Subfield F) (h : F) (z : A) : Prop where
  old : z ∈ B
  null : br (u h) z = 0
  vert : br z T = 0
  guard : Guards (scalar u K) z
  pure : ∀ y ∈ scalar u W, br z y = 0

structure Axis (r : Chart u K L T B E) (j : Jets K L) (W : Subfield F) (h : F) (C : A) :
    Prop where
  hk : h ∈ K
  gw : j.g 0 ∈ W
  old : C ∈ B
  slice : Slice E (u h) C
  vert : br C T = u (j.g 0)*T
  base : Guards (scalar u K) C
  guard : Guards (scalar u L) C
  fresh : Guards (scalar u W) C
  level : ∀ n, Mixed K W (j.S n)
  total : Mixed K W L

theorem Axis.tangent (a : Axis r j W h C) (hz : Tangent r W h z) :
    Tangent r W h (br C z) where
  old := br_mem a.old hz.old
  null := by
    rw [br_flip,jacobi,br_flip z (u h),hz.null,neg_zero,map_zero,
      br_flip C (u h),a.slice.one,map_neg,br_eq,one_mul,mul_one]
    simp
  vert := by
    rw [jacobi,hz.vert,map_zero,a.vert,br_prod,hz.pure _ (scalar.mk a.gw),hz.vert]
    simp
  guard := a.base.commutator hz.guard
  pure y hy := by rw [jacobi,hz.pure _ hy,hz.pure _ (a.fresh _ hy),map_zero,sub_zero]

def side (r : Chart u K L T B E) (W : Subfield F) (h : F) : Subring A :=
  Subring.closure {x | x ∈ scalar u L ∨ x = T ∨ Tangent r W h x}

theorem side.le {R : Subring A} (l : scalar u L ≤ R) (t : T ∈ R)
    (d : ∀ x, Tangent r W h x → x ∈ R) : side r W h ≤ R := by
  apply Subring.closure_le.mpr
  rintro z (hz|rfl|hz)
  · exact l hz
  · exact t
  · exact d z hz

theorem side.field (r : Chart u K L T B E) (W h) : scalar u L ≤ side r W h :=
  fun _ hx => Subring.subset_closure (Or.inl hx)

theorem side.vert (r : Chart u K L T B E) (W h) : T ∈ side r W h :=
  Subring.subset_closure (Or.inr (Or.inl rfl))

theorem side.old (hz : Tangent r W h z) : z ∈ side r W h :=
  Subring.subset_closure (Or.inr (Or.inr hz))

namespace Axis
variable (a : Axis r j W h C)
include a

theorem sub : side r W h ≤ central E (u h) := by
  apply side.le
  · exact fun _ hz => ⟨r.field hz,scalar.com (scalar.mk a.hk) hz⟩
  · exact ⟨r.vert,br_zero.mpr (r.kt _ a.hk).symm⟩
  · exact fun _ hz => ⟨r.sub hz.old,hz.null⟩

theorem invariant : side r W h ≤ stable (side r W h) C := by
  apply side.le
  · exact fun _ hx => ⟨side.field _ _ _ hx,side.field _ _ _ (a.guard _ hx)⟩
  · exact ⟨side.vert _ _ _,by
      rw [a.vert]
      exact (side r W h).mul_mem (side.field _ _ _ (scalar.mk (j.gl 0))) (side.vert _ _ _)⟩
  · exact fun _ hz => ⟨side.old hz,side.old (a.tangent hz)⟩

theorem action_side (t : Track r j) {V : AddSubgroup A} (cv : ClosedR E V) (n) :
    side r W h ≤ action (lowSpan u L (j.S n) T B V) :=
  side.le (action_le.mpr lowSpan.closed) (t.acts cv n) (fun _ hz =>
    t.tangent cv n hz.old hz.vert (a.total.guard hz.guard hz.pure)
      ((a.level n).guard hz.guard hz.pure))

end Axis
end RingResearch.Infinite
