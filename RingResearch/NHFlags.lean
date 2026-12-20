module

public import RingResearch.NHAuto

@[expose] public section


/-!
# Coordinate flags of invariant primes
-/

noncomputable section
namespace RingResearch.Height.Nagata
open MvPolynomial

variable {k : Type} [Field k] (n j : ℕ)

def ev : B k →+* FractionRing (B k) :=
  (algebraMap _ _).comp (drop n j).toRingHom

theorem ev_zero (f : B k) : ev n j f = 0 ↔ drop n j f = 0 := by
  apply map_eq_zero_iff (algebraMap (B k) (FractionRing (B k)))
    (IsFractionRing.injective _ _)

theorem ev_unit (h : j ≤ n) (s : S k) : IsUnit (ev n j s.val) := by
  rw [isUnit_iff_ne_zero,ne_eq,ev_zero]
  intro hz
  apply s.property n
  rw [← absorb n h,hz,map_zero]

def proj (h : j ≤ n) : H k →+* FractionRing (B k) :=
  IsLocalization.lift (ev_unit n j h)

def coord (k : Type) [Field k] (h : j ≤ n) : Ideal (H k) :=
  RingHom.ker (proj n j h)

theorem coord_inc (h : j ≤ n) (f : B k) : inc f ∈ coord n j k h ↔ drop n j f = 0 := by
  change proj n j h (inc f) = 0 ↔ _
  rw [proj,inc,IsLocalization.lift_eq,ev_zero]

theorem coord_frac (h : j ≤ n) {x : H k} {f : B k} {s : H k} (hs : IsUnit s)
    (hx : x * s = inc f) : x ∈ coord n j k h ↔ drop n j f = 0 := by
  rw [← coord_inc n j h f,← hx]
  exact ⟨fun hh => (coord n j k h).mul_mem_right _ hh,fun hh =>
    cancel_unit _ hs ((mul_comm x s).symm ▸ hh)⟩

theorem coord_zero (k : Type) [Field k] : coord n 0 k (Nat.zero_le n) = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨f,s,hs⟩ := denom x
  rw [coord_frac _ _ _ (unit s) hs,drop_zero] at hx
  rw [Ideal.mem_bot]
  rw [hx,map_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_right (unit s).ne_zero

theorem coord_strict (k : Type) [Field k] :
    StrictMono (fun i : Fin (n+1) => coord n i.val k (Nat.le_of_lt_succ i.isLt)) := by
  intro i l hil
  have h : i.val < l.val := hil
  have hl : l.val ≤ n := Nat.le_of_lt_succ l.isLt
  apply lt_of_le_not_ge
  · intro x hx
    obtain ⟨f,s,hs⟩ := denom x
    rw [coord_frac _ _ _ (unit s) hs] at hx ⊢
    rw [← absorb n h.le,hx,map_zero]
  · intro he
    let a : Idx := ⟨n,⟨i.val,lt_of_lt_of_le h hl⟩⟩
    have hh : inc (X a) ∈ coord n l.val k hl := by
      rw [coord_inc,drop_x,ite_eq_left (show a.1 = n ∧ a.2.val < l.val from ⟨rfl,h⟩)]
    have hz := (coord_inc _ _ _ _).mp (he hh)
    rw [drop_x,ite_eq_right (show ¬ (a.1 = n ∧ a.2.val < i.val) from
      fun h => (lt_irrefl i.val) h.2)] at hz
    exact X_ne_zero a hz

variable (u : Idx → k) (hu : ∀ i, u i ≠ 0)

theorem coord_inv (h : j ≤ n) : Invariant (σ u hu) (coord n j k h) := by
  intro x
  obtain ⟨f,s,hs⟩ := denom x
  have he := congrArg (σ u hu) hs
  rw [map_mul,act u hu f] at he
  rw [coord_frac _ _ _ ((unit s).map (σ u hu)) he,
    coord_frac _ _ _ (unit s) hs,drop_aut,map_eq_zero_iff _ (aut u hu).injective]

theorem blocks : Blocks (σ u hu) := by
  intro m
  exact ⟨_,coord_strict m k,coord_zero m k,
    fun i => ⟨RingHom.ker_isPrime _,coord_inv _ _ u hu _⟩⟩

end RingResearch.Height.Nagata
