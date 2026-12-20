module

public import RingResearch.ACCuts

@[expose] public section


/-!
# An infinite descending sequence of completely prime ideals
-/

noncomputable section
namespace RingResearch.Infinite.Tower

variable {A : Type} [Ring A] (r : Tower A)

theorem rep (i) (x : r.S 0) :
    ∃ a ∈ r.D i, ∃ t ∈ r.S (i+1), a + r.X i * t = x.val :=
  r.dec i (r.nested (Nat.zero_le _) x.property)

def atStage (i) (x : r.S 0) := (r.rep i x).choose

theorem at_in (i) (x : r.S 0) : r.atStage i x ∈ r.D i :=
  (r.rep i x).choose_spec.1

theorem at_rep (i) (x : r.S 0) :
    ∃ t ∈ r.S (i+1), r.atStage i x + r.X i * t = x.val :=
  (r.rep i x).choose_spec.2

theorem at_eq (i) {x : r.S 0} {a t} (ha : a ∈ r.D i) (ht : t ∈ r.S (i+1))
    (he : a + r.X i * t = x.val) : r.atStage i x = a := by
  obtain ⟨u,hu,h⟩ := r.at_rep i x
  exact r.unique (r.at_in i x) ha hu ht (h.trans he.symm)

def projection (i : ℕ) : r.S 0 →+* A where
  toFun := r.atStage i
  map_one' := r.at_eq i (r.D i).one_mem (r.S _).zero_mem (by simp)
  map_zero' := r.at_eq i (r.D i).zero_mem (r.S _).zero_mem (by simp)
  map_add' := by
    intro x y
    obtain ⟨u,hu,hx⟩ := r.at_rep i x
    obtain ⟨v,hv,hy⟩ := r.at_rep i y
    apply r.at_eq _ ((r.D i).add_mem (r.at_in _ _) (r.at_in _ _)) ((r.S _).add_mem hu hv)
    rw [mul_add,add_add_add_comm,hx,hy]
    rfl
  map_mul' := by
    intro x y
    obtain ⟨u,hu,hx⟩ := r.at_rep i x
    obtain ⟨v,hv,hy⟩ := r.at_rep i y
    obtain ⟨e,he,heq⟩ := r.normal _ _ (r.at_in i x)
    have yy : y.val ∈ r.S (i+1) := r.nested (Nat.zero_le _) y.property
    apply r.at_eq _ ((r.D i).mul_mem (r.at_in _ _) (r.at_in _ _))
      ((r.S _).add_mem ((r.S _).mul_mem (r.ds _ he) hv) ((r.S _).mul_mem hu yy))
    rw [mul_add,← mul_assoc,← heq,mul_assoc,← add_assoc,← mul_add,hy,← mul_assoc,
      ← add_mul,hx]
    rfl

def prime (i : ℕ) := RingHom.ker (r.projection i)

instance two (i) : (r.prime i).IsTwoSided :=
  inferInstanceAs (RingHom.ker (r.projection i)).IsTwoSided

theorem mem_prime (i) (z : r.S 0) : z ∈ r.prime i ↔ r.atStage i z = 0 := Iff.rfl

include r in
theorem unital : (1 : A) ≠ 0 := by
  intro h
  exact r.xne 0 (by rw [← one_mul (r.X 0),h,zero_mul])

theorem completely_prime (i) : (r.prime i).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    change r.projection i 1 ≠ 0
    rw [map_one]
    exact r.unital
  · intro x y h
    change r.projection i (x*y) = 0 at h
    rw [map_mul] at h
    exact r.clean _ (r.at_in _ _) (r.at_in _ _) h

theorem factor_prime (i) (z : r.S 0) :
    z ∈ r.prime i ↔ ∃ y ∈ r.S (i+1), r.pref (i+1) * y = z.val := by
  rw [r.mem_prime]
  constructor
  · intro h
    obtain ⟨d,hd,t,ht,he⟩ := r.decomposition i z.property
    obtain ⟨u,hu,hu'⟩ := r.last ht
    rw [hu'] at he
    have e := (r.at_eq i (x := z) hd hu he).symm.trans h
    exact ⟨t,ht,by rw [e,zero_add] at he; exact hu'.trans he⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨u,hu,hu'⟩ := r.last hy
    exact r.at_eq i (r.D _).zero_mem hu (by rw [zero_add,← hu',h])

theorem at_fixed (i) {z : r.S 0} (h : z.val ∈ r.D i) : r.atStage i z = z.val :=
  r.at_eq i h (r.S _).zero_mem (by simp)

theorem descending (i) : r.prime (i+1) < r.prime i := by
  apply lt_of_le_not_ge
  · intro z hz
    obtain ⟨y,hy,he⟩ := (r.factor_prime (i+1) z).mp hz
    exact (r.factor_prime i z).mpr ⟨_,r.tail (i+1) hy,(mul_assoc _ _ _).symm.trans he⟩
  · intro he
    let z : r.S 0 := ⟨_,r.pref_mem (i+1)⟩
    have hz : z ∈ r.prime i := (r.factor_prime i z).mpr ⟨1,(r.S _).one_mem,mul_one _⟩
    have hh := (r.mem_prime (i+1) z).mp (he hz)
    rw [r.at_fixed _ (r.pref_in _)] at hh
    exact r.pref_ne _ hh

theorem nonzero (i) : r.prime i ≠ ⊥ := ne_bot_of_gt (r.descending i)

theorem vanishes (x : r.S 0) (hx : ∀ i, x ∈ r.prime i) : x = 0 := by
  obtain ⟨n,hn⟩ := x.property
  have h := (r.mem_prime _ x).mp (hx (0+n))
  rw [r.at_fixed _ (r.bounded hn)] at h
  exact Subtype.ext h

end RingResearch.Infinite.Tower
