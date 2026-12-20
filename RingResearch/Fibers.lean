module

public import RingResearch.Frame

@[expose] public section


/-!
# The special principal quotients

The residue calculation is stated in terms of divisibility. This avoids
identifying the different residue fields. No centrality hypothesis is used.
-/

namespace RingResearch

variable {G H A : Type} [AddCommGroup G] [CommRing H] [Ring A]
  {α : Action G H}

theorem prime_no_prod {ι : Type} {p : H} (hp : Prime p) (f : ι → H)
    (s : Finset ι) (h : ∀ i ∈ s, ¬p ∣ f i) : ¬p ∣ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hp.not_dvd_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,hp.dvd_mul]
    exact fun he => he.elim (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

namespace Frame

variable (E : Frame α A) (D : Roots α) (b : G)

theorem term_mem (I : Above (E.scalar (D.c b))) (g : G) (x : H)
    (h : D.c (g+b) ∣ x) : E.term g x ∈ I.val := by
  obtain ⟨z,rfl⟩ := h
  have hm := I.val.mul_mem_left (E.term g z) I.property
  rw [E.term_scalar,D.shift,mul_comm] at hm
  exact hm

theorem recover (I : Above (E.scalar (D.c b))) (g : G) (x : H)
    (hx : E.term g x ∈ I.val) (h : ¬D.c (g+b) ∣ x) : E.term g 1 ∈ I.val := by
  obtain ⟨y,hy⟩ := D.residue _ _ h
  have hm := I.val.mul_mem_left (E.scalar y) hx
  rw [E.scalar_term] at hm
  have hsum := I.val.add_mem (E.term_mem D b I g _ hy) hm
  rw [← E.term_add,sub_add_cancel] at hsum
  exact hsum

theorem isolate (I : Above (E.scalar (D.c b))) {x : A} (hx : x ∈ I.val)
    (g : G) (h : ¬D.c (g+b) ∣ E.coeff g x) : E.term g 1 ∈ I.val := by
  classical
  obtain ⟨s,hs⟩ := E.finite x
  have hg : g ∈ s := by
    by_contra hg
    exact h ((hs g hg).symm ▸ dvd_zero _)
  let F (i : G) := D.c (i+b)
  let q := ∏ i ∈ s.erase g, F i
  have hq : ¬D.c (g+b) ∣ q := by
    apply prime_no_prod (D.prime _)
    intro i hi
    exact D.distinct fun he => (Finset.mem_erase.mp hi).1 (add_right_cancel he.symm)
  have hq' : ¬D.c (g+b) ∣ q * E.coeff g x :=
    fun hd => ((D.prime _).dvd_or_dvd hd).elim hq h
  apply E.recover D b I g _ _ hq'
  have hm := I.val.mul_mem_left (E.scalar q) hx
  rw [← E.expand x s hs,Finset.mul_sum, ← Finset.add_sum_erase _ _ hg, E.scalar_term] at hm
  have hrest : (∑ i ∈ s.erase g, E.scalar q * E.term i (E.coeff i x)) ∈ I.val := by
    apply Submodule.sum_mem
    intro i hi
    rw [E.scalar_term]
    exact E.term_mem D b I i _ (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem F hi) _)
  simpa only [add_sub_cancel_right] using I.val.sub_mem hm hrest

theorem mem_iff (I : Above (E.scalar (D.c b))) (x : A) :
    x ∈ I.val ↔ ∀ g, ¬D.c (g+b) ∣ E.coeff g x → E.term g 1 ∈ I.val := by
  refine ⟨fun hx g hg => E.isolate D b I hx g hg, ?_⟩
  intro h
  obtain ⟨s,hs⟩ := E.finite x
  rw [← E.expand x s hs]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : D.c (i+b) ∣ E.coeff i x
  · exact E.term_mem D b I i _ hi
  have hm := I.val.mul_mem_left (E.scalar (E.coeff i x)) (h i hi)
  rwa [E.scalar_term,mul_one] at hm

/-- This is the exact vanishing criterion needed for the submodule lattice. -/
def Law (l : G → ℕ) (r : ℕ → ℕ → Prop) : Prop :=
  ∀ s g, (¬ D.c (s+g+b) ∣ E.C s g) ↔ r (l (g+b)) (l (s+g+b))

variable {l : G → ℕ} {r : ℕ → ℕ → Prop}

theorem move (hlaw : E.Law D b l r) (I : Above (E.scalar (D.c b)))
    {g g' : G} (hg : E.term g 1 ∈ I.val) (he : r (l (g+b)) (l (g'+b))) :
    E.term g' 1 ∈ I.val := by
  have hm := I.val.mul_mem_left (E.term (g'-g) 1) hg
  rw [E.mul,sub_add_cancel,map_one,one_mul,one_mul] at hm
  have hw := hlaw (g'-g) g
  rw [sub_add_cancel] at hw
  exact E.recover D b I g' _ hm (hw.mpr he)

theorem onto_level (hl : Function.Surjective l) (i : ℕ) : ∃ g, l (g+b) = i := by
  obtain ⟨w,rfl⟩ := hl i
  exact ⟨w-b, by rw [sub_add_cancel]⟩

def record (hlaw : E.Law D b l r) (hl : Function.Surjective l)
    (I : Above (E.scalar (D.c b))) : Closed r :=
  ⟨{i | ∃ g, l (g+b) = i ∧ E.term g 1 ∈ I.val}, by
    rintro _ j ⟨g,rfl,hg⟩ h
    obtain ⟨w,rfl⟩ := onto_level b hl j
    exact ⟨w,rfl,E.move D b hlaw I hg h⟩⟩

def recordMap (hlaw : E.Law D b l r) (hl : Function.Surjective l) (hr : ∀ i, r i i) :
    Above (E.scalar (D.c b)) ↪o Closed r := by
  refine OrderEmbedding.ofMapLEIff (E.record D b hlaw hl) ?_
  intro I J
  constructor
  · intro h x hx
    apply (E.mem_iff D b J x).mpr
    intro g hg
    have hrI : l (g+b) ∈ (E.record D b hlaw hl I).val :=
      ⟨g,rfl,E.isolate D b I hx g hg⟩
    obtain ⟨w,hw,hw'⟩ := h hrI
    exact E.move D b hlaw J hw' (by rw [hw]; exact hr _)
  · rintro h i ⟨g,hg,hg'⟩
    exact ⟨g,hg,h hg'⟩

def allowed (S : Closed r) (l : G → ℕ) (x : A) : Prop :=
  ∀ g, ¬ D.c (g+b) ∣ E.coeff g x → l (g+b) ∈ S.val

theorem allowed_zero (S : Closed r) : E.allowed D b S l 0 :=
  fun g h => (h (by rw [map_zero]; exact dvd_zero _)).elim

theorem allowed_add (S : Closed r) {x y : A}
    (hx : E.allowed D b S l x) (hy : E.allowed D b S l y) : E.allowed D b S l (x+y) := by
  intro g h
  rw [map_add] at h
  by_cases he : D.c (g+b) ∣ E.coeff g x
  · exact hy g (fun h' => h (dvd_add he h'))
  · exact hx g he

theorem allowed_mul (hlaw : E.Law D b l r) (S : Closed r) (u : A) {x : A}
    (hx : E.allowed D b S l x) : E.allowed D b S l (u*x) := by
  induction u using E.induction with
  | hzero => rw [zero_mul]; exact E.allowed_zero D b S
  | hadd u v hu hv => rw [add_mul]; exact E.allowed_add D b S hu hv
  | hsingle s t =>
    intro i hi
    obtain ⟨g,rfl⟩ : ∃ g, s+g = i := ⟨i-s, by rw [add_comm, sub_add_cancel]⟩
    rw [E.coeff_mul_term] at hi
    apply S.property (l (g+b)) _ _ ((hlaw s g).mp (fun h => hi (dvd_mul_of_dvd_right h _)))
    apply hx g
    intro hd
    have hd' := (α.dvd_iff s _ _).mpr hd
    rw [D.shift,← add_assoc] at hd'
    exact hi (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' _) _)

def ofClosed (hlaw : E.Law D b l r) (S : Closed r) : Above (E.scalar (D.c b)) := by
  let I : Ideal A :=
    { carrier := {x | E.allowed D b S l x}
      zero_mem' := E.allowed_zero D b S
      add_mem' := E.allowed_add D b S
      smul_mem' := fun u _ h => E.allowed_mul D b hlaw S u h }
  refine ⟨I,?_⟩
  change E.allowed D b S l (E.term 0 (D.c b))
  intro g h
  by_cases hg : g = 0
  · subst g; rw [E.same,zero_add] at h; exact (h dvd_rfl).elim
  · rw [E.other hg] at h; exact (h (dvd_zero _)).elim

theorem unit_of_level (hlaw : E.Law D b l r) (S : Closed r) (g : G) :
    E.term g 1 ∈ (E.ofClosed D b hlaw S).val ↔ l (g+b) ∈ S.val := by
  change E.allowed D b S l (E.term g 1) ↔ _
  constructor
  · intro h
    exact h g (by rw [E.same]; exact (D.prime _).not_dvd_one)
  · intro h w hw
    by_cases he : w = g
    · subst w; exact h
    rw [E.other he] at hw
    exact (hw (dvd_zero _)).elim

def realizeMap (hlaw : E.Law D b l r) (hl : Function.Surjective l) :
    Closed r ↪o Above (E.scalar (D.c b)) := by
  refine OrderEmbedding.ofMapLEIff (E.ofClosed D b hlaw) ?_
  intro S T
  constructor
  · intro h i hi
    obtain ⟨g,rfl⟩ := onto_level b hl i
    exact (E.unit_of_level D b hlaw T g).mp (h ((E.unit_of_level D b hlaw S g).mpr hi))
  · intro h x hx g hg
    exact h (hx g hg)

end Frame
end RingResearch
