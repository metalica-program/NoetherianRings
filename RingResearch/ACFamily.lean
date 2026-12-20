module

public import RingResearch.ACRail

@[expose] public section


/-!
# The scalar tower and its operator realization

All scalar fields are subfields of the same F. The indices of the
coordinate jets refer to the block just being adjoined.
-/

namespace RingResearch.Infinite
open MulOpposite

structure Fields (F : Type) [Field F] where
  K : ℕ → Subfield F
  W : ℕ → Subfield F
  Xd : ℕ → F →+ F
  t : ℕ → F
  h : ℕ → F
  delta : ℕ → F → F
  jet : ∀ i, Jets (K i) (K (i+1))
  leib : ∀ i, Leib (Xd i)
  tm : ∀ i, t i ∈ K (i+1)
  hm : ∀ i, h i ∈ K i
  kill : ∀ i, ∀ f ∈ K i, Xd i f = 0
  coord : ∀ i, Xd i (t i) = 1
  deriv : ∀ i n, ∀ f ∈ K n, Xd i f ∈ K n
  law : ∀ i n, i < n → ∀ f, Xd i (Xd n f) - Xd n (Xd i f) =
    -(Xd i (h n) * (jet n).g 0) * Xd n f
  nz : ∀ i n, i < n → Xd i (h n) ≠ 0
  test : ∀ m n, m < n → ∃ a : Test (K m) (K n) m, ∀ i < m, a.v i = Xd i (h n)
  jet_vert : ∀ n i, Xd n ((jet n).g i) = (jet n).g (i+1)
  jet_low : ∀ n k, ∀ f ∈ (jet n).S k, Xd n f ∈ (jet n).S k
  extra : ∀ i n, i < n → ∀ f ∈ W n, Xd i f = Xd i (h n) * delta n f
  detect : ∀ i n, i < n → ∀ k, ∀ f ∈ (jet n).S (k+1), ∀ l,
    (jet n).Q k l (Xd i f) = Xd i (h n) * (jet n).P k l f
  origin : ∀ n, (jet n).g 0 ∈ W n
  stable : ∀ n, ∀ f ∈ W n, delta n f ∈ W n
  pure_level : ∀ n k, Mixed (K n) (W n) ((jet n).S k)
  pure_total : ∀ n, Mixed (K n) (W n) (K (n+1))
  constants : ∀ n, Constants (K n) (K (n+1)) (fun _ => Xd n)

structure Family (A F : Type) [Ring A] [Field F] extends Fields F where
  u : F →+* A
  X : ℕ → A
  on_field : ∀ i f, br (u f) (X i) = u (Xd i f)
  on_ops : ∀ i n, i < n → br (X n) (X i) = -(X n * (u (Xd i (h n)) * u ((jet n).g 0)))

namespace Family

variable {A F : Type} [Ring A] [Field F] (p : Family A F)

def k (n) := scalar p.u (p.K n)

def seg (n l : ℕ) : Subring A :=
  Subring.closure {z | z ∈ p.k n ∨ ∃ i, l ≤ i ∧ i < n ∧ p.X i = z}

def D (n) := p.seg n 0

theorem inc : Monotone p.K := monotone_nat_of_le_succ fun i => (p.jet i).kl

theorem ki {i n} (e : i ≤ n) : p.k i ≤ p.k n := scalar.le (p.inc e)

theorem ks (n l) : p.k n ≤ p.seg n l := fun _ hz => Subring.subset_closure (Or.inl hz)

theorem segX {i n l} (e : l ≤ i) (h : i < n) : p.X i ∈ p.seg n l :=
  Subring.subset_closure (Or.inr ⟨_,e,h,rfl⟩)

theorem seg_le {n l} {B : Subring A} (a : p.k n ≤ B)
    (b : ∀ i, l ≤ i → i < n → p.X i ∈ B) : p.seg n l ≤ B := by
  apply Subring.closure_le.mpr
  rintro z (h|⟨i,hi,hin,rfl⟩)
  · exact a h
  · exact b i hi hin

theorem seg_base (n) : p.seg n n = p.k n :=
  le_antisymm (p.seg_le le_rfl (by intros; omega)) (p.ks n n)

theorem dx {i n} (h : i < n) : p.X i ∈ p.D n := p.segX (Nat.zero_le _) h

theorem kd (n) : p.k n ≤ p.D n := p.ks _ _

theorem mono : Monotone p.D := by
  intro i n le
  exact p.seg_le ((p.ki le).trans (p.kd _)) (fun _ _ h => p.dx (h.trans_le le))

theorem all_field (n i) : Guards (p.k n) (p.X i) := by
  apply Guards.of_field
  intro f hf
  rw [p.on_field]
  exact scalar.mk (p.deriv _ _ f hf)

theorem br_old {i n} (h : n ≤ i) {z} (hz : z ∈ p.k n) : br z (p.X i) = 0 := by
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp hz
  rw [p.on_field,p.kill _ _ (p.inc h hf),map_zero]

theorem old {i n} (h : n ≤ i) {z} (hz : z ∈ p.k n) : z*p.X i = p.X i*z :=
  (br_zero.mp (p.br_old h hz)).symm

theorem unit (i) : br (p.u (p.t i)) (p.X i) = 1 := by rw [p.on_field,p.coord,map_one]

theorem xne [Nontrivial A] (i) : p.X i ≠ 0 := by
  intro e
  have h := p.unit i
  rw [e,map_zero] at h
  exact zero_ne_one h

theorem finite (n l) (f) : p.seg n l ≤ finiteOperators (p.u f) := by
  apply p.seg_le
  · exact fun _ h => FiniteOrder.of_zero (scalar.com (scalar.mk
      (show f ∈ (⊤ : Subfield F) from trivial)) h)
  · intro i _ _
    exact (show FiniteOrder (p.u f) (p.X i) from ⟨1,by
      rw [cut_succ,show cut (p.u f) 1 (p.X i) = _ from p.on_field i f,scalar.br]⟩)

end Family
end RingResearch.Infinite
