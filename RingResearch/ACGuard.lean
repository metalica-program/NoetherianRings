module

public import RingResearch.ACBound

@[expose] public section


/-!
# Stability under changes of coordinates
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K W L : Subfield F}
  {B E : Subring A} {a b : A}

theorem br_add (a b x : A) : br (a+b) x = br a x + br b x := by
  simp only [br_eq]; noncomm_ring

theorem br_sub (a b x : A) : br (a-b) x = br a x - br b x := by
  simp only [br_eq]; noncomm_ring

theorem br_mul (a b x : A) : br (a*b) x = br a x*b + a*br b x := by
  simp only [br_eq]; noncomm_ring

theorem jacobi (a b x : A) : br (br a b) x = br a (br b x) - br b (br a x) := by
  simp only [br_eq]; noncomm_ring

theorem br_inv (u : F →+* A) (x : A) (f : F) :
    br x (u f⁻¹) = -(u f⁻¹ * br x (u f) * u f⁻¹) := by
  by_cases e : f = 0
  · simp [e]
  have h : u f⁻¹*u f = 1 := by rw [← map_mul,inv_mul_cancel₀ e,map_one]
  have k : u f*u f⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ e,map_one]
  rw [br_eq,br_eq,mul_sub,sub_mul,← mul_assoc,h,one_mul,← mul_assoc _ x (u f),mul_assoc _ (u f),
    k,mul_one,neg_sub]

theorem Guards.field {S : Subfield F} (g : Guards (scalar u S) a) {f} (hf : f ∈ S) :
    br (u f) a ∈ scalar u S := by
  rw [br_flip]; exact (scalar _ _).neg_mem (g _ (scalar.mk hf))

theorem Guards.commutator (g : Guards B a) (h : Guards B b) : Guards B (br a b) := by
  intro x hx
  rw [jacobi]; exact B.sub_mem (g _ (h _ hx)) (h _ (g _ hx))

theorem Guards.of_central (h : ∀ y ∈ B, br a y = 0) : Guards B a :=
  fun y hy => by rw [h y hy]; exact B.zero_mem

theorem Guards.scale {c : F} (g : Guards (scalar u K) a) (hc : c ∈ K) :
    Guards (scalar u K) (u c*a) := by
  intro z hz
  rw [br_mul,scalar.com (scalar.mk hc) hz,zero_mul,zero_add]
  exact (scalar _ _).mul_mem (scalar.mk hc) (g _ hz)

theorem Guards.sub (g : Guards B a) (h : Guards B b) : Guards B (a-b) := by
  intro x hx
  rw [br_sub]; exact B.sub_mem (g _ hx) (h _ hx)

def Mixed (K W L : Subfield F) :=
  K ≤ L ∧ L ≤ Subfield.closure ((K : Set F) ∪ (↑W ∩ ↑L))

theorem Mixed.guard (mix : Mixed K W L) (g : Guards (scalar u K) a)
    (h : ∀ z ∈ scalar u W, br a z = 0) : Guards (scalar u L) a := by
  intro z hz
  obtain ⟨f,hf,rfl⟩ := scalar_in.mp hz
  have aux {x : F} (hx : x ∈ Subfield.closure ((K : Set F) ∪ (↑W ∩ ↑L))) :
      x ∈ L ∧ br a (u x) ∈ scalar u L := by
    induction hx using Subfield.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨hy,hl⟩
      · exact ⟨mix.1 hy,scalar.le mix.1 (g _ (scalar.mk hy))⟩
      · exact ⟨hl,by rw [h _ (scalar.mk hy)]; exact (scalar u L).zero_mem⟩
    | one =>
      exact ⟨L.one_mem,by rw [map_one,br_eq,one_mul,mul_one,sub_self]; exact (scalar u L).zero_mem⟩
    | add _ _ _ _ x y =>
      exact ⟨L.add_mem x.1 y.1,by rw [map_add,map_add]; exact (scalar u L).add_mem x.2 y.2⟩
    | neg _ _ x =>
      exact ⟨L.neg_mem x.1,by rw [map_neg,map_neg]; exact (scalar u L).neg_mem x.2⟩
    | mul _ _ _ _ x y =>
      exact ⟨L.mul_mem x.1 y.1,by
        rw [map_mul,br_prod]
        exact (scalar u L).add_mem ((scalar u L).mul_mem x.2 (scalar.mk y.1))
          ((scalar u L).mul_mem (scalar.mk x.1) y.2)⟩
    | inv _ _ x =>
      have e := scalar.mk (u := u) (L.inv_mem x.1)
      exact ⟨L.inv_mem x.1,by
        rw [br_inv]; exact (scalar u L).neg_mem ((scalar u L).mul_mem
          ((scalar u L).mul_mem e x.2) e)⟩
  exact (aux (mix.2 hf)).2

end RingResearch.Infinite
