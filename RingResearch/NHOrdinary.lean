module

public import RingResearch.NHBridge

@[expose] public section


/-!
# Ordinary primes in unital rings

Identify the sandwich criterion used in the proof with the definition by
products of two-sided ideals. No commutativity or Noetherianity is required.
-/

namespace RingResearch.Height

variable {R : Type} [Ring R]

theorem ordinary_iff_product (J : Ideal R) :
    Ordinary J ↔ J.IsTwoSided ∧ J ≠ ⊤ ∧
      ∀ A B : Ideal R, A.IsTwoSided → B.IsTwoSided → A * B ≤ J → A ≤ J ∨ B ≤ J := by
  constructor
  · rintro ⟨two,ne,h⟩
    refine ⟨two,ne,?_⟩
    intro A B _ _ hab
    by_cases ha : A ≤ J
    · exact Or.inl ha
    right
    obtain ⟨x,hx,nx⟩ := IsConcreteLE.not_le_iff_exists.mp ha
    intro y hy
    exact (h x y fun t => hab (Ideal.mul_mem_mul (A.mul_mem_right t hx) hy)).resolve_left nx
  · rintro ⟨two,ne,h⟩
    refine ⟨two,ne,?_⟩
    intro x y hxy
    let A : Ideal R := {
      carrier := {a | ∀ t : R, a * t * y ∈ J}
      zero_mem' := by intro t; simp
      add_mem' := by
        intro a b ha hb t
        rw [add_mul,add_mul]
        exact J.add_mem (ha t) (hb t)
      smul_mem' := by
        intro c a ha t
        change c * a * t * y ∈ J
        rw [mul_assoc c,mul_assoc c]
        exact J.mul_mem_left _ (ha t)
    }
    have ta : A.IsTwoSided := by
      constructor
      intro a c ha t
      rw [mul_assoc a c t]
      exact ha (c*t)
    let B : Ideal R := {
      carrier := {b | ∀ a ∈ A, a * b ∈ J}
      zero_mem' := by intro a ha; simp
      add_mem' := by
        intro b c hb hc a ha
        rw [mul_add]
        exact J.add_mem (hb a ha) (hc a ha)
      smul_mem' := by
        intro c b hb a ha
        change a * (c * b) ∈ J
        rw [← mul_assoc]
        exact hb _ (A.mul_mem_right c ha)
    }
    have tb : B.IsTwoSided := by
      constructor
      intro b c hb a ha
      rw [← mul_assoc]
      exact J.mul_mem_right _ (hb a ha)
    have hab : A * B ≤ J := Ideal.mul_le.mpr fun a ha _ hb => hb a ha
    have hy : y ∈ B := by
      intro a ha
      simpa only [mul_one] using ha 1
    exact (h A B ta tb hab).imp (fun ha => ha hxy) (fun hb => hb hy)

end RingResearch.Height
