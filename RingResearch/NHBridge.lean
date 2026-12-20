module

public import RingResearch.NHAnswer

@[expose] public section


/-!
# Transporting ordinary two-sided prime ideals to the skew polynomial ring

Write R = k + w T. For an ordinary prime Q of R other than w T, the
two-sided ideal J = {x : w T x T ⊆ Q} of T is prime, and Q is recovered
as {q ∈ R : q w T ⊆ J}. This avoids assuming that either prime is
completely prime.
-/

namespace RingResearch.Height

/-- Two-sided primeness, expressed by the sandwich criterion in a unital ring. -/
def Ordinary {T : Type} [Ring T] (J : Ideal T) : Prop :=
  J.IsTwoSided ∧ J ≠ ⊤ ∧ ∀ x y : T, (∀ t : T, x * t * y ∈ J) → x ∈ J ∨ y ∈ J

namespace Poly

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}
variable (E : Poly σ T) (S : Separates k σ)

def front (a : T) : E.small S := ⟨E.w * a, E.wmul_mem S a⟩

/-- Largest two-sided ideal J of T such that w T J T ⊆ Q. -/
def bridge (Q : Ideal (E.small S)) : Ideal T where
  carrier := {x | ∀ s t : T, E.front S (s * x * t) ∈ Q}
  zero_mem' := by
    intro s t
    have he : E.front S (s * 0 * t) = 0 := by
      apply Subtype.ext
      change E.w * (s * 0 * t) = 0
      simp
    rw [he]
    exact Q.zero_mem
  add_mem' := by
    intro x y hx hy s t
    have he : E.front S (s * (x+y) * t) =
        E.front S (s * x * t) + E.front S (s * y * t) := by
      apply Subtype.ext
      change E.w * (s * (x+y) * t) = E.w * (s * x * t) + E.w * (s * y * t)
      rw [mul_add,add_mul,mul_add]
    rw [he]
    exact Q.add_mem (hx s t) (hy s t)
  smul_mem' := by
    intro a x hx s t
    change E.front S (s * (a * x) * t) ∈ Q
    rw [← mul_assoc s a x]
    exact hx (s*a) t

instance bridge_two (Q : Ideal (E.small S)) : (E.bridge S Q).IsTwoSided := by
  constructor
  intro x y hx s t
  rw [← mul_assoc s x y, mul_assoc]
  exact hx s (y*t)

theorem bridge_mono {Q₁ Q₂ : Ideal (E.small S)} (h : Q₁ ≤ Q₂) :
    E.bridge S Q₁ ≤ E.bridge S Q₂ :=
  fun _ hx s t => h (hx s t)

variable [Nontrivial H] (Q : Ideal (E.small S)) (hq : Ordinary Q)
  (hne : Q ≠ RingHom.ker (E.aug S))

theorem ker_front (x : E.small S) (hx : x ∈ RingHom.ker (E.aug S)) :
    ∃ t : T, E.front S t = x := by
  obtain ⟨t,ht⟩ := E.rep S x
  change E.aug S x = 0 at hx
  rw [hx,map_zero,zero_add] at ht
  exact ⟨t,Subtype.ext ht⟩

include hq hne

theorem front_outside : ∃ a : T, E.front S a ∉ Q := by
  by_contra! bad
  apply hne
  symm
  apply (RingHom.ker_isMaximal_of_surjective _ (E.aug_surj S)).eq_of_le hq.2.1
  intro x hx
  obtain ⟨a,rfl⟩ := E.ker_front S x hx
  exact bad a

theorem bridge_prime : Ordinary (E.bridge S Q) := by
  refine ⟨inferInstance,?_,?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro he
    obtain ⟨a,ha⟩ := E.front_outside S Q hq hne
    apply ha
    simpa using he a 1
  · intro x y h
    by_contra! bad
    have hx : ¬ ∀ s t : T, E.front S (s * x * t) ∈ Q := bad.1
    have hy : ¬ ∀ s t : T, E.front S (s * y * t) ∈ Q := bad.2
    push Not at hx hy
    obtain ⟨s,t,hx⟩ := hx
    obtain ⟨u,v,hy⟩ := hy
    have hor : E.front S (s * x * t) ∈ Q ∨ E.front S (u * y * v) ∈ Q := by
      apply hq.2.2
      intro r
      have he : E.front S (s * x * t) * r * E.front S (u * y * v) =
          E.front S (s * (x * (t * r.val * E.w * u) * y) * v) := by
        apply Subtype.ext
        change E.w * (s * x * t) * r.val * (E.w * (u * y * v)) =
          E.w * (s * (x * (t * r.val * E.w * u) * y) * v)
        simp only [mul_assoc]
      rw [he]
      exact h _ s v
    exact hor.elim hx hy

theorem bridge_contract (q : E.small S) (h : q.val ∈ E.bridge S Q) : q ∈ Q := by
  obtain ⟨a,ha⟩ := E.front_outside S Q hq hne
  apply Or.resolve_left _ ha
  apply hq.2.2 (E.front S a) q
  intro r
  have he : E.front S a * r * q = E.front S (a * r.val * q.val * 1) := by
    apply Subtype.ext
    change E.w * a * r.val * q.val = E.w * (a * r.val * q.val * 1)
    simp only [mul_assoc,mul_one]
  rw [he]
  exact h _ _

theorem bridge_iff (q : E.small S) :
    q ∈ Q ↔ ∀ t : T, q.val * E.w * t ∈ E.bridge S Q := by
  constructor
  · intro h t a b
    have := hq.1
    have he : E.front S (a * (q.val * E.w * t) * b) =
        E.front S a * q * E.front S (t*b) := by
      apply Subtype.ext
      change E.w * (a * (q.val * E.w * t) * b) = E.w * a * q.val * (E.w * (t*b))
      simp only [mul_assoc]
    rw [he]
    exact Q.mul_mem_right _ (Q.mul_mem_left _ h)
  · intro h
    obtain ⟨a,ha⟩ := E.front_outside S Q hq hne
    apply Or.resolve_right _ ha
    apply hq.2.2 q (E.front S a)
    intro r
    have hp : r * E.front S a ∈ RingHom.ker (E.aug S) :=
      Ideal.mul_mem_left _ _ (E.w_in_ker S a)
    obtain ⟨t,ht⟩ := E.ker_front S _ hp
    rw [mul_assoc,← ht]
    apply E.bridge_contract S Q hq hne
    change q.val * (E.w * t) ∈ E.bridge S Q
    rw [← mul_assoc]
    exact h t

omit hq hne in
theorem bridge_lt {U V : Ideal (E.small S)} (hu : Ordinary U) (hv : Ordinary V)
    (nu : U ≠ RingHom.ker (E.aug S)) (nv : V ≠ RingHom.ker (E.aug S))
    (lt : U < V) : E.bridge S U < E.bridge S V := by
  apply lt_of_le_not_ge (E.bridge_mono S lt.le)
  intro le
  apply lt.not_ge
  intro x hx
  exact (E.bridge_iff S U hu nu x).mpr (fun t => le ((E.bridge_iff S V hv nv x).mp hx t))

end Poly
end RingResearch.Height
