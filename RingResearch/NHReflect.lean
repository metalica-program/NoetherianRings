module

public import RingResearch.NHBridge

@[expose] public section


/-!
# Complete primality and height bounds below the distinguished prime

The height argument transports ordinary prime chains directly. It does
not require complete primality of any member of the chain.
-/

namespace RingResearch.Height.Poly

variable {H T k : Type} [CommRing H] [Ring T] [Field k] [Algebra k H] {σ : RingAut H}
variable (E : Poly σ T) (S : Separates k σ) [Nontrivial H]

theorem ordinary_complete (hall : ∀ J : Ideal T, Ordinary J → J.IsPrime) :
    ∀ Q : Ideal (E.small S), Ordinary Q → Q.IsPrime := by
  intro Q hq
  by_cases he : Q = RingHom.ker (E.aug S)
  · rw [he]
    exact RingHom.ker_isPrime _
  have hp := hall _ (E.bridge_prime S Q hq he)
  refine ⟨hq.2.1,?_⟩
  intro x y h
  by_cases hx : x.val ∈ E.bridge S Q
  · exact Or.inl (E.bridge_contract S Q hq he x hx)
  right
  apply (E.bridge_iff S Q hq he y).mpr
  intro t
  have hm := (E.bridge_iff S Q hq he (x*y)).mp h t
  change x.val * y.val * E.w * t ∈ E.bridge S Q at hm
  rw [mul_assoc x.val y.val, mul_assoc x.val] at hm
  exact (hp.mem_or_mem hm).resolve_left hx

theorem ordinary_bound (bound : ∀ J : Ideal T, Ordinary J →
    ∃ N : ℕ, ∀ n : ℕ, ∀ f : Fin (n+1) → Ideal T,
      StrictMono f → (∀ i, Ordinary (f i)) → (∀ i, f i ≤ J) → n ≤ N) :
    ∀ Q : Ideal (E.small S), Ordinary Q → Q ≠ RingHom.ker (E.aug S) →
      ∃ N : ℕ, ∀ n : ℕ, ∀ f : Fin (n+1) → Ideal (E.small S),
        StrictMono f → (∀ i, Ordinary (f i)) → (∀ i, f i ≤ Q) → n ≤ N := by
  intro Q hq hne
  obtain ⟨N,hN⟩ := bound _ (E.bridge_prime S Q hq hne)
  refine ⟨N,?_⟩
  intro n f hf hp hle
  have nf (i) : f i ≠ RingHom.ker (E.aug S) := by
    intro he
    apply hne
    symm
    apply (RingHom.ker_isMaximal_of_surjective _ (E.aug_surj S)).eq_of_le hq.2.1
    rw [← he]
    exact hle i
  exact hN n (fun i => E.bridge S (f i))
    (fun i j hij => E.bridge_lt S (hp i) (hp j) (nf i) (nf j) (hf hij))
    (fun i => E.bridge_prime S (f i) (hp i) (nf i))
    (fun i => E.bridge_mono S (hle i))

end RingResearch.Height.Poly
