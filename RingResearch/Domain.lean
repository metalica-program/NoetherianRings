module

public import RingResearch.Degrees
public import RingResearch.Clear

@[expose] public section


/-!
# Absence of zero divisors
-/

namespace RingResearch.Model
noncomputable section

variable {P : Type} [PartialOrder P] (p : Listing P)

theorem part_eq (k : Bits) (f v : Bits → B) (g h : Bits) :
    (twisted p).frame.coeff k ((twisted p).frame.term g (inc (f g)) * (twisted p).frame.term h (inc (v h))) =
      inc (part p k f v (g,h)) := by
  rw [(twisted p).frame.mul]
  by_cases he : k = g+h
  · have hpart : part p k f v (g,h) = product p g h (f g) (v h) := ite_eq_left he
    rw [hpart,he,(twisted p).frame.same,act_inc,product,map_mul,map_mul]
    rfl
  · have hpart : part p k f v (g,h) = 0 := ite_eq_right he
    rw [(twisted p).frame.other he,hpart,map_zero]

theorem coeff_prod (k : Bits) (s t : Finset Bits) (f v : Bits → B) :
    (twisted p).frame.coeff k (polySum p s f * polySum p t v) =
      inc (∑ i ∈ s ×ˢ t, part p k f v i) := by
  rw [polySum,polySum,Finset.sum_mul, map_sum,Finset.sum_product,map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun h _ => part_eq p k f v g h

theorem integral_product {x w : RingOf p} (hx : x ≠ 0) (hw : w ≠ 0)
    (hf : ∀ g, ∃ b : B, (twisted p).frame.coeff g x = inc b)
    (hv : ∀ g, ∃ b : B, (twisted p).frame.coeff g w = inc b) : x*w ≠ 0 := by
  obtain ⟨s,f,hs,hf',ex⟩ := as_sum p x hx hf
  obtain ⟨t,v,ht,hv',ew⟩ := as_sum p w hw hv
  obtain ⟨k,hk⟩ := survives p hs ht hf' hv'
  intro he
  apply hk
  apply inj
  rw [← coeff_prod,← ex,← ew,he,map_zero,map_zero]

theorem nonzero_product {x w : RingOf p} (hx : x ≠ 0) (hw : w ≠ 0) : x*w ≠ 0 := by
  obtain ⟨u,hu,hf⟩ := left_clear p x
  obtain ⟨v,hv,hg⟩ := right_clear p w
  have h₁ : u*x ≠ 0 := fun h => hx (hu.mul_left_cancel (h.trans (mul_zero u).symm))
  have h₂ : w*v ≠ 0 := fun h => hw (hv.mul_right_cancel (h.trans (zero_mul v).symm))
  intro he
  apply integral_product p h₁ h₂ hf hg
  rw [mul_assoc,← mul_assoc x,he,zero_mul,mul_zero]

instance domain : IsDomain (RingOf p) := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · refine ⟨?_⟩
    intro x v h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (Classical.byContradiction fun hv => nonzero_product p hx hv h)
  · exact nontrivial_of_ne ((twisted p).frame.scalar 0) ((twisted p).frame.scalar 1)
      (fun he => zero_ne_one ((twisted p).frame.scalar_inj he))

end
end RingResearch.Model
