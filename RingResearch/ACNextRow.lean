module

public import RingResearch.ACDelta

@[expose] public section


/-!
# Coefficient extraction in the next independent row
-/

noncomputable section
namespace RingResearch.Infinite.Space
variable {F : Type} [Field F] (p : Space Var F)

theorem q_delta (n k l : ℕ) (v : Slot) (hv : v.weight < k+1) :
    p.Q n k l (p.delta n (p.X (n,v))) = p.P n k l (p.X (n,v)) := by
  cases v with
  | time =>
    change p.Q n k l (p.delta n (p.t n)) = p.P n k l (p.t n)
    rw [p.dt]
    cases k with
    | zero => exact (p.same _).trans (p.same _).symm
    | succ k =>
      have a : p.Q n (k+1) l (p.G n 0 0) = 0 :=
        p.target_old _ _ _ (p.gs _ _ _ (by omega))
      have b : p.P n (k+1) l (p.t n) = 0 :=
        p.source_old _ _ _ (p.ts _ (by omega))
      exact a.trans b.symm
  | jet r i =>
    change r+1 < k+1 at hv
    change p.Q n k l (p.delta n (p.G n r i)) = p.P n k l (p.G n r i)
    have h := p.target_old n k l (p.sm n (by omega : r+2 ≤ k+1) (p.lower n r i))
    rw [map_sub,sub_eq_zero] at h
    rw [p.dg,h]
    by_cases e : k = r+1
    · subst k
      by_cases el : l = i
      · subst l
        exact (p.same _).trans (p.same _).symm
      · exact (p.other (by simp [target,el] :
          (n,target (r+1) l) ≠ (n,Slot.jet (r+1) i))).trans
            (p.other (by simp [source,el] :
              (n,source (r+1) l) ≠ (n,Slot.jet r i))).symm
    · exact (p.target_old _ _ _ (p.gs _ _ _ (by omega : r+1+1 < k+1))).trans
        (p.source_old _ _ _ (p.gs _ _ _ (by omega : r+1 < k))).symm

theorem row_detect {n : ℕ} {d : F →+ F} (l : Leib d)
    (old : ∀ f ∈ p.K n, d f ∈ p.K n)
    {c : F} (hc : c ∈ p.K n) (extra : ∀ f ∈ p.W n, d f = c*p.delta n f)
    (k : ℕ) {f} (hf : f ∈ p.S n (k+1)) (i : ℕ) :
    p.Q n k i (d f) = c * p.P n k i f := by
  have q : Leib (p.Q n k i) := p.pd _
  have e : p.Q n k i (d f) - d (p.Q n k i f) = c*p.P n k i f := by
    refine p.agree (q.comm l) ((p.pd (n,source k i)).scale c) ?_ hf
    intro z hz
    change p.Q n k i (d (p.X z)) - d (p.Q n k i (p.X z)) = c*p.P n k i (p.X z)
    rw [p.target_old n k i (p.var hz),map_zero,sub_zero]
    rcases z with ⟨m,v⟩
    rcases hz with hm | ⟨he,hv⟩
    · have h : p.X (m,v) ∈ p.K n := p.var (show (m,v) ∈ before n from hm)
      rw [p.target_old _ _ _ (p.ks _ _ (old _ h)),p.source_old _ _ _ (p.ks _ _ h),mul_zero]
    · change m = n at he
      subst m
      rw [extra _ (p.inW _ _),q,p.target_old _ _ _ (p.ks _ _ hc),zero_mul,zero_add,
        p.q_delta _ _ _ _ hv]
  rwa [p.target_old n k i hf,map_zero,sub_zero] at e

end RingResearch.Infinite.Space
