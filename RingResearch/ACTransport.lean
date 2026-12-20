module

public import RingResearch.ACDetect

@[expose] public section


/-!
# Protection survives all later conjugations

The old operator p and its conjugate q satisfy p X = X q. If X has
degree one for h, comparison one degree higher recovers the same top
coefficient. The degree-zero case is direct cancellation.
-/

namespace RingResearch.Infinite

variable {A F : Type} [Ring A] [Field F] {u : F →+* A} {K : Subfield F}
  {B : Subring A} {h : F} {X p q : A}

theorem Protected.degree {n : ℕ} (a : cut (u h) (n+1) p = 0) (e : p*X = X*q)
    (hx : cut (u h) (1+1) X = 0) (ne : cut (u h) 1 X ≠ 0)
    (cl : Clean B) (rat : Rational B) (hh : u h ∈ B) (xb : X ∈ B)
    (qb : q ∈ B) (fin : FiniteOrder (u h) q) : cut (u h) (n+1) q = 0 := by
  by_contra nz
  have nq : q ≠ 0 := fun hq => nz (by rw [hq,map_zero])
  obtain ⟨m,hm,hm'⟩ := fin.top nq
  have lt : n < m := by
    by_contra! le
    exact nz (cut_after hm' (Nat.succ_le_succ le))
  have zero := cut_after (cut_over a hx) (by omega : n+1+1 ≤ 1+m)
  rw [e,cut_top 1 m hx hm',Nat.choose_one_right] at zero
  exact cl.prod (cut_mem hh xb 1) (cut_mem hh qb m) ne hm
    (rat.cancel (by omega : 1+m ≠ 0) (zero.trans (smul_zero _).symm))

theorem Protected.move (b : Protected u K h p) (e : p*X = X*q)
    (top : br (u h) X ∈ scalar u K) (hx : X ≠ 0)
    (zero : br (u h) X = 0 → ∀ a ∈ scalar u K, br X a = 0)
    (cl : Clean B) (rat : Rational B) (kb : scalar u K ≤ B) (hk : h ∈ K)
    (xb : X ∈ B) (qb : q ∈ B) (fin : FiniteOrder (u h) q) : Protected u K h q := by
  obtain ⟨n,hn,ne⟩ := b
  have hh := kb (scalar.mk hk)
  have cn : cut (u h) (n+1) p = 0 := scalar.com (scalar.mk hk) hn
  have dx : cut (u h) 1 X ∈ scalar u K := top
  have cx : cut (u h) (1+1) X = 0 := scalar.com (scalar.mk hk) top
  suffices same : cut (u h) n p = cut (u h) n q by
    rw [same] at hn ne
    exact ⟨n,hn,ne⟩
  by_cases he : cut (u h) 1 X = 0
  · change br (u h) X = 0 at he
    have g := congrArg (cut (u h) n) e
    rw [cut_r he,cut_l he] at g
    have z := br_zero.mp (zero he _ hn)
    exact cl.left_cancel (kb hn) (cut_mem hh qb n) xb hx (z.symm.trans g)
  · have cq := Protected.degree cn e cx he cl rat hh xb qb fin
    have g := congrArg (cut (u h) (n+1)) e
    rw [cut_top n 1 cn cx,Nat.choose_symm_add,Nat.choose_one_right,add_comm n 1,
      cut_top 1 n cx cq,Nat.choose_one_right] at g
    have z := br_zero.mp (scalar.com dx hn)
    exact cl.left_cancel (kb hn) (cut_mem hh qb n) (kb dx) he
      (z.symm.trans (rat.cancel (by omega : 1+n ≠ 0) g))

end RingResearch.Infinite
