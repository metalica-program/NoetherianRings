module

public import RingResearch.ACLaw

@[expose] public section


/-!
# Simultaneous noncharacteristic directions

The odd rows used in h (zero-based indices) are disjoint from the rows
hit by applying the old horizontal motion to those variables.
-/

noncomputable section
namespace RingResearch.Infinite.Space
variable {F : Type} [Field F] (p : Space Var F) {n i j l : ℕ}

def probe (n j l) := p.partialD (n,.jet (2*j+1) l)

theorem pl (n j l) : Leib (p.probe n j l) := p.pd _

theorem probe_k (j l) {f} (hf : f ∈ p.K n) : p.probe n j l f = 0 :=
  p.erase (s := before n) (by simp [before]) hf

theorem probe_hit (n j l) : p.probe n j l (p.G n (2*j+1) l) = 1 := p.same _

theorem probe_miss {r} (h : 2*j+1 ≠ r) (n l) :
    p.probe n j l (p.G n r l) = 0 := p.other (by simp [h])

theorem probe_old (lt : i < n) (j k : ℕ) (hk : k < n) :
    p.probe n j 0 (p.D i (p.G n (2*k+1) 0 * p.t k)) =
      p.probe n j 0 (p.G n (2*k+1) 0) * p.D i (p.t k) := by
  have t := p.km hk (p.tm k)
  rw [p.deriv i,p.D_extra lt (p.gw _ _ _),p.dg0,map_add,p.pl,p.pl,p.pl,
    p.probe_k _ _ (p.D_stay i n _ (p.hm n)),p.probe_k _ _ t,
    p.probe_k _ _ (p.D_stay i _ _ t),p.probe_miss (by omega : 2*j+1 ≠ 2*k+1+1)]
  ring

theorem probe_dir (lt : i < n) (hj : j < n) :
    p.probe n j 0 (p.D i (p.h (n+1))) = p.D i (p.t j) := by
  have aux : p.probe n j 0 (p.D i (p.t n)) = 0 := by
    rw [p.D_extra lt (show p.t n ∈ p.W n from p.inW n .time),p.dt,p.pl,
      p.probe_k _ _ (p.D_stay i n _ (p.hm n)),p.probe_miss (by omega : 2*j+1 ≠ 0)]
    simp
  rw [h,map_add,map_sum,map_add,aux,zero_add,map_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj),p.probe_old lt j j hj,p.probe_hit,one_mul]
  intro k hk ne
  rw [p.probe_old lt j k (Finset.mem_range.mp hk),
    p.probe_miss (by omega : 2*j+1 ≠ 2*k+1),zero_mul]

theorem probe_last (hj : j < n) : p.probe n j 1 (p.D n (p.h (n+1))) = p.t j := by
  have aux (k) (hk : k < n) :
      p.probe n j 1 (p.D n (p.G n (2*k+1) 0*p.t k)) =
        p.probe n j 1 (p.G n (2*k+1) 1) * p.t k := by
    have t := p.km hk (p.tm k)
    rw [p.deriv,p.D_vert n (p.gw _ _ _),p.vg,p.D_kill _ t,mul_zero,add_zero,
      p.pl,p.probe_k _ _ t,mul_zero,add_zero]
  rw [h,map_add,map_sum,p.D_coord,map_add,(p.pl _ _ _).one,zero_add,map_sum,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj),aux _ hj,p.probe_hit,one_mul]
  intro k hk ne
  rw [aux k (Finset.mem_range.mp hk),p.probe_miss (by omega : 2*j+1 ≠ 2*k+1),zero_mul]

theorem time_ne (n) : p.t n ≠ 0 := by
  intro h
  have a := p.D_coord n
  rw [h,map_zero] at a
  exact zero_ne_one a

theorem nonzero (lt : i < n) : p.D i (p.h n) ≠ 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|hi
    · cases i with
      | zero =>
        simpa only [h,Finset.range_zero,Finset.sum_empty,add_zero,p.D_coord] using (one_ne_zero : (1:F) ≠ 0)
      | succ i =>
        intro e
        have hh := p.probe_last (Nat.zero_lt_succ i)
        rw [e,map_zero] at hh
        exact p.time_ne _ hh.symm
    · intro e
      have hh := p.probe_dir hi hi
      rw [e,map_zero,p.D_coord] at hh
      exact zero_ne_one hh

theorem test {m n : ℕ} (h : m < n) :
    ∃ a : Test (p.K m) (p.K n) m, ∀ i < m, a.v i = p.D i (p.h n) := by
  cases n with
  | zero => omega
  | succ n =>
    have e := Nat.le_of_lt_succ h
    refine ⟨⟨fun j => p.probe n j 0,fun i => p.D i (p.h (n+1)),p.km h.le,
      fun _ _ => p.pl _ _ _,fun _ _ _ hf => p.probe_k _ _ (p.km e hf),
      fun i _ => p.D_stay i _ _ (p.hm _),?_,?_,?_⟩,fun _ _ => rfl⟩
    · intro i hi j hj
      rw [p.probe_dir (hi.trans_le e) (hj.trans_le e)]
      exact p.D_stay _ _ _ (p.km hj (p.tm j))
    · intro i hi
      rw [p.probe_dir (hi.trans_le e) (hi.trans_le e),p.D_coord]
    · intro i hi j hj
      rw [p.probe_dir (hi.trans_le e) (hj.trans (hi.trans_le e))]
      exact p.D_kill _ (p.km hj (p.tm j))

end RingResearch.Infinite.Space
