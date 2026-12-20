module

public import RingResearch.ACNextRow

@[expose] public section


/-!
# Explicit directions and compatible truncations of the derivations
-/

noncomputable section
namespace RingResearch.Infinite.Space
variable {F : Type} [Field F] (p : Space Var F)

def h : ℕ → F
  | 0 => 0
  | n+1 => p.t n + ∑ j ∈ Finset.range n, p.G n (2*j+1) 0 * p.t j

theorem hm (n) : p.h n ∈ p.K n := by
  cases n with
  | zero => exact (p.K 0).zero_mem
  | succ n =>
    rw [h]
    apply (p.K _).add_mem (p.tm _)
    exact sum_mem fun j hj => (p.K _).mul_mem (p.gm _ _ _)
      (p.km (Nat.succ_le_succ (Nat.le_of_lt (Finset.mem_range.mp hj))) (p.tm _))

def onBlock (i : ℕ) (d : F →+ F) (n : ℕ) (f : F) : F :=
  if n < i then 0 else if n = i then p.vert n f else d (p.h n)*p.delta n f

def approx (i : ℕ) : ℕ → F →+ F
  | 0 => 0
  | n+1 => p.make fun z =>
    if z.1 < n then approx i n (p.X z) else p.onBlock i (approx i n) z.1 (p.X z)

def D (i : ℕ) : F →+ F := p.make (fun z => p.approx i (z.1+1) (p.X z))

theorem deriv (i) : Leib (p.D i) := p.leib _

theorem al (i n) : Leib (p.approx i n) := by
  cases n with
  | zero => intro a b; simp [approx]
  | succ n => exact p.leib _

theorem agree_var (i n : ℕ) {z : Var} (hz : z.1 < n) :
    p.D i (p.X z) = p.approx i n (p.X z) := by
  change z.1+1 ≤ n at hz
  induction hz with
  | refl => rw [D,p.rule]
  | @step n hn ih =>
    rw [ih,approx,p.rule,ite_eq_left (show z.1 < n from hn)]

theorem agree_old (i n) {f} (hf : f ∈ p.K n) :
    p.D i f = p.approx i n f :=
  p.agree (p.deriv i) (p.al i n) (fun _ hz => p.agree_var i n hz) hf

theorem rule_D (i n v) :
    p.D i (p.X (n,v)) = p.onBlock i (p.D i) n (p.X (n,v)) := by
  rw [p.agree_var i (n+1) (show (n,v).1 < n+1 from Nat.lt_succ_self n),
    approx,p.rule,ite_eq_right (Nat.lt_irrefl n)]
  change p.onBlock i (p.approx i n) n _ = _
  simp only [onBlock,p.agree_old i n (p.hm n)]

theorem D_kill (i) {f} (hf : f ∈ p.K i) : p.D i f = 0 := by
  refine p.kill (p.deriv i) ?_ hf
  rintro ⟨n,z⟩ h
  rw [p.rule_D,onBlock,ite_eq_left (show n < i from h)]

theorem D_vert (n) {f} (hf : f ∈ p.W n) : p.D n f = p.vert n f := by
  refine p.agree (p.deriv n) (p.vl n) ?_ hf
  rintro ⟨m,v⟩ he
  obtain rfl : m = n := he
  rw [p.rule_D,onBlock,ite_eq_right (Nat.lt_irrefl m),ite_eq_left rfl]

theorem D_at (n) {f} (hf : f ∈ p.K (n+1)) : p.D n f = p.vert n f := by
  refine p.agree (p.deriv n) (p.vl n) ?_ hf
  rintro ⟨m,v⟩ he
  have h : m ≤ n := Nat.le_of_lt_succ he
  rcases h.eq_or_lt with rfl|lt
  · exact p.D_vert _ (p.inW _ _)
  · have hk := p.km lt (p.inK m v)
    rw [p.D_kill _ hk,p.v_old hk]

theorem D_extra {i n : ℕ} (lt : i < n) {f} (hf : f ∈ p.W n) :
    p.D i f = p.D i (p.h n)*p.delta n f := by
  refine p.agree (p.deriv i) ((p.dl n).scale (p.D i (p.h n))) ?_ hf
  rintro ⟨m,v⟩ he
  change m = n at he
  subst m
  rw [p.rule_D,onBlock,ite_eq_right (Nat.not_lt.mpr lt.le),ite_eq_right (Ne.symm lt.ne)]
  rfl

theorem D_coord (i) : p.D i (p.t i) = 1 := (p.D_at i (p.tm _)).trans (p.vt i)

theorem D_stay (i n) : ∀ f ∈ p.K n, p.D i f ∈ p.K n := by
  induction n with
  | zero =>
    intro f hf
    rw [p.D_kill i (p.km (Nat.zero_le i) hf)]; exact (p.K 0).zero_mem
  | succ n ih =>
    intro f hf
    refine p.into (p.deriv i) le_rfl ?_ hf
    rintro ⟨m,v⟩ he
    have h : m ≤ n := Nat.le_of_lt_succ he
    rcases h.eq_or_lt with eq|lt
    · subst m
      rcases lt_trichotomy n i with lt|rfl|gt
      · rw [p.D_kill _ (p.km lt (p.inK n v))]
        exact (p.K _).zero_mem
      · rw [p.D_vert _ (p.inW _ _)]
        exact p.wk _ (p.vw (p.inW _ _))
      · rw [p.D_extra gt (p.inW _ _)]
        exact (p.K _).mul_mem (p.km (Nat.le_succ n) (ih _ (p.hm n)))
          (p.wk _ (p.dw (p.inW _ _)))
    · exact p.km (Nat.le_succ n) (ih _ (p.km lt (p.inK m v)))

end RingResearch.Infinite.Space
