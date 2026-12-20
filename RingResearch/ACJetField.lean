module

public import RingResearch.ACSlots

@[expose] public section


/-!
# The coefficient projections of a block
-/

noncomputable section
namespace RingResearch.Infinite.Space

variable {F : Type} [Field F] (p : Space Var F)

def P (n k l : ℕ) := p.partialD (n,source k l)
def Q (n k l : ℕ) := p.partialD (n,target k l)
def J (n l : ℕ) := p.partialD (n,Slot.jet 0 (l+1))

theorem source_old (n k l) {f} (hf : f ∈ p.S n k) : p.P n k l f = 0 :=
  p.erase (s := strip n k) (by simp [strip,source_weight]) hf

theorem target_old (n k l) {f} (hf : f ∈ p.S n (k+1)) : p.Q n k l f = 0 :=
  p.erase (s := strip n (k+1)) (by simp [strip,target_weight]) hf

theorem target_g (n k l i) : p.Q n k l (p.G n 0 (i+1)) = 0 := by
  apply p.other
  cases k <;> simp [target]

theorem p_constants [CharZero F] (n k) :
    Constants (p.S n k) (p.S n (k+1)) (fun l => p.P n k l) where
  stay _ _ hf := p.stays _ hf
  one _ := (p.pd _).one
  only f hf h := by
    apply p.restrict hf
    intro i hi ne
    obtain ⟨l,rfl⟩ := strip_next hi ne
    exact h l

def jets [CharZero F] (n : ℕ) : Jets (p.K n) (p.K (n+1)) where
  S := p.S n
  g i := p.G n 0 (i+1)
  P k l := p.P n k l
  Q := p.Q n
  J := p.J n
  base := p.s0 n
  step := p.sm n
  sl := p.sk n
  all _ := p.s_all n
  gl _ := p.gm _ _ _
  con := p.p_constants n
  qlin k l := (p.pd _).linear (fun _ hf => p.target_old n k l hf) _
  qmem _ _ _ hf := p.stays _ hf
  qkill k l _ hf := p.target_old n k l hf
  qg := p.target_g n
  jlin i := (p.pd _).linear (fun _ hf => p.erase
    (i := (n,Slot.jet 0 (i+1))) (s := before n) (by simp [before]) hf) _
  jmem _ _ hf := p.stays _ hf
  jone _ := (p.pd _).one
  jlow n i hi := by
    apply p.other
    simp [show n ≠ i by omega]
  jtop _ := p.same _

end RingResearch.Infinite.Space
