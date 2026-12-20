module

public import RingResearch.NHBridge
public import RingResearch.NHOrder

@[expose] public section


/-!
# Separating DCC from pointwise finite prime height

Finite height bounds except at one prime force DCC. In a domain a minimal
nonzero ordinary prime has height exactly one.
-/

namespace RingResearch.Height

variable {R : Type} [Ring R]

/-- Chain lengths count strict inclusions, including when n = 0. -/
def FiniteHeight (J : Ideal R) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, ∀ f : Fin (n+1) → Ideal R,
    StrictMono f → (∀ i, Ordinary (f i)) → (∀ i, f i ≤ J) → n ≤ N

def PrimeDCC (R : Type) [Ring R] : Prop :=
  ∀ f : ℕ → Ideal R, StrictAnti f → (∀ i, Ordinary (f i)) → False

def HeightOne (J : Ideal R) : Prop :=
  Ordinary (⊥ : Ideal R) ∧ Ordinary J ∧ ⊥ < J ∧ ∀ I < J, Ordinary I → I = ⊥

theorem ordinary_of_complete {J : Ideal R} (ht : J.IsTwoSided) (hp : J.IsPrime) :
    Ordinary J := by
  refine ⟨ht,hp.ne_top,fun a b h => hp.mem_or_mem ?_⟩
  simpa using h 1

theorem tall_infinite {P : Ideal R} (h : Tall P) : ¬FiniteHeight P := by
  rintro ⟨N,hN⟩
  obtain ⟨f,hf,_,hp⟩ := h (N+1)
  exact (Nat.not_succ_le_self N) (hN _ f hf
    (fun i => ordinary_of_complete (hp i).1 (hp i).2.1) (fun i => (hp i).2.2.le))

theorem dcc_except_one (P : Ideal R)
    (hb : ∀ Q : Ideal R, Ordinary Q → Q ≠ P → FiniteHeight Q) : PrimeDCC R := by
  intro f hf hp
  have ex : ∃ i, f i ≠ P := by
    by_cases h : f 0 = P
    · exact ⟨1, (hf (show 0 < 1 by decide)).ne.trans_eq h⟩
    · exact ⟨0,h⟩
  obtain ⟨i,hi⟩ := ex
  obtain ⟨N,hN⟩ := hb _ (hp i) hi
  let g (j : Fin (N+1+1)) := f (i + (N+1-j.val))
  have hg : StrictMono g := by
    intro a b hab
    apply hf
    have : a.val < b.val := hab
    omega
  exact Nat.not_succ_le_self N (hN _ g hg (fun _ => hp _)
    (fun _ => hf.antitone (Nat.le_add_right _ _)))

theorem height_one_below [IsDomain R] (hd : PrimeDCC R) (J : Ideal R)
    (hp : Ordinary J) (hn : J ≠ ⊥) : ∃ I ≤ J, HeightOne I := by
  obtain ⟨I,hle,⟨hi,ne⟩,hm⟩ := minimal_of_dcc (fun Q : Ideal R => Ordinary Q ∧ Q ≠ ⊥)
    (fun f hf h => hd f hf (fun i => (h i).1)) (x := J) ⟨hp,hn⟩
  refine ⟨I,hle,ordinary_of_complete inferInstance inferInstance,hi,bot_lt_iff_ne_bot.mpr ne,?_⟩
  intro A ha pa
  exact by_contra (fun na => hm A ha ⟨pa,na⟩)

end RingResearch.Height
