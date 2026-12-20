module

public import RingResearch.ADFlags
public import RingResearch.ACSetup

@[expose] public section


/-!
# Finite dimension bounds on intervals of right submodules
-/

namespace RingResearch.Infinite
open Set Filter Order

variable {A : Type} [Ring A] {T S : Subring A}
  {U V W G H : AddSubgroup A} {n m : ℕ}

abbrev Win (T : Subring A) (U V : AddSubgroup A) :=
  {W : AddSubgroup A // InWindow T U V W}

abbrev Rights (T : Subring A) := Win T ⊥ T.toAddSubgroup

def Dim (T : Subring A) (U V : AddSubgroup A) (n : ℕ) :=
  Dev (n : Ord) (Win T U V)

def FinW (T : Subring A) (U V : AddSubgroup A) := ∃ n, Dim T U V n

def Small (T : Subring A) := FinW T ⊥ T.toAddSubgroup

def SmallC (T : Subring A) (p : A) := FinW T (principal p T) T.toAddSubgroup

namespace Dim

theorem mono (h : Dim T U V n) (le : n ≤ m) : Dim T U V m :=
  Dev.mono h (Nat.cast_le.mpr le)

theorem transfer (h : Dim T U V n) (le : U ≤ G) (le' : H ≤ V) :
    Dim T G H n :=
  Dev.pull h (OrderEmbedding.ofMapLEIff
    (fun w => ⟨w.val,le.trans w.property.1,w.property.2.1.trans le',w.property.2.2⟩)
    (fun _ _ => Iff.rfl))

theorem of_smaller (h : Dim S U V n) (le : S ≤ T) : Dim T U V n :=
  Dev.pull h (OrderEmbedding.ofMapLEIff
    (fun w => ⟨w.val,w.property.1,w.property.2.1,w.property.2.2.smaller le⟩)
    (fun _ _ => Iff.rfl))

theorem from_icc {lo hi : Win T U V} 
    (h : Dev (n : Ord) (Icc lo hi)) : Dim T lo.val hi.val n := by
  let e : Win T lo.val hi.val ↪o Icc lo hi :=
    OrderEmbedding.ofMapLEIff
      (fun w => ⟨⟨w.val,lo.property.1.trans w.property.1,
        w.property.2.1.trans hi.property.2.1,w.property.2.2⟩,w.property.1,w.property.2.1⟩)
      (fun _ _ => Iff.rfl)
  exact h.pull e

theorem to_icc {lo hi : Win T U V} (h : Dim T lo.val hi.val n) :
    Dev (n : Ord) (Icc lo hi) :=
  Dev.pull h (OrderEmbedding.ofMapLEIff
    (fun w => ⟨w.val.val,w.property.1,w.property.2,w.val.property.2.2⟩)
    (fun _ _ => Iff.rfl))

theorem same (T : Subring A) (U : AddSubgroup A) (n : ℕ) : Dim T U U n := by
  have : Subsingleton (Win T U U) := ⟨fun a b => Subtype.ext
    ((le_antisymm a.property.2.1 a.property.1).trans (le_antisymm b.property.1 b.property.2.1))⟩
  exact dev_subsingleton _ _

theorem strict_split (G : AddSubgroup A) {V W : AddSubgroup A} (lt : V < W)
    (inf : W ⊓ G ≤ V ⊓ G) (sup : W ⊔ G ≤ V ⊔ G) : False := by
  apply lt.not_ge
  intro w hw
  obtain ⟨v,hv,g,hg,he⟩ := AddSubgroup.mem_sup.mp (sup (AddSubgroup.mem_sup_left hw))
  rw [← he] at hw ⊢
  have gw : g ∈ W := by simpa using W.sub_mem hw (lt.le hv)
  exact V.add_mem hv (inf (show g ∈ W ⊓ G from ⟨gw,hg⟩)).1

theorem split (cg : ClosedR T G) (hm : Dim T (U ⊓ G) (V ⊓ G) n)
    (hj : Dim T (U ⊔ G) (V ⊔ G) n) : Dim T U V n := by
  let f (x : Win T U V) : Win T (U ⊓ G) (V ⊓ G) × Win T (U ⊔ G) (V ⊔ G) :=
    (⟨x.val ⊓ G,inf_le_inf x.property.1 le_rfl,inf_le_inf x.property.2.1 le_rfl,
      x.property.2.2.meet cg⟩,
     ⟨x.val ⊔ G,sup_le_sup x.property.1 le_rfl,sup_le_sup x.property.2.1 le_rfl,
      x.property.2.2.join cg⟩)
  refine (Dev.prod hm hj).pullStrict (g := f) ?_
  intro x y lt
  exact lt_of_le_not_ge ⟨inf_le_inf (show x.val ≤ y.val from lt.le) le_rfl,
    sup_le_sup (show x.val ≤ y.val from lt.le) le_rfl⟩
    (fun h => strict_split G (show x.val < y.val from lt) h.1 h.2)

end Dim

theorem FinW.split (cg : ClosedR T G) (hm : FinW T (U ⊓ G) (V ⊓ G))
    (hj : FinW T (U ⊔ G) (V ⊔ G)) : FinW T U V := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨n,hn⟩ := hj
  exact ⟨max m n,Dim.split cg (hm.mono (le_max_left _ _)) (hn.mono (le_max_right _ _))⟩

end RingResearch.Infinite
