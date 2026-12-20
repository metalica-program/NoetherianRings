module

public import RingResearch.ACFrame

@[expose] public section


/-!
# Independence of the old coordinates after extending the coefficients
-/

namespace RingResearch.Infinite
variable {A : Type} [Ring A] {E K B : Subring A} {t x : A}
  {S U : Set A} {G : AddSubgroup (A × A)}

theorem spread.mono (h : S ⊆ U) : spread S G ≤ spread U G := by
  intro z hz
  exact spread.ind (p := (· ∈ spread U G)) (fun _ ha _ hw => spread.mul (h ha) hw)
    (spread U G).zero_mem (fun _ _ => (spread U G).add_mem) (fun _ => (spread U G).neg_mem) hz

theorem spread.exhaust (f : ℕ → Set A) (hf : Monotone f)
    (h : ∀ z ∈ S, ∃ n, z ∈ f n) {z} (hz : z ∈ spread S G) : ∃ n, z ∈ spread (f n) G := by
  refine spread.ind (p := fun z => ∃ n, z ∈ spread (f n) G) ?_ ?_ ?_ ?_ hz
  · intro a ha w hw
    obtain ⟨n,hn⟩ := h a ha
    exact ⟨n,spread.mul hn hw⟩
  · exact ⟨0,(spread _ _).zero_mem⟩
  · intro u v hu hv
    obtain ⟨n,hn⟩ := hu
    obtain ⟨m,hm⟩ := hv
    exact ⟨max n m,(spread _ _).add_mem
      (spread.mono (hf (le_max_left _ _)) hn) (spread.mono (hf (le_max_right _ _)) hm)⟩
  · intro w hw
    obtain ⟨n,hn⟩ := hw
    exact ⟨_,(spread _ _).neg_mem hn⟩

theorem spread.first (h : ∀ a ∈ S, a ∈ E) (k : ∀ w ∈ G, w.1 ∈ E)
    {z} (hz : z ∈ spread S G) : z.1 ∈ E :=
  spread.ind (p := fun w => w.1 ∈ E) (fun _ ha _ hw => E.mul_mem (h _ ha) (k _ hw))
    E.zero_mem (fun _ _ => E.add_mem) (fun _ => E.neg_mem) hz

theorem spread.split {V : Set A} (x : A)
    (h : ∀ a ∈ S, ∃ d ∈ U, ∃ b ∈ V, a = d+x*b)
    {z} (hz : z ∈ spread S G) :
    ∃ u ∈ spread U G, ∃ v ∈ spread V G, z = u+multPair x v := by
  refine spread.ind (p := fun z => ∃ u ∈ spread U G, ∃ v ∈ spread V G, z = u+multPair x v) ?_ ?_ ?_ ?_ hz
  · intro a ha w hw
    obtain ⟨d,hd,b,hb,rfl⟩ := h a ha
    exact ⟨_,spread.mul hd hw,_,spread.mul hb hw,by ext <;> simp [multPair,add_mul,mul_assoc]⟩
  · exact ⟨0,(spread _ _).zero_mem,0,(spread _ _).zero_mem,by simp [multPair,Prod.mk_zero_zero]⟩
  · intro a b ha hb
    obtain ⟨u,hu,v,hv,rfl⟩ := ha
    obtain ⟨w,hw,r,hr,rfl⟩ := hb
    exact ⟨u+w,(spread _ _).add_mem hu hw,v+r,(spread _ _).add_mem hv hr,by
      rw [add_add_add_comm]; simp [multPair,mul_add,Prod.mk_add_mk]⟩
  · intro a ha
    obtain ⟨u,hu,v,hv,rfl⟩ := ha
    exact ⟨-u,(spread _ _).neg_mem hu,-v,(spread _ _).neg_mem hv,by
      rw [neg_add]; simp [multPair]⟩

theorem Slice.split_zero (s : Slice E t x) {u v} (hu : br t u = 0) (hv : v ∈ E)
    (e : u+x*v = 0) : u = 0 ∧ v = 0 := by
  have h : br t (u+x*v) = 0 := by rw [e,map_zero]
  rw [map_add,hu,zero_add] at h
  have he := s.disjoint' hv h
  rw [he,mul_zero,add_zero] at e
  exact ⟨e,he⟩

theorem Frame.extend (f : Frame E K B) (rat : Rational K)
    (g : Functional G) (ke : ∀ w ∈ G, w.1 ∈ E)
    (com : ∀ t ∈ K, ∀ w ∈ G, br t w.1 = 0)
    (sc : ∀ t ∈ K, ∀ w ∈ G, multPair t w ∈ G) :
    Functional (spread B G) := by
  induction f with
  | base =>
    have le : spread K G ≤ G := fun _ hz =>
      spread.ind (p := (· ∈ G)) sc G.zero_mem (fun _ _ => G.add_mem) (fun _ => G.neg_mem) hz
    exact fun w hw => g _ (le hw)
  | @step B t x kb be ht hx s _ ih =>
    let F (n : ℕ) : Set A := {a | a ∈ B ∧ cut t (n+1) a = 0}
    have m : Monotone F := fun _ _ le _ ha =>
      ⟨ha.1,cut_after ha.2 (Nat.succ_le_succ le)⟩
    have bnd (a) (ha : a ∈ B) : ∃ n, a ∈ F n := by
      obtain ⟨n,hn⟩ := s.finite a (be ha)
      exact ⟨n,ha,hn⟩
    intro z hz
    obtain ⟨n,hn⟩ := spread.exhaust F m bnd hz
    suffices ff : Functional (spread (F n) G) from ff _ hn
    clear z hz hn
    induction n with
    | zero => exact ih
    | succ n step =>
      intro w hw e
      have sub := s.shrink be (kb ht) hx (rat.inc kb)
      obtain ⟨u,hu,v,hv,rfl⟩ := spread.split (U := (central B t : Set A)) (V := F n)
        x (fun _ ha => by
          obtain ⟨d,hd,b,hb,h,rfl⟩ := sub.div_bound ha.1 ha.2
          exact ⟨d,hd,b,⟨hb,h⟩,rfl⟩) hw
      have ut : u.1 ∈ central E t := spread.first (E := central E t) (S := (central B t : Set A))
        (fun _ ha => ⟨be ha.1,ha.2⟩) (fun w hw => ⟨ke _ hw,com t ht w hw⟩) hu
      have vt : v.1 ∈ E := spread.first (S := F n) (fun _ ha => be ha.1) ke hv
      obtain ⟨zu,zv⟩ := s.split_zero ut.2 vt e
      change u.2+x*v.2 = 0
      rw [ih _ hu zu,step _ hv zv,mul_zero,zero_add]

end RingResearch.Infinite
