import Mathlib.Data.Set.Card

/- Direct computation of a meet. F is the ordered side, W the protected side. -/
namespace CeilingMeet
open Set
variable {X : Type*}
abbrev Rule (X : Type*) := Set X → Set X

structure Sub (C : Rule X) : Prop where
  small : ∀ P, C P ⊆ P
  shrink : ∀ {P R : Set X} {x : X}, P ⊆ R → x ∈ C R → x ∈ P → x ∈ C P

structure Plott (C : Rule X) : Prop extends Sub C where
  irc : ∀ {P R : Set X}, C R ⊆ P → P ⊆ R → C P = C R

variable (F W : Rule X)
def want (P : Set X) := {x | x ∈ F (insert x P)}
def hull (A : Set X) := {x | x ∈ A ∨ x ∉ want F A}
def above (A Y : Set X) := F (A ∪ Y) = A
def quasi (Y : Set X) := F Y = Y ∧ Y ⊆ W (want F Y)
def lower (L : Set (Set X)) (Y : Set X) := ∀ A ∈ L, above F A Y
def glb (L : Set (Set X)) (A : Set X) :=
  quasi F W A ∧ lower F L A ∧ ∀ Y, quasi F W Y → lower F L Y → above F A Y
def cap (L : Set (Set X)) := {x | ∀ A ∈ L, x ∈ hull F A}
def pool (P : Set X) := Pᶜ ∪ F P
def step (P : Set X) := P \ (F P \ W (pool F P))
def run : ℕ → Set X → Set X
  | 0, P => P
  | n+1, P => run n (step F W P)

variable {F W} {A Y P R : Set X} {L : Set (Set X)}

theorem want_anti (f : Sub F) : Antitone (want F) := by
  intro P R h x hx
  exact f.shrink (insert_subset_insert h) hx (mem_insert _ _)

theorem hull_choice (f : Plott F) (a : F A = A) : F (hull F A) = A := by
  have h : A ⊆ hull F A := fun _ hx => Or.inl hx
  have k : F (hull F A) ⊆ A := by
    intro x hx
    have e := f.small _ hx
    exact Or.resolve_right e (fun hn => hn (f.shrink (insert_subset e h) hx (mem_insert _ _)))
  exact (f.irc k h).symm.trans a

theorem ceiling (f : Plott F) (a : F A = A) :
    above F A Y ↔ Y ⊆ hull F A := by
  constructor
  · intro h x hx
    by_cases e : x ∈ A
    · exact Or.inl e
    right
    intro d
    have k : F (insert x A) = F (A ∪ Y) :=
      f.irc (by rw [show F (A ∪ Y) = A from h]; exact subset_insert _ _)
        (insert_subset (Or.inr hx) subset_union_left)
    change x ∈ F (insert x A) at d
    rw [k, show F (A ∪ Y) = A from h] at d
    exact e d
  · intro h
    have k := hull_choice f a
    exact (f.irc (by rw [k]; exact subset_union_left)
      (union_subset (fun _ hx => Or.inl hx) h)).trans k

theorem choose_above (f : Plott F) (h : Y ⊆ P) : above F (F P) Y :=
  f.irc subset_union_left (union_subset (f.small _) h)

theorem hull_below (f : Plott F) (a : F A = A) (y : F Y = Y)
    (h : above F A Y) : hull F Y ⊆ hull F A := by
  have t : F (A ∪ hull F Y) = F (A ∪ Y) := by
    refine (f.irc ?_ (union_subset subset_union_left (fun _ hx => Or.inr (Or.inl hx)))).symm
    intro x hx
    rcases f.small _ hx with ha | hy
    · exact Or.inl ha
    · have e := f.shrink subset_union_right hx hy
      rw [hull_choice f y] at e
      exact Or.inr e
  exact (ceiling f a).mp (t.trans h)

theorem pool_anti (f : Sub F) : Antitone (pool F) := by
  intro P R h x hx
  by_cases e : x ∈ P
  · exact Or.inr (f.shrink h (Or.resolve_left hx (fun n => n (h e))) e)
  · exact Or.inl e

theorem pool_hull (f : Plott F) (a : F A = A) :
    pool F (hull F A) = want F A := by
  unfold pool
  rw [hull_choice f a]
  have inc : A ⊆ want F A := by
    intro x hx
    change x ∈ F (insert x A)
    rwa [insert_eq_of_mem hx, a]
  ext x
  simp only [mem_union, mem_compl_iff, hull, mem_ofPred]
  specialize inc (a := x)
  tauto

theorem step_le (P : Set X) : step F W P ⊆ P := fun _ hx => hx.1

theorem step_mono (f : Sub F) (w : Sub W) : Monotone (step F W) := by
  intro P R h x hx
  refine ⟨h hx.1, fun bad => hx.2 ⟨f.shrink h bad.1 hx.1, fun ok => bad.2 ?_⟩⟩
  exact w.shrink (pool_anti f h) ok (Or.inr bad.1)

theorem hull_fixed (f : Plott F) (q : quasi F W Y) :
    step F W (hull F Y) = hull F Y := by
  unfold step
  rw [hull_choice f q.1, pool_hull f q.1]
  exact Subset.antisymm sdiff_subset (fun _ h => ⟨h, fun e => e.2 (q.2 e.1)⟩)

theorem fixed_quasi (f : Plott F) (w : Sub W) (e : step F W P = P) :
    quasi F W (F P) := by
  have a : F (F P) = F P := f.irc Subset.rfl (f.small _)
  have d : want F (F P) ⊆ pool F P := by
    rw [← pool_hull f a]
    exact pool_anti f.toSub ((ceiling f a).mp (choose_above f Subset.rfl))
  refine ⟨a, ?_⟩
  intro x hx
  have hp : x ∈ step F W P := e.symm ▸ (show x ∈ P from f.small _ hx)
  have ok : x ∈ W (pool F P) := by
    by_contra n
    exact hp.2 ⟨hx, n⟩
  apply w.shrink d ok
  change x ∈ F (insert x (F P))
  rwa [insert_eq_of_mem hx, a]

def MaxMenu (F W : Rule X) (L : Set (Set X)) (P : Set X) :=
  P ⊆ cap F L ∧ step F W P = P ∧ ∀ R, R ⊆ cap F L → step F W R = R → R ⊆ P

theorem readout (f : Plott F) (w : Sub W) (a : ∀ A ∈ L, F A = A)
    (m : MaxMenu F W L P) : glb F W L (F P) ∧ P = hull F (F P) := by
  have q := fixed_quasi f w m.2.1
  have l : lower F L (F P) :=
    fun A ha => (ceiling f (a A ha)).mpr (fun _ hx => m.1 (f.small _ hx) A ha)
  have keep : ∀ Y, quasi F W Y → lower F L Y → hull F Y ⊆ P := by
    intro Y y b
    apply m.2.2 _ _ (hull_fixed f y)
    exact fun _ hx A ha => hull_below f (a A ha) y.1 (b A ha) hx
  exact ⟨⟨q, l, fun Y y b => choose_above f (fun _ hx => keep Y y b (Or.inl hx))⟩,
    Subset.antisymm ((ceiling f q.1).mp (choose_above f Subset.rfl)) (keep _ q l)⟩

theorem unrestricted (f : Plott F) (w : Sub W) (a : ∀ A ∈ L, F A = A) :
    ∃ Y, glb F W L Y := by
  let S := {R | R ⊆ cap F L ∧ step F W R = R}
  refine ⟨F (⋃₀ S), (readout f w a ?_).1⟩
  refine ⟨?_, Subset.antisymm (step_le _) ?_, fun R h e => subset_sUnion_of_mem
    (show R ∈ S from ⟨h,e⟩)⟩
  · intro x hx
    obtain ⟨R,hr,t⟩ := mem_sUnion.mp hx
    exact hr.1 t
  · intro x hx
    obtain ⟨R,hr,t⟩ := mem_sUnion.mp hx
    apply step_mono f.toSub w (subset_sUnion_of_mem hr)
    rwa [hr.2]

theorem run_max [Finite X] (f : Sub F) (w : Sub W) (n : ℕ)
    (size : P.ncard ≤ n) :
    (run F W n P ⊆ P ∧ step F W (run F W n P) = run F W n P ∧
    ∀ R, R ⊆ P → step F W R = R → R ⊆ run F W n P) := by
  induction n generalizing P with
  | zero =>
    have z := (Set.ncard_eq_zero (s := P) (by toFinite_tac)).mp (Nat.eq_zero_of_le_zero size)
    rw [run, z]
    exact ⟨Subset.rfl, Subset.antisymm (step_le _) (empty_subset _), fun _ h _ => h⟩
  | succ n ih =>
    rw [run]
    by_cases e : step F W P = P
    · rw [e]
      have same : ∀ k, run F W k P = P := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [run, e, ihk]
      rw [same]
      exact ⟨Subset.rfl, e, fun _ h _ => h⟩
    have lt : step F W P ⊂ P := ⟨step_le _, fun h => e (Subset.antisymm (step_le _) h)⟩
    obtain ⟨b,c,d⟩ := ih (Nat.le_of_lt_succ (lt_of_lt_of_le (ncard_lt_ncard lt) size))
    refine ⟨b.trans (step_le _), c, fun R h r => d R ?_ r⟩
    exact r ▸ step_mono f w h

theorem direct_meet [Finite X] (f : Plott F) (w : Sub W)
    (a : ∀ A ∈ L, F A = A) :
    let P := run F W (Nat.card X) (cap F L)
    glb F W L (F P) ∧ P = hull F (F P) :=
  readout f w a (run_max f.toSub w _ (ncard_le_card _))

/-- The all-submenus formulation of worker quasi-stability. -/
theorem all_offers (w : Sub W) :
    quasi F W Y ↔ F Y = Y ∧ W Y = Y ∧
      ∀ T ⊆ want F Y, Y ⊆ W (Y ∪ T) := by
  have d : F Y = Y → Y ⊆ want F Y := by
    intro a x hx
    change x ∈ F (insert x Y)
    rwa [insert_eq_of_mem hx, a]
  constructor
  · rintro ⟨a,q⟩
    refine ⟨a, Subset.antisymm (w.small _) ?_, ?_⟩
    · exact fun _ h => w.shrink (d a) (q h) h
    · exact fun _ t _ h => w.shrink (union_subset (d a) t) (q h) (Or.inl h)
  · rintro ⟨a,_,q⟩
    have h := q _ Subset.rfl
    rw [union_eq_self_of_subset_left (d a)] at h
    exact ⟨a,h⟩

/- Jobs are edges. Only comparisons within a worker's incident edges matter.
   Strict orders imply both comparison conditions used below. -/
structure Workers (X : Type*) (I : Type*) where
  who : X → I
  good : X → Prop
  better : X → X → Prop
  irrefl : ∀ x, ¬better x x
  total : ∀ {x z}, who z = who x → z ≠ x → better z x ∨ better x z

variable {I : Type*} (u : Workers X I)

def best (P : Set X) : Set X :=
  {x | x ∈ P ∧ u.good x ∧ ∀ z ∈ P, u.who z = u.who x → ¬u.better z x}

theorem best_sub : Sub (best u) :=
  ⟨fun _ _ h => h.1, fun h t e =>
    ⟨e,t.2.1,fun z k => t.2.2 z (h k)⟩⟩

def jobless (Y : Set X) (z : X) := ∀ x ∈ Y, u.who z ≠ u.who x

def pairBlock (F : Rule X) (Y : Set X) (z : X) :=
  z ∉ Y ∧ z ∈ want F Y ∧ ((jobless u Y z ∧ u.good z) ∨
    ∃ x ∈ Y, u.who z = u.who x ∧ u.better z x)

def original (F : Rule X) (Y : Set X) :=
  F Y = Y ∧ (∀ x ∈ Y, u.good x) ∧
    (∀ x ∈ Y, ∀ z ∈ Y, u.who z = u.who x → z = x) ∧
    ∀ z, pairBlock u F Y z → jobless u Y z

theorem translation : original u F Y ↔ quasi F (best u) Y := by
  constructor
  · rintro ⟨a,g,m,q⟩
    refine ⟨a, fun x hx => ⟨?_, g x hx, ?_⟩⟩
    · change x ∈ F (insert x Y)
      rwa [insert_eq_of_mem hx, a]
    · intro z hz e b
      have n : z ∉ Y := fun t => u.irrefl x (m x hx z t e ▸ b)
      exact q z ⟨n,hz,Or.inr ⟨x,hx,e,b⟩⟩ x hx e
  · rintro ⟨a,q⟩
    refine ⟨a, fun _ h => (q h).2.1, ?_, ?_⟩
    · intro x hx z hz e
      by_contra n
      rcases u.total e n with b | b
      · exact (q hx).2.2 z (q hz).1 e b
      · exact (q hz).2.2 x (q hx).1 e.symm b
    · rintro z ⟨_,d,⟨j,_⟩ | ⟨x,hx,e,b⟩⟩
      · exact j
      · exact False.elim ((q hx).2.2 z d e b)

theorem original_meet [Finite X] (f : Plott F) (a : original u F A)
    (b : original u F Y) :
    let Z := F (run F (best u) (Nat.card X) (cap F {A,Y}))
    original u F Z ∧ above F A Z ∧ above F Y Z ∧
      ∀ T, original u F T → above F A T → above F Y T → above F Z T := by
  have h : ∀ U ∈ ({A,Y} : Set (Set X)), F U = U := by
    intro U t
    rcases Set.mem_insert_iff.mp t with rfl | t
    · exact a.1
    · rw [Set.mem_singleton_iff.mp t]
      exact b.1
  obtain ⟨⟨q,l,m⟩,_⟩ := direct_meet f (best_sub u) h
  refine ⟨(translation u).mpr q, l A (by simp), l Y (by simp), ?_⟩
  intro T o i j
  apply m T ((translation u).mp o)
  intro U t
  simp only [mem_insert_iff, mem_singleton_iff] at t
  rcases t with rfl | rfl
  · exact i
  · exact j

#print axioms ceiling
#print axioms step_mono
#print axioms readout
#print axioms direct_meet
#print axioms unrestricted
#print axioms all_offers
#print axioms translation
#print axioms original_meet
end CeilingMeet
