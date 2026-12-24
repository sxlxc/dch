module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRecast
public import DCH.Merger.MarkerScheduleSpacing
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open CreateShortcuts Set
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}

/-- Retire cuts wholly contained in the open gap. When the run has at
least three elements, install a cut joining the extreme input points. -/
def effect (K : Finset Shortcut) (m : MarkerGap S T H) :=
  (K.filter fun k => ¬ k.extent (upperClosure T) ⊆ m.slab) ∪
    (m.guardedCut (protectedCuts m)).toFinset

theorem effect_changes (m : MarkerGap S T H) (K : Finset Shortcut) :
    Changes T K (effect K m) m.lo.1 m.hi.1 := by
  constructor
  · intro k mk gone
    by_contra off
    exact gone (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mk,off⟩))
  intro k mk new_
  have hit := (Finset.mem_union.mp mk).resolve_left (fun a => new_ (Finset.mem_filter.mp a).1)
  have eq := Option.mem_toFinset.mp hit
  obtain ⟨E,same,clear⟩ := protect m
  have test := guardedCut_spec m E clear
  dsimp only at test
  rw [same,eq] at test
  exact test.2.2.2.1

theorem effect_local (m : MarkerGap S T H)
    (stable : ∀ x ∈ m.slab, Agrees T H K x) :
    ∀ x ∈ m.slab, Agrees T (effect H m) (effect K m) x := by
  intro x hit
  apply Agrees.of_hits
  intro k mk
  simp only [effect,Finset.mem_union,Finset.mem_filter,(stable x hit).cuts k mk]

def Apart (T : Finset Point) (H : Finset Shortcut) :=
  (H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T))

def Active (S T : Finset Point) (H : Finset Shortcut) :=
  ∀ k ∈ H, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)

theorem protected_apart (m : MarkerGap S T H) (old : Apart T H) :
    Apart T (protectedCuts m) :=
  fun _ mu _ mv => old (Finset.mem_filter.mp mu).1 (Finset.mem_filter.mp mv).1

theorem effect_apart (m : MarkerGap S T H) (old : Apart T H) :
    Apart T (effect H m) := by
  change Apart T (protectedCuts m ∪ (m.guardedCut (protectedCuts m)).toFinset)
  cases hit : m.guardedCut (protectedCuts m) with
  | none => simpa using protected_apart m old
  | some k => simpa [Apart] using (new_chord hit old).2.2.2.2.1

theorem effect_step (m : MarkerGap S T H) (old : Apart T H)
    (stable : ∀ x ∈ m.slab, Agrees T H K x)
    (active : Active S T K) (separate : Apart T K) :
    Active S T (effect K m) ∧ Apart T (effect K m) := by
  constructor
  · intro k mk
    rcases Finset.mem_union.mp mk with orig|fresh
    · exact active _ (Finset.mem_filter.mp orig).1
    have ready := new_chord (gap:=m) (Option.mem_toFinset.mp fresh) old
    exact ⟨ready.1,ready.2.1⟩
  intro p mp q mq ne
  apply Set.disjoint_left.mpr
  intro x xp xq
  by_cases inside : x ∈ m.slab
  · have same := effect_local m stable x inside
    exact Set.disjoint_left.mp (effect_apart m old ((same.cuts _ xp).mpr mp)
      ((same.cuts _ xq).mpr mq) ne) xp xq
  have same := (effect_changes m K).agree inside
  exact Set.disjoint_left.mp (separate ((same.cuts _ xp).mpr mp)
    ((same.cuts _ xq).mpr mq) ne) xp xq

structure Restored (K N : Finset Shortcut) (gs : List (MarkerGap S T H)) : Prop where
  exterior : ∀ x, (∀ g ∈ gs, x ∉ g.slab) → Agrees T K N x
  interior : ∀ g ∈ gs, ∀ x ∈ g.slab, Agrees T (effect H g) N x
  active : Active S T N
  apart : Apart T N


theorem restore_gaps (old : Apart T H)
    (ord : gs.Pairwise (fun m n => m.hi.1 ≤ n.lo.1))
    (stable : ∀ m ∈ gs, ∀ x ∈ m.slab, Agrees T H K x)
    (active : Active S T K) (separate : Apart T K) :
    Restored K (gs.foldl effect K) gs := by
  induction gs generalizing K with
  | nil => exact ⟨fun _ _ => .refl,by simp,active,separate⟩
  | cons m ms ih =>
    obtain ⟨early,ord⟩ := List.pairwise_cons.mp ord
    have single := stable m List.mem_cons_self
    obtain ⟨one,two⟩ := effect_step m old single active separate
    have changed := effect_changes m K
    have dis (g) (h : g ∈ ms) (x) (mx : x ∈ m.slab) (gx : x ∈ g.slab) : False :=
      mx.2.not_ge ((early _ h).trans gx.1.le)
    have later := ih ord (fun g h x hit => (stable g (.tail _ h) x hit).trans
       (changed.agree (fun w => dis _ h _ w hit))) one two
    refine ⟨fun x off => (changed.agree (off _ List.mem_cons_self)).trans
           (later.exterior x (fun _ n => off _ (.tail _ n))),?_,later.active,later.apart⟩
    intro g h x hit
    rcases List.mem_cons.mp h with rfl|h
    · exact (effect_local _ single _ hit).trans (later.exterior _ (fun _ n => dis _ n x hit))
    exact later.interior _ h _ hit

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
