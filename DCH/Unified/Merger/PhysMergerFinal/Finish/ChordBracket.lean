module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordGeometry
import Mathlib.Tactic

/-! Splicing one fresh chord preserves the lane point sequence. Its
complete mark run is precisely the open interval of the two live tips. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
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

variable {pre tail : List Loc}

def recolor (i : ℕ) (v : Loc) := {v with shortcut := some i}

def span (pre : List Loc) (l : Loc) (vs : List Loc) (r : Loc) (tail : List Loc) :=
  (pre ++ [l]) ++ vs ++ (r :: tail)

def ordered (lane : List Loc) :=
  ∀ᶠ τ in levels, lane.Pairwise (fun x y => (x.eval τ).1 < (y.eval τ).1)

theorem preserves (i : ℕ) (a : ordered (span pre l vs r tail)) :
    ordered (span pre l (vs.map (recolor i)) r tail) := by
  filter_upwards [a] with τ ord
  have src : ((span pre l vs r tail).map Loc.point).Pairwise
      (fun x y => (x.eval τ).1 < (y.eval τ).1) := List.pairwise_map.mpr ord
  have eq : (span pre l (vs.map (recolor i)) r tail).map Loc.point =
      (span pre l vs r tail).map Loc.point := by
    simp [span,List.map_map,recolor,Function.comp_def]
  rw [←eq] at src
  have new := List.pairwise_map.mp src
  exact new

theorem points (i : ℕ) :
    (span pre l (vs.map (recolor i)) r tail).map Loc.point =
      (span pre l vs r tail).map Loc.point := by
  simp [span,List.map_map,recolor,Function.comp_def]

theorem marked {τ : Params} (ord : (span pre l (vs.map (recolor i)) r tail).Pairwise
      (fun x y => (x.eval τ).1 < (y.eval τ).1))
    (off : ∀ v ∈ span pre l vs r tail, v.shortcut ≠ some i)
    (mv : v ∈ span pre l (vs.map (recolor i)) r tail) :
    v.shortcut = some i ↔ (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (r.eval τ).1 := by
  rw [span,List.pairwise_append,List.pairwise_append] at ord
  rcases List.mem_append.mp mv with yes|yes
  · rcases List.mem_append.mp yes with yes|yes
    · have small : (v.eval τ).1 ≤ (l.eval τ).1 := by
        rcases List.mem_append.mp yes with x|x
        · exact ((List.pairwise_append.mp ord.1.1).2.2 v x l List.mem_cons_self).le
        rw [List.mem_singleton.mp x]
      exact iff_of_false (off _ (by simp [span] at yes ⊢;tauto)) (fun n => small.not_gt n.1)
    have mid : v.shortcut = some i := by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp yes
      rfl
    exact iff_of_true mid ⟨ord.1.2.2 l (by simp) v yes,
      ord.2.2 v (List.mem_append_right _ yes) r List.mem_cons_self⟩
  have big : (r.eval τ).1 ≤ (v.eval τ).1 := by
    rcases List.mem_cons.mp yes with rfl|n
    · exact le_rfl
    exact ((List.pairwise_cons.mp ord.2.1).1 _ n).le
  exact iff_of_false (off _ (List.mem_append_right _ yes)) (fun n => big.not_gt n.2)

theorem Block.bracket (a : Block g c l r top) (ord : ordered (span pre l vs r tail))
    (off : ∀ v ∈ span pre l vs r tail, v.shortcut ≠ some c.addr) (nonempty : vs ≠ []) :
    Bracket (span pre l (vs.map (recolor c.addr)) r tail) c l r := by
  refine ⟨by simp [span],by simp [span],off _ (by simp [span]),off _ (by simp [span]),
    fun _ => (congrArg Loc.point a.left).symm,fun _ => (congrArg Loc.point a.right).symm,?_,?_⟩
  · obtain ⟨v,mv⟩ := List.exists_mem_of_ne_nil vs nonempty
    exact ⟨recolor c.addr v,List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem mv)),rfl⟩
  filter_upwards [preserves c.addr ord] with τ order
  exact ⟨order,fun _ m => marked order off m⟩

def LocChange (v w : Loc) := ∃ slot, w = {v with shortcut := slot}

theorem relabel (i : ℕ) :
    List.Forall₂ LocChange (span pre l vs r tail) (span pre l (vs.map (recolor i)) r tail) := by
  have same (xs : List Loc) : List.Forall₂ LocChange xs xs := by
    induction xs with
    | nil => exact .nil
    | cons v vs ih => exact .cons ⟨v.shortcut,rfl⟩ ih
  have changes : List.Forall₂ LocChange vs (vs.map (recolor i)) := by
    induction vs with
    | nil => exact .nil
    | cons v vs ih => exact .cons ⟨some i,rfl⟩ ih
  have append {xs ys zs ws : List Loc} (a : List.Forall₂ LocChange xs ys)
      (b : List.Forall₂ LocChange zs ws) : List.Forall₂ LocChange (xs ++ zs) (ys ++ ws) := by
    induction a with
    | nil => exact b
    | cons x _ ih => exact .cons x ih
  exact append (append (same _) changes) (same _)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
