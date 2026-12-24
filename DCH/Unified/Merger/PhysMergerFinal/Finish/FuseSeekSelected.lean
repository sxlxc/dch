module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekAnswer
import Mathlib.Tactic

/-! Identification of the physical candidate list with the exact open strip. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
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


variable {ll rr : Option Loc}

theorem selected (a : Answer true τ T H gap.lo.1 xs ll)
    (b : Answer false τ T H gap.hi.1 xs rr) (cs : Comparisons τ xs)
    (strip : Strip gap τ xs pre vs tail) : selection ll rr xs = vs := by
  unfold selection
  rw [strip.span,List.filter_append,List.filter_append]
  have west : pre.filter (fun v => decide (pastLeft ll v ∧ upto rr v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mv seen
    exact ((included_iff a b cs (v:=v) (by simp [strip.span,mv])).mp
      (of_decide_eq_true seen)).1 (strip.left _ mv)
  have east : tail.filter (fun v => decide (pastLeft ll v ∧ upto rr v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mv seen
    exact ((included_iff a b cs (v:=v) (by simp [strip.span,mv])).mp
      (of_decide_eq_true seen)).2 (strip.right _ mv)
  rw [west,east,List.nil_append,List.append_nil]
  exact List.filter_eq_self.mpr fun v mv => decide_eq_true
    ((included_iff a b cs (v:=v) (by simp [strip.span,mv])).mpr (strip.center _ mv))


end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
