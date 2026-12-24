module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePlace
import Mathlib.Tactic

/-! Outcome for a whole gap, including an empty one. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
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


structure Processed (x : Data) (h : Heap) (root : ℕ) (d : Bool) (us : List Loc)
    (dst : Data) (g : Heap) (t : Mem) (gone : List Cut) : Prop where
  state : State dst root g
  links : ∀ b, Links g root b (dst.cuts b)
  compressed : Compressed dst g t.heap
  trace : (us = [] ∧ gone = [] ∧ dst = x ∧ g = h) ∨
    ∃ cs k m, Stripped x h root d us gone cs k m ∧
      Installed (cleared x d cs us) dst (cleaned k us) g root d us t

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
