module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineRun
public import DCH.Unified.Merger.SpineBack.Owners
import Mathlib.Tactic

/-! The stop cursor after an interval cannot appear inside that interval. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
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



open SpineCore (spine)
variable {outer : Heap} {tab : IncidentTable} {pre_ zs post_ : List SiteData}

theorem sentinel_ne (live : LiveGraph x root base outer tab)
    (seq : spine x = pre_ ++ zs ++ post_) :
    ∀ z ∈ zs, Word.ptr z.addr ≠ sentinel post_ := by
  intro z mz e
  cases post_ with
  | nil => contradiction
  | cons y rest =>
    have nd : ((spine x).map SiteData.addr).Nodup := SpineBack.unique live
    rw [seq,List.map_append,List.map_append,List.map_cons] at nd
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ (List.mem_map_of_mem mz))
      _ List.mem_cons_self (Word.ptr.inj e)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
