module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecMeter
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Install
import Mathlib.Tactic

/-! Activate the two temporary bypass tables for a deep edit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

variable {patched : Heap} {jump : Bypasses}


variable {old : Data} {words regs : Fin 32 → Word}

variable (w : Departed root I J K G u b p pkt h g f s t x y a lo hi vs done_ words)

theorem activate : Activated := by
  intro root I J K G u b p pkt h g f s t x y a lo hi vs done_ words w
  obtain ⟨_,_,_,_,_,_,post⟩ := w.ready.inside.slab
  obtain ⟨patched,jump,put,keys,tag,rest,safe,undo⟩ := Cost.install w.ready.inside.layout
    w.ready.model w.ready.inside.call post.near w.ready.inside.pointer w.recorded w.tagged
    w.empty w.ready.guard.unique
  exact ⟨patched,jump,put,keys,tag,rest,safe,undo⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
