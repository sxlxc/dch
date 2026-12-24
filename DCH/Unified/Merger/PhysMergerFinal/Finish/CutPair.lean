module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutLoad
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.PrepareBoth
import Mathlib.Tactic

/-! The preparation pair needed by the staged suffix. All register
values are determined before the two allocations are performed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

structure Pair (west : low_.Input) (east : high_.Input) (m : Mem) where
  l : Preparation 6 false m
  r : Preparation 7 true ⟨m.reg,l.output.heap⟩
  left : Choice.Fits west l
  right : Choice.Fits east r

variable {west : low_.Input} {east : high_.Input} {m : Mem}

theorem pair (west : low_.Input) (east : high_.Input)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (both : low_.Stored m.heap ∧ high_.Stored m.heap)
    (exposed : Exposed job false low_.vs ∧ Exposed job true high_.vs)
    (readL : west.read m.heap)
    (readR : ∀ l : Preparation 6 false m, Choice.Fits west l → east.read l.output.heap) :
    Nonempty (Pair west east m) := by
  have legal := edit.pivot.2.2.2
  obtain ⟨l,first⟩ := Choice.Stored.load (m:=m) west (view_ext actual edit _) legal both.1 exposed.1 readL
  have view := both.2.after_left actual edit first
  obtain ⟨r,last⟩ := Choice.Stored.load (m:=⟨m.reg,l.output.heap⟩)
    east (view_ext actual edit _) legal view exposed.2 (readR l first)
  exact ⟨l,r,first,last⟩

theorem pair_blank (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (both : low_.Stored m.heap ∧ high_.Stored m.heap)
    (exposed : Exposed job false low_.vs ∧ Exposed job true high_.vs) :
    Nonempty (Pair low_.blank high_.blank m) :=
  pair _ _ actual edit both exposed (low_.blank_read _) (fun _ _ => high_.blank_read _)

theorem Pair.banks (a : Pair west east m) :
    a.l.work = west.work m.heap ∧ a.r.work.reg = (east.work m.heap).reg :=
  ⟨a.left.bank,by have e := congrArg Store.reg a.right.bank; exact e⟩

theorem Pair.cost (a : Pair west east m) :
    scrubWork low_ high_ + prepWork a.l a.r =
      scratchCost west.window + scratchCost east.window +
        12*(low_.cs.length+high_.cs.length) + 107 := by
  unfold scrubWork prepWork Preparation.cost prepCost
  rw [a.left.window,a.right.window,a.left.retired,a.right.retired]
  omega

theorem Pair.read_at_end (a : Pair west east m) {X : Finset ℕ}
    (live : X ⊆ m.heap.keys) (away : Disjoint X a.l.writeRows) (off : Disjoint X a.r.writeRows) :
    Agrees m.heap a.r.output.heap X := by
  have one := a.l.agrees live away
  have mid : X ⊆ a.l.output.heap.keys := fun _ mem =>
    Finmap.mem_keys.mpr (one.mem mem (Finmap.mem_keys.mp (live mem)))
  exact fun i mi => (a.r.agrees mid off i mi).trans (one i mi)

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
