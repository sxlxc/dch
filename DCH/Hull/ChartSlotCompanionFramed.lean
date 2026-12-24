module

public import DCH.Hull.ChartSlotCompanionDepth
import Mathlib.Tactic

/-! Reduce the full extractor rebuild site on a represented chart to just the recursive calls on the retained child. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
abbrev Tree := TraversalState Paper.Cache
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

/-- The outer thread and caller data must stay in place during the recursive moves. -/
structure Framed (rep : Rows 9 → Tree → Prop) (m : ExtractorMove.Mem) (pivot : Cell)
    (send : Bool) (ps : List Point) (h : Rows 9) (b : Tree) : Prop where
  resident : rep h b
  smaller : b.store⊆S∪T
  header : Paper.Refresh.ChildHeader root child leaf q.fork.upper h b.store
  result : ∃left,Thread h child left ∧ JoinVisibility.HullList d h b.store left ∧
    Thread h root q.fork.upper ∧ (∀c∈q.fork.upper,c.base=d.base c.point) ∧
      ∀c∈q.fork.upper,FingerTree.Code.read h c.addr 2=some (.ptr root)
  returns : SavedParent h root leaf q.fork.upper.length pivot.addr (m.reg 0) q.fork.upper
  pending : ∀low,(∀c∈q.fork.upper,ExtractorInstall.Lower h c (low c)) →
    Detached d h pivot.point pivot.addr ∧ pivot.addr≠root ∧ pivot.addr≠leaf ∧
      (send=true → ExtractorInstall.HeldPacket d h root leaf q.fork.upper low ps (m.reg 0))

structure Entered (rep : Rows 9 → Tree → Prop) (m : ExtractorMove.Mem) (pivot : Cell)
    (send : Bool) (ps : List Point) (a : Tree) : Prop where
  extends_ : Extends K m.heap
  index : Grove.Prepare.Operand.Index.Indexed q
  owners_ : Owners H d leaf (S∪T)
  counted : Counted H l
  pointer : m.reg 2=.ptr pivot.addr
  arg : m.reg 12=.ptr root
  live_ : (S∪T).Nonempty
  points : a.store=S∪T
  detached : Detached d m.heap pivot.point pivot.addr
  absent : pivot.point∉S∪T
  report : send=true → Separate d K m.heap ps (m.reg 0)
  resident : rep (q.kept m) a

theorem initial (entry : q.Entered rep m pivot send ps a) :
    q.Framed rep m pivot send ps (q.kept m) a := by
  obtain ⟨det,head_,owner⟩ := q.detached_kept entry.extends_ entry.index entry.detached entry.absent
  refine ⟨entry.resident,entry.points.subset,?_,?_,
    q.kept_saved entry.extends_ entry.owners_ entry.pointer,?_⟩
  · rw [entry.points]
    exact q.kept_depth entry.extends_ entry.owners_ entry.counted entry.index
  · rw [entry.points]
    exact q.kept_results entry.extends_ entry.owners_ entry.counted
  intro low below
  exact ⟨det,head_,owner,fun e => q.packet_kept entry.extends_ entry.index (entry.report e) below⟩

def extra (S : Finset Point) := 12*S.card+3

def Recurse (rep : Rows 9 → Tree → Prop) (m : ExtractorMove.Mem) (pivot : Cell)
    (send : Bool) (ps : List Point) (Q : Routine 16 9) (step : PhysicalStep Paper.Cache)
    (live : Point → Bool) (budget : ℕ) :=
  ExtractorMove.FullChild Q step (q.Framed rep m pivot send ps) live ForkPath.clock 24
    (m.size+budget) child leaf ∅ q.fork.upper


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
