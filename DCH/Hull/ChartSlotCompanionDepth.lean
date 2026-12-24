module

public import DCH.Hull.ChartSlotCompanionPacket
public import DCH.JoinDelete.ExtractorDensity
import Mathlib.Tactic

/-! Preserve the two child addresses and lower count through extraction. The lower directory cannot equal any coordinate base in the caller. -/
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


theorem kept_depth (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))
    (count : Counted H l) (index : Grove.Prepare.Operand.Index.Indexed q) :
    Paper.Refresh.ChildHeader root child leaf q.fork.upper (q.kept m) (S∪T) := by
  obtain ⟨low,hull⟩ := q.kept_lower ext own count
  have sep := q.fork.ownsNodes.1
  simp at sep
  refine ⟨?_,?_,?_,Ne.symm sep.1.1,sep.2,?_⟩
  · rw [q.kept_read ext q.parent_off]
    simp [FingerTree.Code.read,ext _ _ q.parent.data,JoinLevel.header,Function.update]
  · rw [q.kept_read ext q.parent_off]
    simp [FingerTree.Code.read,ext _ _ q.parent.data,JoinLevel.header,Function.update]
  · have len := congrArg List.length hull.points
    rw [List.length_map] at len
    simp [FingerTree.Code.read,low.data,JoinLevel.header,Function.update,len]
  intro c hc eq
  have target : FingerTree.Code.read (q.kept m) child 0=some (.ptr q.fork.childDir) :=
    Option.map_eq_some_iff.mpr ⟨_,low.data,rfl⟩
  have zero := index.lower_zero q.fork.childDir List.mem_cons_self
  rw [Word.ptr.inj (Option.some.inj (target.symm.trans eq))] at zero
  obtain ⟨r,rd,x,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload q.parent.level.cells hc).2
  simp [Wire.word,FingerTree.Code.read,rd,x] at zero

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
