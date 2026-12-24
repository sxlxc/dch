module

public import DCH.Hull.ChartSlotCompanionStage
import Mathlib.Tactic

/-! Recover the precise cache expected by the reclamation procedure, with the checked physical register contents. -/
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

theorem staged_counts (ext : Extends K m.heap) : Counts (q.staged m).heap root child leaf (S∪T) ∅ := by
  obtain ⟨a,b,c,e,f⟩ := q.counts ext
  constructor <;> simp [q.staged_read ext,a,b,c,e,f]

theorem staged_header (ext : Extends K m.heap) :
    FingerTree.Code.read (q.staged m).heap root 1=some (head q.fork.upper) ∧
    FingerTree.Code.read (q.staged m).heap root 0=some (.ptr q.fork.topDir) := by
  constructor <;> rw [q.staged_read ext] <;>
    simp [FingerTree.Code.read,ext _ _ q.parent.data,JoinLevel.header,Function.update]

def start_ (m : ExtractorMove.Mem) := loaded (q.staged m) child leaf (S∪T) ∅
def armed_ (m : ExtractorMove.Mem) :=
  armed (q.start_ m) root child leaf q.fork.topDir q.fork.upper

theorem armed_read (ext : Extends K m.heap) (i f) :
    FingerTree.Code.read (q.armed_ m).heap i f=
      if i=root ∧ f=6 then some (m.reg 0)
      else if i∈q.fork.upper.map Cell.addr ∧ f=5 then some .nil
      else if i=root ∧ f=7 then some (m.reg 2) else FingerTree.Code.read m.heap i f := by
  have live : root∈(q.start_ m).heap.keys := by
    simp only [start_,loaded,Store.put,staged,drained,saved,stripped_keys,set_keys]
    exact Finmap.mem_of_lookup_eq_some (ext _ _ q.parent.data)
  unfold armed_ armed
  dsimp only
  rw [set_read live]
  rw [show (q.start_ m).heap=(q.staged m).heap from rfl,q.staged_read ext]
  rfl

theorem armed_cache (ext : Extends K m.heap) :
    let x := q.fork.upperCache
    Merger.Physical.SharedHandle.Creation.Ready
      ⟨(Store.base (K:=6) (q.armed_ m)).reg,(q.armed_ m).heap⟩ (inputsAt false (S∪T) ∅)
        q.fork.topDir x.l x.r x.a x.b x.entries := by
  have same (i) (mem : i∈K.keys) (f : Fin 9) (n : f≠5) (a : f≠6) (b : f≠7) :
      Wire.word (q.armed_ m).heap i f=Wire.word K i f := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
    rw [Wire.word,q.armed_read ext]
    simp [n,a,b,FingerTree.Code.read,ext _ _ rd,rd]
  have carried := ready_read q.upper_ready (K:=(q.armed_ m).heap)
    (fun i hi => same i (q.upper_live hi)) (fun c hc f alt => by
      obtain ⟨r,rd,_,_⟩ :=
        (Merger.Physical.SharedHandle.Retained.payload_old q.upper_ready hc).2
      exact same c.base (Finmap.mem_of_lookup_eq_some rd) f (by omega) (by omega) (by omega))
  exact ⟨carried.legal,⟨rfl,carried.roots.leftHeader,carried.roots.rightHeader,
    carried.roots.leftSource,carried.roots.rightSource⟩,carried.directory,carried.left,carried.right,
    carried.shells,carried.handles,carried.points,carried.side,carried.refs,carried.reserved,
    carried.separate,carried.privateHeaders⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
