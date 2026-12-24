module

public import DCH.Hull.ChartSlotPeelBindLoop
import Mathlib.Tactic

/-! Reopen the promoted list as a counted primary leaf with a fresh owner. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
namespace Bind

open JoinLevel (allocated alloc alloc_runs)

def initLeaf : Script 16 9 := ops [.read 12 1 0,.read 12 8 1,.read 12 5 2,
  .write 13 1 0,.write 13 8 1,.write 13 2 2,.assignment (.copy 13 12),.assignment (.clear 3)]

def start : Script 16 9 := .seq initLeaf Tape.guard_
def program : Routine 16 9 := .seq 0 alloc (.seq 0 (start.code 0) loop)
theorem grows : Growing program :=
  Lift.checked_alloc.seq ((script_effect true _ _).seq growing _) _

def header (Y : List Cell) :=
  Function.update (Function.update (Function.update JoinLevel.blank 1 (head Y)) 8
    (nextAt (Y.map Cell.addr).reverse .nil)) 2 (.scalar Y.length)

def started (a : ExtractorMove.Mem) (Y : List Cell) : ExtractorMove.Mem :=
  ⟨Function.update (Function.update (Function.update (Function.update (Function.update
    (allocated a).reg 0 (head Y)) 1 (nextAt (Y.map Cell.addr).reverse .nil))
      2 (.scalar Y.length)) 12 (.ptr (JoinLevel.rootOf a.heap))) 3 .nil,
    a.heap.insert (JoinLevel.rootOf a.heap) (header Y)⟩

theorem init_exec (book : Seal.Book a.heap leaf Y) (arg : a.reg 12=.ptr leaf) :
    initLeaf.exec (allocated a)=some (started a Y) := by
  obtain ⟨r,rd,pos⟩ := Option.map_eq_some_iff.mp (Wire.thread_head book.thread)
  change r 1=head Y at pos
  have back : r 8=nextAt (Y.map Cell.addr).reverse .nil := by
    simpa [FingerTree.Code.read,rd] using book.thread.backward.1

  have count : r 5=.scalar Y.length := by simpa [FingerTree.Code.read,rd] using book.count
  have ne : leaf≠JoinLevel.rootOf a.heap := by
    intro h;exact Tape.free _ (h ▸ Finmap.mem_of_lookup_eq_some rd)
  have old : (allocated a).heap.lookup leaf=some r :=
    (Finmap.lookup_insert_of_ne _ ne).trans rd
  simp [allocated] at old
  simp [initLeaf,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,allocated,
    old,started,arg,pos,back,count,header,Finmap.insert_insert]

theorem stage (book : Seal.Book a.heap leaf Y) :
    let b := started a Y
    let owner := JoinLevel.rootOf a.heap
    Extends a.heap b.heap ∧ b.size=a.size+1 ∧
    Thread b.heap owner Y ∧ FingerTree.Code.read b.heap owner 2=some (.scalar Y.length) ∧
    FingerTree.Code.read b.heap owner 0=some .nil := by
  let owner := JoinLevel.rootOf a.heap
  have ext : Extends a.heap (started a Y).heap := by
    intro i v rd
    have off : i≠owner := by
      intro h;exact Tape.free _ (h ▸ Finmap.mem_of_lookup_eq_some rd)
    exact (Finmap.lookup_insert_of_ne _ off).trans rd
  have same (i) (hi : i∈Y.map Cell.addr) (f : Fin 9) :
      FingerTree.Code.read (started a Y).heap i f=FingerTree.Code.read a.heap i f := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (book.thread.cells.live i hi)
    simp [FingerTree.Code.read,ext _ _ rd,rd]

  refine ⟨ext,?_,⟨⟨?_,book.thread.forward.2.copy (fun i hi => same _ hi 1)⟩,
    ⟨?_,book.thread.backward.2.copy (fun i hi => same _ (List.mem_reverse.mp hi) 8)⟩,
    List.nodup_cons.mpr ⟨fun hit => Tape.free _ (book.thread.cells.live _ hit),
      book.thread.cells.nodup⟩,
    ext.chain book.thread.cells⟩,?_,?_⟩
  · simp [started,Store.size,FingerTree.Code.insertKeys,Finset.card_insert_of_notMem (Tape.free a.heap)]
  all_goals simp [started,FingerTree.Code.read,header,JoinLevel.blank,Tape.turns]

end Bind

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
