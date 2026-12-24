module

public import DCH.Hull.ChartSlotMake
import Mathlib.Tactic

/-! Read a root from the block field of a slot and return the two
ends of the upper chain and its length. The slot and the packed
block may be parts of disjoint heaps in a larger store. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.BridgeCode (Script Atom ops)
open Merger.Physical.SourceSplice (nextAt)
open scoped Classical

def inspect : Text := ops [.read 2 1 3,.read 2 2 4,.read 2 4 6,.read 6 4 7]
def select : Text := .atom (.read 8 2 2)
def openSlot : Program := .seq 0 (select.code 0) (inspect.code 0)

variable {m k : Rows 6} {H : Rows 9} {mate : ℕ → ℕ} {p : Point}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {w : Word}

def first (xs : List Merger.Physical.Cell) := nextAt (xs.map Merger.Physical.Cell.addr) .nil
def last (xs : List Merger.Physical.Cell) := nextAt (xs.map Merger.Physical.Cell.addr).reverse .nil

theorem Root.fields (q : Root d H S w) (packed_ : Packed H m mate) :
    ∃a b,m.lookup q.node=some a ∧ m.lookup (mate q.node)=some b ∧
      a 1=first q.cells ∧ a 2=.scalar q.cells.length ∧ a 4=.ptr (mate q.node) ∧
      b 4=last q.cells := by
  have left := q.thread.forward.1
  have right := q.thread.backward.1
  have num := q.count
  unfold FingerTree.Code.read at left right num
  obtain ⟨v,rd,front⟩ := Option.map_eq_some_iff.mp left
  rw [rd,Option.map_some] at num right
  obtain ⟨⟨a,lookup,lower_⟩,⟨b,hit,upper_⟩⟩ := packed_.at_ _ _ rd
  exact ⟨a,b,lookup,hit,(lower_ 1).trans front,(lower_ 2).trans (Option.some.inj num),
    lower_ 4,(upper_ 4).trans (Option.some.inj right)⟩

def viewed (s : Work) (xs : List Merger.Physical.Cell) (other : ℕ) : Work :=
  (((s.put 3 (first xs)).put 4 (.scalar xs.length)).put 6 (.ptr other)).put 7 (last xs)

theorem inspect_runs (s : Work) (q : Root d H S w) (packed_ : Packed H s.heap mate)
    (ptr : s.reg 2=w) :
    (inspect.code 0).Runs s (viewed s q.cells (mate q.node)) 8 s.size := by
  obtain ⟨a,b,lo,hi,head,num,link,back⟩ := q.fields packed_
  have ev : inspect.exec s=some (viewed s q.cells (mate q.node)) := by
    simp [inspect,ops,Script.exec,Atom.exec,Store.put,ptr,q.handle,lo,hi,head,num,link,back,viewed]
  exact (inspect.sound 0 ev).1

theorem open_runs (s : Work) {slot_ : ℕ} {payload : Slot.Payload}
    (ptr : s.reg 8=.ptr slot_) (here : payload.present s.heap slot_)
    (q : Root d H S payload.block) (packed_ : Packed H s.heap mate) :
    let t := viewed (s.put 2 payload.block) q.cells (mate q.node)
    openSlot.Runs s t 10 s.size ∧ t.heap=s.heap ∧
      t.reg 2=payload.block ∧ t.reg 3=first q.cells ∧ t.reg 4=.scalar q.cells.length ∧
      t.reg 7=last q.cells ∧ t.reg 8=.ptr slot_ := by
  obtain ⟨r,rd,rfl⟩ := here
  have ev : select.exec s=some (s.put 2 (r 2)) := by simp [select,Script.exec,Atom.exec,ptr,rd]
  have call := inspect_runs (s.put 2 (r 2)) q packed_ rfl
  exact ⟨(Routine.seq_runs 0 (select.sound 0 ev).1 call).mono le_rfl
    (max_le le_rfl le_rfl),rfl,rfl,rfl,rfl,rfl,ptr⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
