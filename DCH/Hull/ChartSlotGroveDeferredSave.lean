module

public import DCH.Hull.ChartSlotGroveDeferredSweep
import Mathlib.Tactic

/-! Save the five controller registers in a single temporary row. The loop uses the same register file as ordinary visible erasure. The temporary row stays outside the mutable primary heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

def saveText : Fragment := ops [.write 3 0 5,.write 3 1 33,.write 3 2 34,.write 3 3 35,
  .write 3 4 36,.assignment (.copy 3 5)]

def save : Descent.Program := .seq 0 (Arena.blankPtr (R:=33) (F:=4) 3) (saveText.code 0)
def saved (s : Machine) : Slot.Row := ![s.reg 5,s.reg 33,s.reg 34,s.reg 35,s.reg 36,.nil]
def suspend (s : Machine) (i : ℕ) : Machine :=
  ⟨Function.update (Function.update s.reg 3 (.ptr i)) 5 (.ptr i),s.heap.insert i (saved s)⟩

theorem save_runs (s : Machine) :
    ∃i,i∉s.heap ∧ save.Runs s (suspend s i) 14 (s.size+1) ∧ (suspend s i).size=s.size+1 := by
  let i := s.heap.keys.sup Nat.succ
  let t : Machine := ⟨Function.update s.reg 3 (.ptr i),s.heap.insert i (fun _ => .nil)⟩
  have off : i∉s.heap.keys := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) h)
  have row : Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 6 => Word.nil) 0 (s.reg 5)) 1 (s.reg 33)) 2 (s.reg 34))
      3 (s.reg 35)) 4 (s.reg 36)=saved s := by
    funext f;fin_cases f <;> rfl
  have ev : saveText.exec t=some (suspend s i) := by
    simp [saveText,ops,Script.exec,Atom.exec,Assignment.eval,t,suspend,Store.put,row]
  have first : (Arena.blankPtr (R:=33) (F:=4) 3).Runs s t 1 (s.size+1) :=
    Arena.blankPtr_runs (R:=33) (F:=4) s 3
  refine ⟨i,fun h => off (Finmap.mem_keys.mpr h),
    (Routine.seq_runs 0 first (saveText.sound 0 ev).1).mono
      (by decide) (max_le le_rfl first.output_size),?_⟩
  have eq : (suspend s i).heap.keys=insert i s.heap.keys := by
    ext a;simp [suspend,Finmap.mem_keys]
  rw [Store.size,eq,Finset.card_insert_of_notMem off];rfl

theorem hold (ok : Descent.Ready s H mate m frame) (flags : Flags d H mate m frame L S)
    (off : i∉s.heap) :
    Descent.Ready (suspend s i) H mate m (frame.insert i (saved s)) ∧
    Flags d H mate m (frame.insert i (saved s)) L S ∧ i∉frame := by
  rw [ok.heap,Finmap.mem_union,not_or] at off
  have dis : m.Disjoint (frame.insert i (saved s)) := by
    intro j hj hit
    rcases Finmap.mem_insert.mp hit with rfl|live
    · exact off.1 hj
    exact ok.dis _ hj live
  refine ⟨⟨?_,dis,ok.packed_,ok.release⟩,?_,off.2⟩
  · rw [Finmap.union_comm_of_disjoint dis,←Finmap.insert_union,
      ←Finmap.union_comm_of_disjoint ok.dis,←ok.heap];rfl
  intro q hq
  obtain ⟨b,a,u,l,v,g,z,rd,ptr,card,away,link,fwd,owner,back,h⟩ := flags q hq
  have keep {j : ℕ} {r : Slot.Row} (read_ : frame.lookup j=some r) :
      (frame.insert i (saved s)).lookup j=some r := by
    rw [Finmap.lookup_insert_of_ne _ (show j≠i from fun eq =>
      off.2 (eq ▸ Finmap.mem_of_lookup_eq_some read_)),read_]
  exact ⟨b,a,u,l,_,g,_,rd,ptr,card,away,link,keep fwd,owner,keep back,h⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
