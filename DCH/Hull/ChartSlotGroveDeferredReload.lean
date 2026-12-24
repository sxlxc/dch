module

public import DCH.Hull.ChartSlotGroveDeferredSave
import Mathlib.Tactic

/-! Restore the caller and release the temporary save area before publishing the response. -/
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

def loadText : Fragment := ops [.assignment (.copy 5 3),.read 3 1 33,.read 3 2 34,.read 3 3 35,
  .read 3 4 36,.read 3 0 5]
def restore : Descent.Program := .seq 0 (loadText.code 0) (Arena.freePtr (R:=33) (F:=4) 3)
def reload (s t : Machine) :=
  (((((t.put 3 (t.reg 5)).put 33 (s.reg 33)).put 34 (s.reg 34)).put 35 (s.reg 35)).put
    36 (s.reg 36)).put 5 (s.reg 5)

theorem restore_runs (off : i∉frame) (safe : Safe (suspend s i) t)
    (ok : Descent.Ready t H mate m (frame.insert i (saved s)))
    (win : Window d p S node (Upward.output t H)) (zero : t.reg 8=.nil) :
    ∃u,restore.Runs t u 14 t.size ∧ Descent.Ready u H mate m frame ∧
      Hands s u ∧ Window d p S node (Upward.output u H) ∧ u.reg 8=.nil := by
  have ptr : t.reg 5=.ptr i := safe _ (by decide)
  have rd : t.heap.lookup i=some (saved s) := frame_read ok (Finmap.lookup_insert ..)
  have ev : loadText.exec t=some (reload s t) := by
    simp [loadText,reload,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,rd,saved]
  have cmd := Arena.freePtr_runs (R:=33) (F:=4) (reload s t) 3 ptr (Finmap.mem_of_lookup_eq_some rd)
  have dis : m.Disjoint frame := fun j hj h => ok.dis _ hj (Finmap.mem_insert.mpr (.inr h))
  have notMem : i∉m ∪ frame := fun h =>
    (Finmap.mem_union.mp h).elim (fun a => ok.dis _ a (Finmap.mem_insert.mpr (.inl rfl))) off
  have out : t.heap.erase i=m ∪ frame := by
    rw [ok.heap,Finmap.union_comm_of_disjoint ok.dis,←Finmap.insert_union,
      ←Finmap.union_comm_of_disjoint dis]
    apply Finmap.ext_lookup
    intro j
    by_cases eq : j=i
    · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr notMem]
    rw [Finmap.lookup_erase_ne eq,Finmap.lookup_insert_of_ne _ eq]
  refine ⟨_,(Routine.seq_runs 0 (loadText.sound 0 ev).1 cmd).mono (by decide)
    (max_le le_rfl le_rfl),⟨out,dis,ok.packed_,ok.release⟩,?_,⟨win.header,win.stored⟩,zero⟩
  intro j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact safe 10 (by decide)
  · exact safe 12 (by decide)
  · exact safe 13 (by decide)
  · exact safe 14 (by decide)
  all_goals rfl

def guardedSweep : Descent.Program := .seq 0 save (.seq 0 sweep restore)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
