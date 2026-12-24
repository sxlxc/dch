module

public import DCH.Hull.ChartSlotSoloSeek
import Mathlib.Tactic

/-! A complete native Replace for a visible singleton child on either side. The sibling may contain arbitrarily many vertices. The program inspects no interior portion of the sibling beyond the reported interval. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

variable {slot : ℕ}

def replace (right : Bool) : Code := .seq 0 ((seek right).code 0) (publish right)

theorem seek_runs (ok : Neighbors q s.heap node slot stop w v)
    (arg : s.reg 2=.ptr slot) (parent : s.reg 3=.ptr node) (dir : s.reg 9=.ptr q.dir) :
    ∃t, ((seek q.right).code 0).Runs s t 32 s.size ∧ t.heap=s.heap ∧
      Ports t node v w stop ∧ t.reg 9=.ptr q.dir ∧ t.reg 0=.nil ∧
      ∀i : Fin 16,i∈[1,2,3,9,10] → t.reg i=s.reg i := by
  let a := (s.put 0 .nil).put 4 .nil
  let b := a.put 7 stop
  let c := (b.put 6 w).put 5 v
  let t := c.put 8 (bit w stop)
  have init : (ops [.assignment (.clear 0),.assignment (.clear 4)]).exec s=some a := rfl
  have left := previous_exec (s:=a) ok arg rfl
  have right := guards_exec (s:=b) ok arg rfl parent dir
  have ev : (seek q.right).exec s=some t := by
    rw [seek,Script.exec,init,Option.bind_some,Script.exec,left,Option.bind_some,Script.exec,
      right,Option.bind_some,test_exec]
    rfl
  refine ⟨t,((seek q.right).sound 0 ev).1,rfl,
    ⟨parent,rfl,rfl,rfl,rfl,rfl⟩,dir,rfl,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem replace_runs (old : q.Ready s.heap) (entry : Entry q d s.heap node slot)
    (arg : s.reg 2=.ptr slot) (parent : s.reg 3=.ptr node) (dir : s.reg 9=.ptr q.dir) :
    let L := q.input.report (q.input.replace q.right q.p [])
    ∃t, (replace q.right).Runs s t (35*L.length+41) (s.size+L.length) ∧
      Returned q d s.heap t.heap node (t.reg 0) ∧
      ∀i : Fin 16,i∈[1,2,3,9,10] → t.reg i=s.reg i := by
  obtain ⟨stop,tail,X,Y,gates,window,order,attached⟩ := Entry.opened old entry
  obtain ⟨u,init,heap,ports,root,head,hold⟩ := seek_runs gates arg parent dir
  obtain ⟨t,go,save,result⟩ := publish_runs (s:=u) (q:=q) (heap.symm ▸ old)
    (heap.symm ▸ window) order (heap.symm ▸ attached) ports root head
  have run := Routine.seq_runs 0 init go
  have size := init.output_size
  dsimp only
  rw [q.replacement,q.report]
  refine ⟨t,run.mono (by omega) (by omega),heap ▸ result,?_⟩
  intro i hi
  refine (save i ?_).trans (hold i hi)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
  tauto

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
