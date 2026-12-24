module

public import DCH.Hull.ChartSlotSoloTopInterval
import Mathlib.Tactic

/-! The actual return edge selects the upper merger and the pointer to the private occurrence. The measured code presents two exact packets to the caller. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical.SourceSplice (ptr headAddr lastAddr)
variable {old child slot shell : ℕ}

structure Open (s : Machine) (slot node shell dir l : ℕ) : Prop where
  pivot : s.reg 2=.ptr slot
  parent : s.reg 3=.ptr node
  source : s.reg 5=.ptr shell
  directory : s.reg 9=.ptr dir
  header : s.reg 10=.ptr l

def loaded (s : Machine) (stop : Word) (slot node dir l h shell : ℕ) :=
  let a := ((s.put 7 stop).put 2 (.ptr slot)).put 3 (.ptr node)
  let b := ((a.put 9 (.ptr dir)).put 10 (.ptr l)).put 5 (.ptr h)
  ((b.put 5 (.ptr shell)).put 1 .nil).put 4 .nil

theorem load_exec (src : Interval s.heap old child pre post xs)
    (site : Site s.heap old node slot dir l shell) (arg : s.reg 2=.ptr old) :
    ∃h,load.exec s=some (loaded s (ptr (lastAddr pre)) slot node dir l h shell) := by
  obtain ⟨h,locate_,owner⟩ := site.handle
  obtain ⟨r,lk₁,prev⟩ := FingerTree.Code.fetch src.before
  have next : r 4=.ptr slot := by simpa [FingerTree.Code.read,lk₁] using site.route
  obtain ⟨y,lk₂,level⟩ := FingerTree.Code.fetch site.level
  have loc : y 3=.ptr h := by simpa [FingerTree.Code.read,lk₂] using locate_
  obtain ⟨_,lk₃,top⟩ := FingerTree.Code.fetch site.directory
  obtain ⟨_,lk₄,left⟩ := FingerTree.Code.fetch site.entry
  obtain ⟨_,lk₅,field⟩ := FingerTree.Code.fetch owner
  exact ⟨h,by simp [load,ops,Script.exec,Atom.exec,Assignment.eval,loaded,Store.put,arg,
    lk₁,prev,next,lk₂,level,loc,lk₃,top,lk₄,left,lk₅,field]⟩

theorem seek_runs (src : Interval s.heap old child pre post xs)
    (site : Site s.heap old node slot dir l shell)
    (arg : s.reg 2=.ptr old) (right : s.reg 1=ptr (headAddr post)) (head_ : s.reg 4=.ptr child) :
    ∃t,(seek.code 0).Runs s t 27 s.size ∧ t.heap=s.heap ∧
      Ports t node dir (start xs.reverse (ptr (lastAddr pre))) (ptr (lastAddr pre)) ∧
      Open t slot node shell dir l ∧ t.reg 0=.nil ∧ t.reg 1=.nil := by
  let a := s.put 0 .nil
  let v := start xs.reverse (ptr (lastAddr pre))
  let b := a.put 6 v
  obtain ⟨h,loaded_⟩ := load_exec (s:=b) src site arg
  let k := loaded b (ptr (lastAddr pre)) slot node dir l h shell
  have init : (assign (.clear 0)).exec s=some a := rfl
  have seek_ : seek.exec s=some (k.put 8 (bit v (ptr (lastAddr pre)))) := by
    rw [seek,Script.exec,init,Option.bind_some,Script.exec,last_exec (s:=a) src right rfl head_,
      Option.bind_some,Script.exec,loaded_,Option.bind_some,test_exec]
    rfl
  exact ⟨_,((seek.sound 0 seek_).1).mono (by decide) le_rfl,rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem issue_runs (src : Interval s.heap old child pre post xs)
    (site : Site s.heap old node slot dir l shell)
    (arg : s.reg 2=.ptr old) (right : s.reg 1=ptr (headAddr post)) (head_ : s.reg 4=.ptr child) :
    ∃t zs,issue.Runs s t (54*xs.length+29) (s.size+3*xs.length) ∧
      Prepared s.heap t.heap node dir zs ∧ zs.map Promotion.child=xs ∧
      t.reg 0=head (above zs) ∧ t.reg 1=head (aside zs) ∧ Open t slot node shell dir l := by
  obtain ⟨u,init,heap,ports,pivot,active,sources⟩ := seek_runs src site arg right head_
  obtain ⟨t,go,saved,zs,out,same,front,top⟩ :=
    walk_runs src.valid ports (zs:=[]) (by rw [heap];exact nil ..) active sources
  have all_ := Routine.seq_runs 0 init go
  have cap := init.output_size
  rw [List.length_reverse] at all_
  rw [List.reverse_reverse,List.map_nil,List.append_nil] at same
  exact ⟨t,zs,all_.mono (by omega) (by omega),out,same,front,top,
    (saved 2 (by decide)).trans pivot.pivot,(saved 3 (by decide)).trans pivot.parent,
    (saved 5 (by decide)).trans pivot.source,(saved 9 (by decide)).trans pivot.directory,
    (saved 10 (by decide)).trans pivot.header⟩

theorem growing_issue : RecordFields.Growing issue :=
  (RecordFields.script_effect true _ _).seq growing _

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
