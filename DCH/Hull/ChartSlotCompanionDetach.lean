module

public import DCH.Hull.ChartSlotCompanionDensity
import Mathlib.Tactic

/-! The empty extractor carried by a chart join points directly at the lower merger. Before a density rebuild disconnect these links, preserving the ordered public thread and the caller's pivot. -/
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

def stripped (J : Rows 9) : List Cell → Rows 9
  | [] => J
  | c::cs => stripped (setField J c.addr 5 .nil) cs

theorem stripped_keys (J : Rows 9) (X : List Cell) : (stripped J X).keys=J.keys := by
  induction X generalizing J with
  | nil => rfl
  | cons _ _ ih => rw [stripped,ih,set_keys]

theorem stripped_read (live : ∀c∈X,c.addr∈J.keys) (i f) :
    FingerTree.Code.read (stripped J X) i f=
      if i∈X.map Cell.addr ∧ f=5 then some .nil else FingerTree.Code.read J i f := by
  induction X generalizing J with
  | nil => simp [stripped]
  | cons c cs ih =>
    rw [stripped,ih,set_read (live _ List.mem_cons_self)]
    · simp only [List.map_cons,List.mem_cons]
      split_ifs <;> grind
    intro x hx
    rw [set_keys]
    exact live _ (.tail _ hx)

def one : ExtractorMove.Code := ops [.write 10 5 13,.read 10 1 10]
def stop : ExtractorMove.Code := assign (.constant 1 14)
def drain : Routine 16 9 :=
  .repeatWhile (.equal 13 14) 0 (.branch (.equal 10 13) (stop.code 0) (one.code 0))

def drained (m : ExtractorMove.Mem) (xs : List Cell) : ExtractorMove.Mem :=
  ⟨((m.put 10 .nil).put 14 (.scalar 1)).reg,stripped m.heap xs⟩

theorem drain_runs (chain : Merger.Physical.Chain m.heap 1 X) (cur : m.reg 10=head X)
    (zero : m.reg 13=.nil) (flag : m.reg 14=.nil) :
    drain.Runs m (drained m X) (7*X.length+5) m.size := by
  induction X generalizing m with
  | nil =>
    let t := m.put 14 (.scalar 1)
    have done_ : stop.exec m=some t := by
      simp [stop,assign,Script.exec,Atom.exec,Assignment.eval,t]
    have yes : (Comparison.equal 13 14).target m=some true := by
      simp [Comparison.target,zero,flag]
    have hit : (Comparison.equal 10 13).target m=some true := by
      simp [Comparison.target,zero,cur,head]
    have no : (Comparison.equal 13 14).target t=some false := by
      simp [Comparison.target,t,Store.put,Function.update,zero]
    have test := Routine.branch_runs (Q:=one.code 0) hit (stop.sound 0 done_).1
    have last : drain.Runs t t 1 t.size := Routine.while_done no
    have eq : drained m []=t := by
      change m.reg 10=.nil at cur
      simp [drained,t,stripped,Store.put,←cur]
    rw [eq]
    exact (Routine.while_step yes test last).mono le_rfl (by simp [Store.size,t,Store.put])
  | cons c cs ih =>
    obtain ⟨row,lk,_,link,_,rest⟩ := chain
    let n : ExtractorMove.Mem := ⟨(m.put 10 (head cs)).reg,setField m.heap c.addr 5 .nil⟩
    have yes : (Comparison.equal 13 14).target m=some true := by
      simp [Comparison.target,zero,flag]
    have hit : (Comparison.equal 10 13).target m=some false := by
      simp [Comparison.target,zero,cur,head]
    have go : one.exec m=some n := by
      simp [one,ops,Script.exec,Atom.exec,n,setField,cur,head,zero,lk,Function.update,link,Store.put]
    have keep : Merger.Physical.Preserves m.heap n.heap 5 := by
      simpa [n,setField,lk] using Merger.Physical.Preserves.edit lk 5 .nil
    have pass := Routine.branch_runs (P:=stop.code 0) hit (one.sound 0 go).1
    have tail := ih (m:=n) (keep.chain (by decide) (by decide) (by decide) rest)
      (by simp [n,Store.put]) (by simp [n,Store.put,Function.update,zero])
      (by simp [n,Store.put,Function.update,flag])
    have eq : drained m (c::cs)=drained n cs := by simp [drained,n,stripped,Store.put]
    rw [eq]
    exact (Routine.while_step yes pass tail).mono (by simp [show one.cost=4 by rfl];omega) (by simp [Store.size,n,set_keys])

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
