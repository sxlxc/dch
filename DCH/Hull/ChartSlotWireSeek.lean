module

public import DCH.Hull.ChartSlotJoinCost
public import DCH.JoinDelete.ForkPath
import Mathlib.Tactic

/-! At each new join, the parent merger handle selects the source child. The two source cursors only advance. Seek compares the stable point base, never point coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical

abbrev Machine := Store 16 9
abbrev Program := Routine 16 9
abbrev Fragment := Script 16 9
abbrev Vertex := Merger.Physical.Cell
abbrev Path (H : Rows 9) := Merger.Physical.Chain H 1
abbrev cursor := Merger.Physical.head
abbrev word := FingerTree.Code.read

variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

def cursorReg (side : Bool) : Fin 16 := if side then 8 else 1
def searching : Comparison 16 := .equal 7 2
def seekFlag : Fragment := .branch (.equal 4 6) (assign (.constant 1 7)) (assign (.clear 7))
def advance (side : Bool) : Fragment := .seq
  (ops [.read (cursorReg side) 1 (cursorReg side),.read (cursorReg side) 0 6]) seekFlag
def spin (side : Bool) : Program := .repeatWhile searching 0 ((advance side).code 0)

def marker (base target : ℕ) : Word := if base=target then .scalar 1 else .nil
def Headed (s : Machine) (side : Bool) (x y : Vertex) :=
  s.reg (cursorReg side)=.ptr x.addr ∧ s.reg 6=.ptr x.base ∧
  s.reg 4=.ptr y.base ∧ s.reg 2=.nil ∧ s.reg 7=marker x.base y.base

def Kept (side : Bool) (s t : Machine) :=
  ∀i : Fin 16, i≠cursorReg side → i≠6 → i≠7 → t.reg i=s.reg i

theorem seekFlag_exec (s : Machine) (b : ℕ) (a : ℕ)
    (candidate : s.reg 6=.ptr b) (target : s.reg 4=.ptr a) :
    seekFlag.exec s=some (s.put 7 (marker b a)) := by
  by_cases e : b=a <;>
    simp [seekFlag,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,candidate,target,
      marker,e,Ne.symm]

theorem advance_runs (s : Machine) (d : Bool) (y : Vertex)
    (start : Headed s d x y) {z : Vertex} (src : Path s.heap (x::z::X)) :
    ∃t,((advance d).code 0).Runs s t 7 s.size ∧ t.heap=s.heap ∧ Kept d s t ∧ Headed t d z y := by
  obtain ⟨row,hit,_,next,_,v,rd,base,_⟩ := src
  let u := (s.put (cursorReg d) (.ptr z.addr)).put 6 (.ptr z.base)
  let t := u.put 7 (marker z.base y.base)
  have ev : (ops [.read (cursorReg d) 1 (cursorReg d),.read (cursorReg d) 0 6]).exec s=some u := by
    simp [ops,Script.exec,Atom.exec,start.1,hit,next,rd,base,u,Merger.Physical.head,Store.put]
  have target : u.reg 4=.ptr y.base := by cases d <;> exact start.2.2.1
  have run : (advance d).exec s=some t := by
    rw [advance,Script.exec,ev]
    exact seekFlag_exec u z.base y.base rfl target
  refine ⟨t,((advance d).sound 0 run).1,rfl,?_,?_⟩
  · intro i a b c;simp [t,u,Store.put,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]
  · cases d <;> exact ⟨rfl,rfl,target,start.2.2.2.1,rfl⟩

theorem spin_runs (s : Machine) (d : Bool) (y : Vertex)
    (src : Path s.heap (x::X))
    (on_ : Headed s d x y) (mem : y.base∈(x::X).map Merger.Physical.Cell.base) :
    ∃t, ∃skipped : List Vertex, ∃found : Vertex, ∃rest,
      x::X=skipped++found::rest ∧ found.base=y.base ∧
      (spin d).Runs s t (9*skipped.length+1) s.size ∧
      t.heap=s.heap ∧ Kept d s t ∧ Headed t d found y := by
  induction X generalizing x s with
  | nil =>
    have eq : x.base=y.base := by simpa [eq_comm] using mem
    have stop : searching.target s=some false := by
      simp [searching,Comparison.target,on_.2.2.2.1,on_.2.2.2.2,marker,eq]
    exact ⟨s,[],x,[],rfl,eq,Routine.while_done stop,rfl,fun _ _ _ _ => rfl,on_⟩
  | cons z X ih =>
    by_cases eq : x.base=y.base
    · have stop : searching.target s=some false := by
        simp [searching,Comparison.target,on_.2.2.2.1,on_.2.2.2.2,marker,eq]
      exact ⟨s,[],x,z::X,rfl,eq,Routine.while_done stop,rfl,fun _ _ _ _ => rfl,on_⟩
    have go : searching.target s=some true := by
      simp [searching,Comparison.target,on_.2.2.2.1,on_.2.2.2.2,marker,eq]
    have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
    obtain ⟨u,advance_,heap,kept,post⟩ := advance_runs s d y on_ src
    obtain ⟨t,pre,v,R,split_,same,run,heap',later,fin⟩ := ih u (heap.symm ▸ src.tail) post tail
    have full := Routine.while_step (reg:=0) go advance_ run
    have size : u.size=s.size := congrArg (fun h : Rows 9 => h.keys.card) heap
    exact ⟨t,x::pre,v,R,congrArg (List.cons x) split_,same,full.mono
      (by rw [List.length_cons];omega) (by omega),heap'.trans heap,
      fun i a b c => (later i a b c).trans (kept i a b c),fin⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
