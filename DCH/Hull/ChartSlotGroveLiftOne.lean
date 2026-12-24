module

public import DCH.Hull.ChartSlotGroveLinked
public import DCH.Hull.ChartSlotGrovePreserved
public import DCH.Hull.ChartSlotGroveAscend
import Mathlib.Tactic

/-! Branch on the saved parent pointer and pass the interval to both parent calls. Space is measured at the end of this allocation-only step. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

theorem resume (run : Prepare.ReturnLinks.Repaired v w src dst bad)
    (path : Stack hs ranks d p src.heap K node x .nil S H v.root v.x w v.lines n) :
    Returning hs ranks d p K node x S n v.lines dst := by
  refine ⟨H,v.root,v.x,?_,run.window⟩
  rw [run.parent]
  refine path.renew (fun i live off => run.frame i live fun hit => off (v.pair.owned_live i hit)) ?_
  intro c ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,step_,_,_,_,fr,_⟩ := run.records
  exact Merger.Physical.SharedHandle.base_copy (step_.coords ok)
    fun f hf => fr.2.2 _ _ (by omega) (by omega)

def flag : Script 16 9 :=
  .seq (assign (.clear 6))
    (.branch (.equal 8 6) (assign (.constant 1 7)) (assign (.clear 7)))

def live : Comparison 16 := .equal 6 7

def climb : Routine 16 9 := .seq 0 ReplyCopy.relay Prepare.ReturnLinks.run
def advance : Routine 16 9 := .seq 0 climb (flag.code 0)
def loop : Routine 16 9 := .repeatWhile live 0 advance
def finish : Routine 16 9 := .seq 0 (flag.code 0) loop

theorem growing : Growing finish := by
  have program : Growing ReplyCopy.program :=
    (script_effect true _ _).seq (Lift.checked_packet.bank 6) _
  have relay : Growing ReplyCopy.relay := program.seq (script_effect true _ _) _
  have up : Growing climb := relay.seq Prepare.ReturnLinks.run_growing _
  have act : Growing advance := up.seq (script_effect true _ _) _
  exact (script_effect true _ _).seq (act.loop _ _) _

def checked (src : ExtractorMove.Mem) :=
  (src.put 6 .nil).put 7 (if src.reg 8=.nil then .scalar 1 else .nil)

theorem flag_runs (src : ExtractorMove.Mem) :
    (flag.code 0).Runs src (checked src) 6 src.size := by
  have ev : flag.exec src=some (checked src) := by
    by_cases eq : src.reg 8=.nil <;>
      simp [flag,checked,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,
        Store.put,Function.update,eq]
  exact (flag.sound 0 ev).1.mono (by decide) le_rfl

theorem ready (cur : Returning hs ranks d p H node x S n T src) :
    Returning hs ranks d p H node x S n T (checked src) := by
  obtain ⟨J,j,z,path,header,rows⟩ := cur.up
  exact ⟨J,j,z,path,header,rows⟩

theorem guard (src : ExtractorMove.Mem) :
    live.target (checked src)=some (decide (src.reg 8≠.nil)) := by
  by_cases eq : src.reg 8=.nil <;>
    simp [live,Comparison.target,checked,Store.put,Function.update,eq]

def charge (v : Layer hs ranks d p H) (bad : List Point) :=
  8*(packet v.chosen.lines p).length+31+Prepare.stepCost v bad+15*(packet v.lines p).length+14

structure Went (v : Layer hs ranks d p H) (src dst : ExtractorMove.Mem) (bad : List Point) : Prop where
  evidence : ∃m w,PreparedParent hs ranks d p K node x S n v.chosen.lines src m ∧
    Prepare.ReturnLinks.Repaired v w m dst bad
  size : dst.size=src.size+3*(packet v.chosen.lines p).length+4*(packet v.lines p).length
  run : climb.Runs src dst (charge v bad) dst.size
  outer : n=0 → H=K ∧ v.root=node

theorem step (cur : Returning hs ranks d p H node x S (n+1) T src) :
    src.reg 8≠.nil ∧ ∃J,∃v : Layer hs ranks d p J,∃bad dst,T=v.chosen.lines ∧
      Went (K:=H) (node:=node) (x:=x) (S:=S) (n:=n) v src dst bad ∧
      Returning hs ranks d p H node x S n v.lines dst := by
  obtain ⟨go,m,copy,prepared⟩ := cur.forward
  obtain ⟨J,v,w,path,pending,rfl,link⟩ := prepared.parent
  obtain ⟨bad,dst,call,done_⟩ := Prepare.ReturnLinks.runs pending link prepared.copy
  obtain ⟨cells,alloc,_,_,points,_⟩ := prepared.fresh
  have len : cells.length=(packet v.chosen.lines p).length := by rw [←points,List.length_map]
  have sz : m.size=src.size+(packet v.chosen.lines p).length := by
    simpa only [Store.size,List.length_map,len] using alloc.size
  have after_ := done_.size
  refine ⟨go,J,v,bad,dst,rfl,⟨⟨m,w,prepared,done_⟩,?_,?_,?_⟩,resume done_ path⟩
  · unfold Prepare.volume at after_;omega
  · exact (Routine.seq_runs 0 copy call).mono (by unfold charge;omega) (by omega)
  · intro zero
    subst n
    exact ⟨path.empty.2.2.1,path.empty.2.2.2.1⟩

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
