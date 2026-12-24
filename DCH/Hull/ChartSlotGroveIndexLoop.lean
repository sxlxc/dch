module

public import DCH.Hull.ChartSlotGroveIndexRoute
import Mathlib.Tactic

/-! An upward loop retaining vertical links in every pair. Each step passes the same terminal route to its caller. -/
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

namespace Prepare.Operand.Index
open Upward (flag flag_runs live checked guard activation reports)
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

theorem Went.resume (turn : Went v w src dst bad)
    (route : Route hs ranks d p src.heap K node x S H v.root v.x w v.lines n) :
    Current hs ranks d p K node x S n v.lines dst := by
  refine ⟨H,v.root,v.x,?_,turn.window,turn.retain⟩
  rw [turn.parent]
  obtain ⟨_,a,_,_,more,call⟩ := turn.record
  refine route.renew ?_ ?_
  · intro i hi off
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact (call.repaired.frame i (JoinFork.extends_mem more hi)
      (fun h => off (v.pair.owned_live _ h))).trans ((more _ _ rd).trans rd.symm)
  intro c ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,step_,_,_,_,fr,_⟩ := call.repaired.records
  obtain ⟨row,lk,x,y⟩ := ok
  exact Merger.Physical.SharedHandle.base_copy (step_.coords ⟨row,more _ _ lk,x,y⟩)
    fun f hf => fr.2.2 _ _ (by omega) (by omega)

/-- The exact caller and callee of this iteration. The remaining route
links the destination back to the original slot, including the empty
route when this is the outermost pair. -/
structure Turn (v : Layer hs ranks d p H) (w : Word) (src dst : ExtractorMove.Mem)
    (bad : List Point) : Prop extends Went v w src dst bad where
  route : Route hs ranks d p src.heap K node x S H v.root v.x w v.lines n
  sleeping : Dormant v src.heap w
  indexed : Old v
  origin : src.reg 8=.ptr v.y.addr
  windowIn : Window d p v.chosen.lines v.nodeOf src
  surviving : From v.prior src.heap v.nodeOf p
  run : climb.Runs src dst (charge v bad) dst.size

theorem Turn.outer (call : Turn (K:=K) (node:=node) (x:=x) (S:=S) (n:=n) v w src dst bad)
    (zero : n=0) : H=K ∧ v.root=node := by
  subst n
  exact ⟨call.route.stack.empty.2.2.1,call.route.stack.empty.2.2.2.1⟩

theorem one (cur : Current hs ranks d p H node x S (n+1) T src) :
    src.reg 8≠.nil ∧ ∃J,∃v : Layer hs ranks d p J,∃w bad dst,T=v.chosen.lines ∧
      climb.Runs src dst (charge v bad) dst.size ∧
      Turn (K:=H) (node:=node) (x:=x) (S:=S) (n:=n) v w src dst bad ∧
      Current hs ranks d p H node x S n v.lines dst := by
  obtain ⟨K,j,z,go,win,prior⟩ := cur.up
  generalize arg : src.reg 8=ptr at go
  cases go with
  | more v route top old =>
    obtain ⟨skip,dst,call,out⟩ :=
      climb_runs top arg win (prior _ v.selected_tree.current.thread) old
    exact ⟨by simp,_,v,_,_,_,rfl,call,⟨out,route,top,old,arg,win,prior,call⟩,out.resume route⟩

def advance : Routine 16 9 := .seq 0 climb (Upward.flag.code 0)
def loop : Routine 16 9 := .repeatWhile live 0 advance
def finish : Routine 16 9 := .seq 0 (Upward.flag.code 0) loop

theorem finish_growing : Growing finish :=
  (script_effect true _ _).seq ((climb_growing.seq (script_effect true _ _) _).loop _ _) _

/-- The parent sets occur in order of execution. The loop charges one
final unsuccessful comparison. -/
inductive Climbed (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point) :
    ℕ → Finset Point → ExtractorMove.Mem → ExtractorMove.Mem → List (Finset Point) → ℕ → Prop
  | done {src : ExtractorMove.Mem} (end_ : Current hs ranks d p H node x S 0 S src) :
      Climbed hs ranks d p H node x S 0 S src (checked src) [] 1
  | more {n work : ℕ} {src mid dst : ExtractorMove.Mem} {bad : List Point} {J : Rows 9}
      {xs : List (Finset Point)} (v : Layer hs ranks d p J)
      (turn : ∃w,Turn (K:=H) (node:=node) (x:=x) (S:=S) (n:=n) v w (checked src) mid bad)
      (rest : Climbed hs ranks d p H node x S n v.lines mid dst xs work) :
      Climbed hs ranks d p H node x S (n+1) v.chosen.lines src dst (v.lines::xs)
        (charge v bad+9+work)

theorem execute (cur : Current hs ranks d p H node x S n T src) :
    ∃dst xs work,loop.Runs (checked src) dst work dst.size ∧
      Climbed hs ranks d p H node x S n T src dst xs work := by
  induction n generalizing T src with
  | zero =>
    obtain ⟨nil_,rfl,_⟩ := cur.ordinary.atRoot
    refine ⟨_,_,_,Routine.while_done ?_,.done cur⟩
    rw [guard];simp [nil_]
  | succ n ih =>
    obtain ⟨live_,J,v,w,bad,mid,rfl,run,turn,after⟩ := one cur.ready
    obtain ⟨dst,xs,work,tail,path⟩ := ih after
    have go : live.target (checked src)=some true := by
      change src.reg 8≠.nil at live_
      rw [guard];simp [live_]
    have one : advance.Runs (checked src) (checked mid) (charge v bad+7) mid.size :=
      (Routine.seq_runs 0 run (flag_runs mid)).mono (by omega) (max_le le_rfl le_rfl)
    have bound : mid.size≤dst.size := tail.input_size
    have paid := run.input_size
    refine ⟨dst,_,_,(Routine.while_step go one tail).mono ?_ ?_,.more v ⟨w,turn⟩ path⟩
    · omega
    · change max _ (max mid.size dst.size)≤_
      omega

theorem full (cur : Current hs ranks d p H node x S n T src) :
    ∃dst xs work,finish.Runs src dst (7+work) dst.size ∧
      Climbed hs ranks d p H node x S n T src dst xs work := by
  obtain ⟨dst,xs,work,run,path⟩ := execute cur
  have le : src.size≤dst.size := run.input_size
  exact ⟨_,_,_,(Routine.seq_runs 0 (flag_runs src) run).mono le_rfl (max_le le le_rfl),path⟩

theorem Climbed.output (trace : Climbed hs ranks d p H node x S n T src dst xs work) :
    dst.reg 8=.nil ∧ Window d p S node dst := by
  induction trace with
  | done cur => exact ⟨cur.ready.ordinary.atRoot.1,cur.ready.ordinary.atRoot.2.2⟩
  | more _ _ _ ih => exact ih

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
