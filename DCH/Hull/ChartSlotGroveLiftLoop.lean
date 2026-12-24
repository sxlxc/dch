module

public import DCH.Hull.ChartSlotGroveLiftOne
import Mathlib.Tactic

/-! The return loop consumes one saved address per iteration. Its trace records both actual merger calls, from the first unfinished parent through the root. -/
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

/-- The parent sets occur in order of execution. The loop charges one
final unsuccessful comparison. -/
inductive Climbed (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point) :
    ℕ → Finset Point → ExtractorMove.Mem → ExtractorMove.Mem → List (Finset Point) → ℕ → Prop
  | done {src : ExtractorMove.Mem} (end_ : Returning hs ranks d p H node x S 0 S src) :
      Climbed hs ranks d p H node x S 0 S src (checked src) [] 1
  | more {n work : ℕ} {src mid dst : ExtractorMove.Mem} {bad : List Point} {J : Rows 9}
      {xs : List (Finset Point)} (v : Layer hs ranks d p J)
      (turn : Went (K:=H) (node:=node) (x:=x) (S:=S) (n:=n) v (checked src) mid bad)
      (rest : Climbed hs ranks d p H node x S n v.lines mid dst xs work) :
      Climbed hs ranks d p H node x S (n+1) v.chosen.lines src dst (v.lines::xs)
        (charge v bad+9+work)

theorem execute (cur : Returning hs ranks d p H node x S n T src) :
    ∃dst xs work,loop.Runs (checked src) dst work dst.size ∧
      Climbed hs ranks d p H node x S n T src dst xs work := by
  induction n generalizing T src with
  | zero =>
    obtain ⟨nil_,rfl,_⟩ := cur.atRoot
    refine ⟨_,_,_,Routine.while_done ?_,.done cur⟩
    rw [guard];simp [nil_]
  | succ n ih =>
    obtain ⟨live_,J,v,bad,mid,rfl,turn,after⟩ := step (ready cur)
    obtain ⟨dst,xs,work,tail,path⟩ := ih after
    have go : live.target (checked src)=some true := by
      change src.reg 8≠.nil at live_
      rw [guard];simp [live_]
    have one : advance.Runs (checked src) (checked mid) (charge v bad+7) mid.size :=
      (Routine.seq_runs 0 turn.run (flag_runs mid)).mono (by omega) (max_le le_rfl le_rfl)
    have bound : mid.size≤dst.size := tail.input_size
    have paid := turn.run.input_size
    refine ⟨dst,_,_,(Routine.while_step go one tail).mono ?_ ?_,.more v turn path⟩
    · omega
    · change max _ (max mid.size dst.size)≤_
      omega

theorem full (cur : Returning hs ranks d p H node x S n T src) :
    ∃dst xs work,finish.Runs src dst (7+work) dst.size ∧
      Climbed hs ranks d p H node x S n T src dst xs work := by
  obtain ⟨dst,xs,work,run,path⟩ := execute cur
  have le : src.size≤dst.size := run.input_size
  exact ⟨_,_,_,(Routine.seq_runs 0 (flag_runs src) run).mono le_rfl (max_le le le_rfl),path⟩

theorem Climbed.output (trace : Climbed hs ranks d p H node x S n T src dst xs work) :
    dst.reg 8=.nil ∧ Window d p S node dst := by
  induction trace with
  | done cur => exact ⟨(ready cur).atRoot.1,(ready cur).atRoot.2.2⟩
  | more _ _ _ ih => exact ih

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
