module

public import DCH.Hull.ChartSlotPeelShelterRestore
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Execute the chamber return within the caller's 37-register bank. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
def linkedUp : Descent.Program :=
  .seq 0 (loadCaller.code 0) (.seq 0 ((Lift.program ascend).bank 19) (Upward.restore.code 0))

open SingletonEdit (small)
open Upward (output)

set_option maxRecDepth 4096 in
theorem linkedUp_runs (res : Replaced hs ranks d p H node x n src dst L e out.lines)
    (spine : LinkedDescent hs ranks d p K H node x n H .nil e out funds)
    (tree : Family hs ranks ∅ d H out node X) (hit : p∈out.lines)
    (ok : Descent.Ready dst L mate m frame) (closed : Lift.Closed L) :
    ∃u k J next xs work coins,linkedUp.Runs dst u (7*(7+work)+99) u.size ∧
      Descent.Ready u J next k frame ∧ Kept L m mate J k next ∧ Lift.Closed J ∧
      Window d p out.lines node (output u J) ∧ u.reg 8=.nil ∧ Hands dst u ∧
      u.size+6*(packet out.lines p).length=dst.size+6*e.report.length+14*reports p xs ∧
      CompletedAscent hs ranks d p out H node n e.scene.lines (caller dst L) J xs work coins False
        funds (28000*((packet e.scene.lines p).length+1)) ∧
      (∃Y fuel,InstalledTree hs ranks d J ((BlockState.primary hs).erase out p).ret node Y fuel ∧
        fuel+(28000*((packet e.scene.lines p).length+1)+28000*(reports p xs+n)+7*coins)≤funds) := by
  obtain ⟨init,initial,_⟩ := res.load ok closed
  obtain ⟨coins,start⟩ := linked_start res spine
  obtain ⟨b,k,J,next,xs,work,run,post,kept,win,nil_,space_,trace,postTree,_⟩ :=
    packed_ascend (protection hs ranks d p) initial start tree hit res.keys
  let a := Store.extra (R:=18) (K:=19) (loadedCaller dst)
  let u := b.extend a
  have bank := (Lift.program ascend).bank_runs a run
  unfold small a at bank
  rw [Store.extend_base] at bank
  have ev : Upward.restore.exec u=some (Upward.restored u) := rfl
  have full_ := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (Upward.restore.sound 0 ev).1)
  have time : Upward.restore.cost=12 := rfl
  have le : dst.size≤b.size := run.input_size
  refine ⟨Upward.restored u,k,J,next,xs,work,coins,full_.mono (by omega) ?_,
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,
    kept,post.ready.1,⟨win.header,win.stored⟩,nil_,?_,?_,trace,postTree⟩
  · change max dst.size (max b.size b.size)≤b.size;omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [e.reply];exact space_


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
