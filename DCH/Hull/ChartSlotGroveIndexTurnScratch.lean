module

public import DCH.Hull.ChartSlotGroveIndexPairScratch
public import DCH.Hull.ChartSlotGroveIndexLoop
import Mathlib.Tactic

/-! Recover the header scratch words after a complete upward turn without imposing any additional data on its input. -/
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

theorem Turn.scratch {n : ℕ}
    (call : Turn (K:=K) (node:=node) (x:=x) (S:=S) (n:=n) v w s c skipped) :
    Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
    Wire.word c.heap v.root 7=Wire.word H v.root 7 := by
  obtain ⟨Z,a,_,init,_,pkt,_,arg,parent,feed⟩ :=
    relay_args call.sleeping call.origin call.windowIn
      (call.surviving _ v.selected_tree.current.thread) call.indexed
  obtain ⟨_,b,first,res,_,_⟩ := resolve_runs parent arg pkt feed
  obtain ⟨_,_,_,_,_,_,_,_,edits⟩ := res.edits
  obtain ⟨m,_,last,put⟩ := patch_runs res edits
  obtain ⟨e,links,_,scan,_⟩ := ReturnLinks.code_runs_keep res put
  have issued := Routine.seq_runs 0 init (Routine.seq_runs 0 (Routine.seq_runs 0 first last) links)
  rw [SlotSplice.Scratch.same call.run issued]
  obtain ⟨bot,top⟩ := patch_scratch res edits last
  have pass (i) (hi : i∈publicNodes v) :
      Wire.word b.heap i 7=Wire.word H i 7 :=
    (active_rows res _ hi 7).trans (res.old.records _ (categories v hi).1 7 (.inl (by decide)))
  exact ⟨(scan.2.2 _ 7 (by decide) (by decide)).trans
      (bot.trans (pass _ (List.mem_append_left _ List.mem_cons_self))),
    (scan.2.2 _ 7 (by decide) (by decide)).trans
      (top.trans (pass _ (List.mem_append_right _ List.mem_cons_self)))⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
