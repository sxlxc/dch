module

public import DCH.Hull.ChartSlotGroveEdits
public import DCH.Hull.ChartSlotGroveIndexCounter
public import DCH.Hull.ChartSlotGrovePairPatch
import Mathlib.Tactic

/-! Recover both untouched header scratch words from deterministic execution of the counted public splices. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}

local notation "old_" => (v.pair.fork.lower)
local notation "top_" => (v.pair.fork.upper)

set_option maxHeartbeats 900000 in
theorem patch_scratch {cost peak : ℕ} (res : Resolved v w s u skipped)
    (parts : Edits v w s u X Y loc name A B E F) (issued : patch.Runs u t cost peak) :
    Wire.word t.heap v.child 7=Wire.word u.heap v.child 7 ∧
    Wire.word t.heap v.root 7=Wire.word u.heap v.root 7 := by
  have data_ := parts.returned
  obtain ⟨r,lk,id⟩ := Option.map_eq_some_iff.mp res.owners.1
  let a := (((u.put 10 (u.reg 0)).put 1 (head X)).put 0 (.ptr v.y.addr)).put 9 (.ptr v.child)
  have begin_ : pickLower.exec u=some a := by
    simp [pickLower,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,
      data_.saved.reply,data_.saved.lower,lk,id,a]
  obtain ⟨lo,first,linked,from_,to_,_,_⟩ := SingletonEdit.Patch.program_runs (s:=sector a)
    parts.first.chain parts.first.count data_.low.chain (fun x hx => ⟨_,data_.low.ref x hx⟩)
    parts.disjoint₁ rfl rfl rfl
  let b := lo.extend (hold a)
  have left := SingletonEdit.Patch.program.bank_runs (hold a) first
  unfold sector hold at left
  rw [Store.extend_base] at left
  have high : Wire.word b.heap v.x.addr 2=some (.ptr v.root) :=
    (linked.away _ (fun m => parts.separate (List.mem_append_left _ m)
      (List.mem_append_left _ (.tail _ (List.mem_map_of_mem
        (show v.x∈E++v.x::F by simp)))))
      (fun m => parts.separate (List.mem_append_right _ m)
        (List.mem_append_left _ (.tail _ (List.mem_map_of_mem
          (show v.x∈E++v.x::F by simp))))) _).trans res.owners.2
  obtain ⟨rr,found,level⟩ := Option.map_eq_some_iff.mp high
  have arg : b.reg 13=.ptr v.x.addr := data_.saved.higher
  have extra : b.reg 10=head Y := data_.high.front
  let c := ((((b.put 11 (b.reg 0)).put 15 (b.reg 3)).put 1 (head Y)).put 0
    (.ptr v.x.addr)).put 9 (.ptr v.root)
  have route : pickUpper.exec b=some c := by
    simp [pickUpper,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,arg,extra,found,level,c]
  obtain ⟨prior,after⟩ := parts.second_ready linked
  obtain ⟨hi,second,installed,first_',last,_,root⟩ := SingletonEdit.Patch.program_runs (s:=sector c)
    prior.chain prior.count after.chain (fun x hx => ⟨_,after.ref x hx⟩) parts.disjoint₂ rfl rfl rfl
  let e := hi.extend (hold c)
  have right := SingletonEdit.Patch.program.bank_runs (hold c) second
  unfold sector hold at right
  rw [Store.extend_base] at right
  let t := ((e.put 1 (e.reg 3)).put 4 (e.reg 9)).put 8 (e.reg 14)
  have done_ : returnUp.exec e=some t := by
    simp [returnUp,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,t]
  have run := Routine.seq_runs 0 (pickLower.sound 0 begin_).1 (Routine.seq_runs 0 left
    (Routine.seq_runs 0 (pickUpper.sound 0 route).1 (Routine.seq_runs 0 right (returnUp.sound 0 done_).1)))
  have lower := SingletonEdit.Patch.scratch first
    parts.first.chain parts.first.count data_.low.chain (fun x hx => ⟨_,data_.low.ref x hx⟩)
    parts.disjoint₁ rfl rfl rfl
  have upper := SingletonEdit.Patch.scratch second
    prior.chain prior.count after.chain (fun x hx => ⟨_,after.ref x hx⟩) parts.disjoint₂ rfl rfl rfl
  rw [JoinDelete.Physical.SlotSplice.Scratch.same issued run]
  have bot := parts.separate (List.mem_append_left _ List.mem_cons_self)
  have top := parts.separate.symm (List.mem_append_left _ List.mem_cons_self)
  exact ⟨(installed.away _
    (fun h => bot (List.mem_append_left _ h)) (fun h => bot (List.mem_append_right _ h)) 7).trans lower,
    upper.trans (linked.away _ (fun h => top (List.mem_append_left _ h))
      (fun h => top (List.mem_append_right _ h)) 7)⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
