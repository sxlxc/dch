module

public import DCH.Hull.ChartSlotGroveEdits
import Mathlib.Tactic

/-! Install and recount both ordered packets, retain both interval endpoints, and restore the saved backlink. -/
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

def pickLower : Script 16 9 :=
  ops [.assignment (.copy 0 10),.assignment (.copy 15 1),.assignment (.copy 12 0),.read 12 2 9]

def pickUpper : Script 16 9 :=
  ops [.assignment (.copy 0 11),.assignment (.copy 3 15),.assignment (.copy 10 1),
    .assignment (.copy 13 0),.read 13 2 9]

def returnUp : Script 16 9 :=
  ops [.assignment (.copy 3 1),.assignment (.copy 9 4),.assignment (.copy 14 8)]

def patch : Routine 16 9 :=
  .seq 0 (pickLower.code 0) (.seq 0 (SingletonEdit.Patch.program.bank 6)
    (.seq 0 (pickUpper.code 0) (.seq 0 (SingletonEdit.Patch.program.bank 6) (returnUp.code 0))))

structure Patched (v : Layer hs ranks d p H) (w : Word) (s u t : Store 16 9)
    (X Y : List Merger.Physical.Cell) (loc name : Point → ℕ)
    (A B E F : List Merger.Physical.Cell) (K : Rows 9) : Prop where
  input : Edits v w s u X Y loc name A B E F
  lower : Installed u.heap K v.child A B X v.y
  upper : Installed K t.heap v.root E F Y v.x
  left : t.reg 0=firstWord Y (headAddr F)
  right : t.reg 1=ptr (headAddr F)
  root : t.reg 4=.ptr v.root
  parent : t.reg 8=w
  lowLeft : t.reg 11=firstWord X (headAddr B)
  lowRight : t.reg 15=ptr (headAddr B)

theorem Resolved.owners (res : Resolved v w s u skipped) :
    Wire.word u.heap v.y.addr 2=some (.ptr v.child) ∧
    Wire.word u.heap v.x.addr 2=some (.ptr v.root) := by
  have lo := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) v.middle
  have hi := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) v.top
  exact ⟨(active_rows res _ (List.mem_append_left _ (.tail _ lo)) 2).trans
    ((res.old.records _ (v.pair.lower lo) 2 (.inl (by decide))).trans v.mid_level.level),
    (active_rows res _ (List.mem_append_right _ (.tail _ hi)) 2).trans
    ((res.old.records _ (v.pair.upper hi) 2 (.inl (by decide))).trans v.top_level.level)⟩

set_option maxHeartbeats 800000 in
theorem patch_runs (res : Resolved v w s u skipped)
    (parts : Edits v w s u X Y loc name A B E F) :
    ∃t K,patch.Runs u t (48*(report_).length+132) u.size ∧
      Patched v w s u t X Y loc name A B E F K := by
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
  refine ⟨t,b.heap,run.mono ?_ ?_,parts,linked,installed,first_',last,root,data_.saved.back,from_,to_⟩
  · have nx : X.length=(report_).length := by simpa using congrArg List.length data_.low.order
    have ny : Y.length=(report_).length := by simpa using congrArg List.length data_.high.order
    rw [show pickLower.cost=8 by decide,show pickUpper.cost=10 by decide,
      show returnUp.cost=6 by decide];omega
  · exact max_le le_rfl (max_le le_rfl (max_le first.output_size
      (max_le first.output_size (second.output_size.trans first.output_size))))

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
