module

public import DCH.Hull.ChartSlotGroveIndexGuard
import Mathlib.Tactic

/-! Each successful source edit preserves the incoming field of every previously allocated shell. -/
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


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

namespace Index

open Merger.Physical.SharedHandle (Owners)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SharedHandle.Alignment (Item)
open Merger.Physical.BridgeCode (assign)
open Wire (Fixed Begun Scanned)
variable {m : FingerTree.Code.Memory} {I : Merger.Inputs} {entries : List Merger.Physical.SharedHandle.Alignment.Item}
    {P Q : List Vertex}


namespace Write
open Merger.Physical.BridgeCode (assign)
variable {a b c₀ : LocalStore}

variable {dir ll rr cost peak : ℕ} {edited : Bool}
open FingerTree.Code.Flow
variable {R : Routine 10 9} {before after_ : R.machine.State}

theorem effect (safe : Guard.Checked R.code) (one : R.machine.step before=some after_)
    (hp : Wire.word before.heap i 7=some w) : Wire.word after_.heap i 7=some w := by
  have checked := safe before.pc
  cases op : R.code before.pc with
  | halt => simp [PointerMachine.step,Routine.machine,op] at one
  | clear | constant | copy | equal =>
    simp [PointerMachine.step,Routine.machine,op] at one
    subst after_;exact hp
  | less x y _ _ | arithmetic _ x y _ _ =>
    cases hx : before.reg x <;> cases hy : before.reg y <;>
      simp [PointerMachine.step,Routine.machine,op,hx,hy] at one
    subst after_;exact hp
  | read src f dst k =>
    cases hs : before.reg src with
    | nil | scalar => simp [PointerMachine.step,Routine.machine,op,hs] at one
    | ptr j =>
      cases lk : before.heap.lookup j <;> simp [PointerMachine.step,Routine.machine,op,hs,lk] at one
      subst after_;exact hp
  | release => simp [op,Guard.Stable] at checked
  | alloc dst k =>
    have diff : i≠before.fresh := fun eq => fresh_not_mem before (eq ▸ read_live hp)
    simp [PointerMachine.step,Routine.machine,op] at one
    subst after_
    change FingerTree.Code.read (before.heap.insert before.fresh (fun _ => .nil)) _ _=_
    rw [FingerTree.Code.read,Finmap.lookup_insert_of_ne _ diff]
    exact hp
  | write src f v k =>
    have off : f≠7 := by simpa [op,Guard.Stable] using checked
    cases hs : before.reg src with
    | nil | scalar => simp [PointerMachine.step,Routine.machine,op,hs] at one
    | ptr j =>
      cases lk : before.heap.lookup j with
      | none => simp [PointerMachine.step,Routine.machine,op,hs,lk] at one
      | some row =>
        simp [PointerMachine.step,Routine.machine,op,hs,lk] at one
        subst after_
        change FingerTree.Code.read (before.heap.insert j (Function.update row f (before.reg v))) _ _=_
        by_cases same : i=j
        · subst i
          simpa [Wire.word,FingerTree.Code.read,lk,Function.update_of_ne (Ne.symm off)] using hp
        rw [FingerTree.Code.read,Finmap.lookup_insert_of_ne _ same]
        exact hp

theorem trace (safe : Guard.Checked R.code) (path : Trace R.machine before after_ cost peak)
    (hp : Wire.word before.heap i 7=some w) : Wire.word after_.heap i 7=some w := by
  induction path with
  | refl => exact hp
  | step one _ ih => exact ih (effect safe one hp)
  | weaken _ _ _ ih => exact ih hp

theorem through_edit (run : (ArenaEdit.edit edited).Runs a b cost peak)
    (hp : Wire.word a.heap i 7=some w) : Wire.word b.heap i 7=some w := by
  obtain ⟨_,_,path⟩ := run
  exact trace (Guard.edit_checked edited) path hp

end Write
end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
