module

public import DCH.Hull.ChartSlotGroveStepEffect
import Mathlib.Tactic

/-! A single parallel traversal of the two publication intervals fills the owner and vertical occurrence fields. -/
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


namespace ReturnLinks
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (word marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}


def mark (H : Rows 9) (x y : Merger.Physical.Cell) (child root : ℕ) :=
  setField (marked H y.addr (.ptr root) (.ptr x.addr)) x.addr 2 (.ptr child)

def aligned (H : Rows 9) (x y : Merger.Physical.Cell) (child root : ℕ) :=
  word H x.addr 2=some (.ptr child) ∧ word H y.addr 2=some (.ptr root) ∧
  word H y.addr 5=some (.ptr x.addr)

theorem placed (lx : x.addr∈H.keys) (ly : y.addr∈H.keys) (ne : x.addr≠y.addr) :
    Scanned H (mark H x y child root) [x,y] ∧ aligned (mark H x y child root) x y child root := by
  let K := marked H y.addr (.ptr root) (.ptr x.addr)
  have high : Scanned H K [y] := Scanned.put ly x _
  have live : x.addr∈K.keys := high.1.symm ▸ lx
  constructor
  · refine ⟨(set_keys ..).trans high.1,?_,?_⟩
    · intro i off
      have low : i≠x.addr := fun eq => off (List.mem_cons.mpr (.inl eq))
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp live
      change (setField K _ _ _).lookup i=_
      rw [setField,lk,Finmap.lookup_insert_of_ne _ low]
      exact high.2.1 _ (fun h => off (.tail _ h))
    intro i f off skip
    unfold Wire.word mark
    rw [set_read live,ite_eq_right (fun e => skip e.2)]
    exact high.2.2 _ _ off skip
  unfold aligned mark Wire.word
  rw [set_read live,set_read live,set_read live]
  have m (f) := Wire.marked_read (v:=.ptr root) (w:=.ptr x.addr) ly y.addr f
  unfold Wire.word at m
  simp [Ne.symm ne,K,m]

def flag : Script 16 9 :=
  .branch (.equal 2 1) (.atom (.assignment (.clear 7))) (.atom (.assignment (.constant 1 7)))

def gate : Comparison 16 := .equal 7 6

def next : Script 16 9 :=
  .seq (ops [.write 2 2 4,.write 2 5 3,.write 3 2 5,.read 2 1 2,.read 3 1 3]) flag

def walk : Routine 16 9 := .repeatWhile gate 0 (next.code 0)

def initial : Script 16 9 :=
  .seq (ops [.assignment (.copy 0 2),.assignment (.copy 11 3),.read 4 3 5,
    .assignment (.constant 1 6)]) flag

def code : Routine 16 9 := .seq 0 (initial.code 0) walk

def flagWord (p q : Word) : Word := if p=q then .nil else .scalar 1

theorem flag_exec (s : Store 16 9) : flag.exec s=some (s.put 7 (flagWord (s.reg 2) (s.reg 1))) := by
  by_cases eq : s.reg 2=s.reg 1 <;>
    simp [flag,Script.exec,Atom.exec,Comparison.target,flagWord,Assignment.eval,eq]

end ReturnLinks
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
