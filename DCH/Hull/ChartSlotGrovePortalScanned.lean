module

public import DCH.Hull.ChartSlotGrovePortalLevel
import Mathlib.Tactic

/-! The new occurrences on both counted levels have an owner. The head occurrence witnesses the parent header even after deleting the previous head. -/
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


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9}
open Wire (Scanned)
open ReturnLinks (Paired)
variable (done_ : Patched v w s u t X Y loc name A B E F K)
    (res : Resolved v w s u skipped) (scan : Scanned t.heap c.heap (X++Y))

def OverLevel (H : Rows 9) (node : ℕ) (X : List Merger.Physical.Cell) :=
  Thread H node X ∧ ∀x∈X,Occurrence H x.base node x.addr ∧ Ancestor H node

theorem overLevel (th : SingletonEdit.Counted H node X)
    (owned : ∀x∈X,Wire.word H x.addr 2=some (.ptr node)) : OverLevel H node X :=
  ⟨th.chain,fun _ hx => ⟨Wire.current th.chain.cells owned hx,level_ancestor th owned hx⟩⟩

include done_ res scan in
theorem levels (links : Paired c.heap X Y v.child v.root) :
    OverLevel c.heap v.child (A++X++B) ∧ OverLevel c.heap v.root (E++Y++F) := by
  constructor
  · have pub : v.child∈publicNodes v := List.mem_append_left _ List.mem_cons_self
    have off : v.child∉(X++Y).map Merger.Physical.Cell.addr := by
      rw [List.map_append];exact done_.input.returned.fresh _ (shield_prior res.old pub)
    have count := done_.both.1
    refine overLevel ⟨scan.thread count.chain,?_⟩ ?_
    · rw [FingerTree.Code.read,scan.2.1 _ off];exact count.count
    intro x hx
    rcases old_or_report done_.input.bottom hx with old|fresh
    · have h := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) old
      exact (public_field done_ res scan (List.mem_append_left _ (.tail _ h))
        (by rw [List.map_append];exact List.mem_append_left _ h) (.inl rfl)).trans (v.pair.low _ old).2
    exact links.lower fresh
  · have pub : v.root∈publicNodes v := List.mem_append_right _ List.mem_cons_self
    have off : v.root∉(X++Y).map Merger.Physical.Cell.addr := by
      rw [List.map_append];exact done_.input.returned.fresh _ (shield_prior res.old pub)
    have count := done_.both.2
    refine overLevel ⟨scan.thread count.chain,?_⟩ ?_
    · rw [FingerTree.Code.read,scan.2.1 _ off];exact count.count
    intro x hx
    rcases old_or_report done_.input.top hx with old|fresh
    · have h := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) old
      exact (public_field done_ res scan (List.mem_append_right _ (.tail _ h))
        (by rw [List.map_append];exact List.mem_append_right _ h) (.inl rfl)).trans (v.pair.high _ old).2
    obtain ⟨_,_,_,_,owner,_⟩ := links.upper fresh
    exact owner

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
