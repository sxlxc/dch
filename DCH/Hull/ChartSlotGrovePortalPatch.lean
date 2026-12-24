module

public import DCH.Hull.ChartSlotGrovePortalBoth
import Mathlib.Tactic

/-! The handle reference, payload and directory edge survive both writes and the return scan. -/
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

include done_ scan in
theorem metadata {f : Fin 9} (ok : f=0 ∨ f=3 ∨ f=4 ∧ i∉(X++Y).map Merger.Physical.Cell.addr) :
    Wire.word c.heap i f=Wire.word u.heap i f := by
  have protected_ : i∉(X++Y).map Merger.Physical.Cell.addr ∨ f≠4 := by
    rcases ok with rfl|rfl|⟨_,off⟩
    · exact .inr (by decide)
    · exact .inr (by decide)
    · exact .inl off
  rw [List.map_append] at protected_
  have fields : f≠5 ∧ f≠2 ∧ f≠1 ∧ f≠8 ∧ f≠7 := by
    rcases ok with rfl|rfl|⟨rfl,_⟩ <;> decide
  obtain ⟨a,b,e,g,h⟩ := fields
  exact (scan.2.2 _ _ a b).trans
    ((done_.upper.same _ _ e g h (.inr b) (protected_.imp_left (fun z m => z (List.mem_append_right _ m)))).trans
      (done_.lower.same _ _ e g h (.inr b) (protected_.imp_left (fun z m => z (List.mem_append_left _ m)))))

include done_ scan in
theorem handle_parent (off : Isolated v X Y i) :
    Wire.word c.heap i 8=Wire.word u.heap i 8 := by
  obtain ⟨active,new_⟩ := off
  rw [publicNodes,done_.input.bottom,done_.input.top] at active
  rw [List.map_append] at new_
  have bottom := done_.lower.away i (fun h => active (List.mem_append_left _ h))
    (fun h => new_ (List.mem_append_left _ h))
  have top := done_.upper.away i (fun h => active (List.mem_append_right _ h))
    (fun h => new_ (List.mem_append_right _ h))
  exact (scan.2.2 _ _ (by decide) (by decide)).trans ((top 8).trans (bottom 8))

include done_ res scan in
theorem portal {dir : ℕ} (link : Supported v X Y s.heap u.heap dir x)
    (node_ : node∈publicNodes v)
    (owner : Wire.word s.heap node 0=some (.ptr dir)) (side_ : Bool)
    (edge : Wire.word s.heap node (if side_ then 4 else 3)=some (.ptr child)) :
    Portal c.heap node x.addr child := by
  obtain ⟨i,ptr,handle,_,off⟩ := link
  obtain ⟨z,addr,xx,_⟩ := handle.payload
  have none_ : node∉(X++Y).map Merger.Physical.Cell.addr := by
    rw [List.map_append]
    exact done_.input.returned.fresh _ (shield_prior res.old node_)
  refine ⟨i,dir,z,x.point.1,side_,(metadata done_ scan (.inr (.inl rfl))).trans ptr,
    (metadata done_ scan (.inl rfl)).trans ((active_rows res _ node_ _).trans owner),
    (handle_parent done_ scan off).trans handle.parent,(metadata done_ scan (.inl rfl)).trans addr,
    (metadata done_ scan (.inl rfl)).trans xx,?_⟩
  refine (metadata done_ scan ?_).trans ((active_rows res _ node_ _).trans edge)
  cases side_
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨rfl,none_⟩)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
