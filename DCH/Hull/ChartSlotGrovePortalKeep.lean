module

public import DCH.Hull.ChartSlotGrovePortalFrame
import Mathlib.Tactic

/-! New slots are either fresh or within the edited pair. Every handle reached by these slots is also protected from later calls. -/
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

open Operand (Below)
open Operand.Index (Left Right Preserved)
variable {Z : List Merger.Physical.Cell}


open Merger.Physical (Base)

variable {R : ℕ → Prop}

variable (copy : Agrees (fun i => i∈c.heap.keys ∧ Footprint v s.heap i) c.heap J)

theorem Footprint.prior (pub : i∈publicNodes v) : Footprint v L i :=
  fun _ => (categories v pub).1

include done_ in
theorem slots :
    (∀i∈scope v.child (A++X++B),Footprint v s.heap i) ∧
    (∀i∈scope v.root (E++Y++F),Footprint v s.heap i) := by
  have all_ {i} (inside : i∈publicNodes v ∨ i∈(X++Y).map Merger.Physical.Cell.addr) :
      Footprint v s.heap i := by
    rcases inside with old|fresh
    · exact Footprint.prior old
    intro old
    rw [List.map_append] at fresh
    by_contra away
    exact done_.input.returned.fresh _ ⟨old,fun h => away (v.pair.private_ h)⟩ fresh
  constructor <;> intro i hi <;> apply all_ <;>
    simp only [scope,publicNodes,done_.input.bottom,done_.input.top,List.mem_cons,List.map_append,
      List.map_cons,List.mem_append] at hi ⊢ <;> tauto

include done_ res scan copy in
theorem portal_later {dir : ℕ} (link : Supported v X Y s.heap u.heap dir x)
    (slot : Footprint v s.heap x.addr) (node_ : node∈publicNodes v)
    (owner : Wire.word s.heap node 0=some (.ptr dir)) (side_ : Bool)
    (edge : Wire.word s.heap node (if side_ then 4 else 3)=some (.ptr child)) :
    Portal J node x.addr child := by
  obtain ⟨i,ptr,handle,local_,off⟩ := link
  obtain ⟨z,addr,xx,yy⟩ := handle.payload
  have covered : Footprint v s.heap i := fun live => v.pair.private_ (local_ live)
  have read_ : Wire.word c.heap x.addr 3=some (.ptr i) :=
    (metadata done_ scan (.inr (.inl rfl))).trans ptr
  have none_ : node∉(X++Y).map Merger.Physical.Cell.addr := by
    rw [List.map_append]
    exact done_.input.returned.fresh _ (shield_prior res.old node_)
  have frame : Footprint v s.heap node := Footprint.prior node_
  refine ⟨i,dir,z,x.point.1,side_,copy.field slot read_,
    copy.field frame ((metadata done_ scan (.inl rfl)).trans ((active_rows res _ node_ _).trans owner)),
    copy.field covered ((handle_parent done_ scan off).trans handle.parent),
    copy.field covered ((metadata done_ scan (.inl rfl)).trans addr),
    copy.coord (b:=x.point.2) ((metadata done_ scan (.inl rfl)).trans xx) ?_,copy.field frame ?_⟩
  · obtain ⟨r,rd,e⟩ := Option.map_eq_some_iff.mp xx
    have pt : Base u.heap ⟨0,z,x.point⟩ :=
      ⟨r,rd,e,by simpa [FingerTree.Code.read,rd] using yy⟩
    have a := keeps_base done_.lower done_.input.first.chain done_.input.returned.low.chain pt
    obtain ⟨before,after⟩ := done_.input.second_ready done_.lower
    obtain ⟨g,lk,_,y⟩ := keeps_base done_.upper before.chain after.chain a
    exact (scan.2.2 _ _ (by decide) (by decide)).trans (Option.map_eq_some_iff.mpr ⟨_,lk,y⟩)
  refine (metadata done_ scan ?_).trans ((active_rows res _ node_ _).trans edge)
  cases side_
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨rfl,none_⟩)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
