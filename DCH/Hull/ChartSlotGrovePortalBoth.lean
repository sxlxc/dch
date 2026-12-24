module

public import DCH.Hull.ChartSlotGrovePortalHigh
public import DCH.Hull.ChartSlotGroveLinked
import Mathlib.Tactic

/-! Both spliced upper chains use the returned locators. Old occurrences retain their handles and the new shells carry the handles from the report. -/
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

def Supported (v : Layer hs ranks d p H) (X Y : List Merger.Physical.Cell)
    (before J : Rows 9) (dir : ℕ) (x : Merger.Physical.Cell) :=
  ∃i,Wire.word J x.addr 3=some (.ptr i) ∧ MarkedHandle J i dir x.point ∧
    (i∈before.keys → i∈sleeping v) ∧ Isolated v X Y i

theorem old_or_report (cut : pre=A++y::B) (hx : x∈A++X++B) : x∈pre ∨ x∈X := by
  rw [cut]
  simp only [List.mem_append,List.mem_cons] at *
  tauto

theorem Patched.hulls (done_ : Patched v w s u t X Y loc name A B E F K) :
    JoinDelete.Physical.JoinVisibility.HullList d t.heap (v.lines.erase p) (A++X++B) ∧
    JoinDelete.Physical.JoinVisibility.HullList d t.heap (v.lines.erase p) (E++Y++F) :=
  ⟨hull_splice v.pair.fork.lowerHull done_.input.bottom v.py done_.both.1
      done_.input.returned.low.order done_.input.returned.low.base,
    hull_splice v.pair.fork.upperHull done_.input.top v.px done_.both.2
      done_.input.returned.high.order done_.input.returned.high.base⟩

theorem Patched.supported (done_ : Patched v w s u t X Y loc name A B E F K)
    (res : Resolved v w s u skipped) :
    (∀x∈A++X++B,Supported v X Y s.heap u.heap v.pair.fork.childDir x) ∧
    (∀x∈E++Y++F,Supported v X Y s.heap u.heap v.pair.fork.topDir x) := by
  obtain ⟨r,b,l,h,low,heap,high,carry⟩ := res.results
  obtain ⟨left,right⟩ := recovered res.old low heap high carry done_.input.returned
  constructor
  · intro x hx
    have hit : x.point∈UpperChain (v.lines.erase p) := by
      rw [←done_.hulls.1.points];exact List.mem_map_of_mem hx
    refine ⟨l x.point,?_,lower_handle res.old low heap high left right hit⟩
    rcases old_or_report done_.input.bottom hx with live|new_
    · have mem : x.point∈v.before.visible := by
        rw [Layer.before,JoinDelete.inputsAt_visible,←v.pair.fork.lowerHull.points]
        exact List.mem_map_of_mem live
      obtain ⟨_,_,out⟩ := low.outcome
      rw [out.stable _ (upperVertices_subset _ (mem_upperChain.mp mem))]
      exact (active_rows res _ (List.mem_append_left _ (.tail _ (List.mem_map_of_mem live))) 3).trans
        (lower_fields res.old _ live)
    exact (lower_through res.old low heap high left).ref x new_
  · intro x hx
    have hit : x.point∈UpperChain (v.lines.erase p) := by
      rw [←done_.hulls.2.points];exact List.mem_map_of_mem hx
    refine ⟨h x.point,?_,upper_handle res.old low heap high left right hit⟩
    rcases old_or_report done_.input.top hx with live|new_
    · have mem : x.point∈(side v.lines).visible := by
        rw [SingletonEdit.Upper.visible,Layer.lines,←v.pair.fork.upperHull.points]
        exact List.mem_map_of_mem live
      obtain ⟨_,_,out⟩ := high.outcome
      rw [out.stable _ (upperVertices_subset _ (mem_upperChain.mp mem))]
      exact (active_rows res _ (List.mem_append_right _ (.tail _ (List.mem_map_of_mem live))) 3).trans
        (upper_fields res.old _ live)
    exact right.ref x new_

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
