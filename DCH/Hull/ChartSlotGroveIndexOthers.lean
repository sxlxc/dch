module

public import DCH.Hull.ChartSlotGroveIndexNested
import Mathlib.Tactic

/-! A full visible erase retains every family with a disjoint live set, including its original thread, locators and all concealed descendants. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}


variable {xs : List (Finset Point)} {work : ℕ}

namespace Prepare.Operand.Index

theorem Climbed.sound (path : Climbed hs ranks d p H node x S n T src dst xs work)
    (initial : Sound H src.heap T) : Sound H dst.heap S := by
  induction path with
  | done => exact initial
  | @more n k first mid dst bad J ys v turn rest ih =>
    obtain ⟨_,step_⟩ := turn
    have next_ : Sound H (Upward.checked first).heap v.chosen.lines := initial
    exact ih (next_.turn step_.route.stack.enclosed step_.toWent
      (Upward.growing_keys step_.run climb_growing))

theorem Journey.other_family (out : Journey hs ranks d p H node x S n s u J xs work)
    (tree : Family hs ranks ∅ d H l i A) (sep : Disjoint l.lines S) :
    Family hs ranks ∅ d J l i A := by
  obtain ⟨t,L,K,e,ys,cost,bottom,sent,_,_⟩ := out.path
  obtain ⟨dst,_,path,g,image,fixed⟩ := sent.trace
  have clean := path.sound (Sound.initial bottom)
  have kept := clean.tree tree (Extends.refl H) sep
  rw [slice_all] at kept
  have held (i) (hi : i∈H.keys) := fixed i (bottom.keys hi)
  have now := kept.rename image (fun i hi => held i (tree.controller hi))
  have slots : A.map (Lift.moved g)=A := by
    suffices A.map (Lift.moved g)=A.map id by simpa
    apply List.map_congr_left
    intro y hy
    have addr := held _ (tree.current.thread.cells.live _
      (List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) hy))
    have base : g y.base=y.base := by
      obtain ⟨_,rd,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload tree.current.thread.cells hy).2
      exact held _ (Finmap.mem_of_lookup_eq_some rd)
    simp [Lift.moved,addr,base]
  rw [held i (Merger.Physical.SharedHandle.Retained.read_live tree.current.thread.forward.1),slots] at now
  exact now.change (fun _ h => (held _ (tree.base h)).symm)

end Prepare.Operand.Index

namespace Upward

theorem Shipment.other_family (out : Shipment hs ranks d p H node x S n s u J xs work)
    (tree : Family hs ranks ∅ d H l i A) (sep : Disjoint l.lines S) :
    Family hs ranks ∅ d J l i A := by
  obtain ⟨_,_,_,path,more,_⟩ := out.stage
  exact (path.other_family tree sep).extend more

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
