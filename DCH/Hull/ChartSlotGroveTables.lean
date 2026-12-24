module

public import DCH.Hull.ChartSlotGroveDormant
import Mathlib.Tactic

/-! The retained lower and upper directories at each pending join are both Creation.Ready on the actual returned heap. -/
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

open Merger.Physical.SharedHandle.Alignment (Item addresses)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload)

namespace Dormant
variable {v : Layer hs ranks d p H} (pending : Dormant v L w)
include pending

theorem private_ (hi : i∈v.pair.fork.lowerCache.rows++v.pair.fork.upperCache.rows)
    (f : Fin 9) : Wire.word L i f=Wire.word H i f := by
  refine pending.records _ (v.pair.private_ hi) f (.inr ⟨?_,?_⟩)
  · intro eq
    apply v.pair.fork.cacheApart hi
    rw [List.map_append,eq]
    exact List.mem_append_right _ (List.mem_map_of_mem v.top)
  · intro eq
    apply v.pair.fork.cacheApart hi
    rw [List.map_append,eq]
    exact List.mem_append_left _ (List.mem_map_of_mem v.middle)

theorem header (hi : i∈[v.root,v.child,v.leaf]) :
    L.lookup i=H.lookup i := by
  have all_ (f : Fin 9) : FingerTree.Code.read L i f=FingerTree.Code.read H i f := by
    refine pending.records _ (v.pair.header hi) f (.inr ⟨?_,?_⟩)
    · intro eq
      apply v.pair.fork.headerApart hi
      rw [List.map_append,eq]
      exact List.mem_append_right _ (List.mem_map_of_mem v.top)
    · intro eq
      apply v.pair.fork.headerApart hi
      rw [List.map_append,eq]
      exact List.mem_append_left _ (List.mem_map_of_mem v.middle)
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (v.pair.owned_live _ (v.pair.header hi))
  obtain ⟨u,hit,_⟩ := Option.map_eq_some_iff.mp ((all_ 0).trans
    (show FingerTree.Code.read H i 0=some (r 0) from Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩))
  have eq : u=r := by
    funext f
    simpa [FingerTree.Code.read,hit,rd] using all_ f
  rw [hit,rd,eq]

theorem caches {I : Merger.Inputs} {dir a b : ℕ} {es : List Merger.Physical.SharedHandle.Alignment.Item} {regs : FingerTree.Code.Registers}
    (old : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,H⟩ I dir a b A B es)
    (sub : ∀i∈[dir,a,b]++addresses A B++es.map Item.addr,
      i∈v.pair.fork.lowerCache.rows++v.pair.fork.upperCache.rows) :
    Merger.Physical.SharedHandle.Creation.Ready ⟨regs,L⟩ I dir a b A B es := by
  refine Wire.ready_read old (fun _ hi f _ _ _ => pending.private_ (sub _ hi) f) ?_
  intro z hz
  exact pending.coord z (Merger.Physical.SharedHandle.Retained.payload_old old hz).2

theorem lower_ready :
    let c := v.pair.fork.lowerCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨c.regs,L⟩
      (inputsAt false v.leftBlock.lines v.rightBlock.lines)
      v.pair.fork.childDir c.l c.r c.a c.b c.entries :=
  pending.caches v.pair.lower_ready (fun _ hi => List.mem_append_left _ hi)

theorem upper_ready :
    let c := v.pair.fork.upperCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨c.regs,L⟩
      (inputsAt false (v.leftBlock.lines∪v.rightBlock.lines) ∅)
      v.pair.fork.topDir c.l c.r c.a c.b c.entries :=
  pending.caches v.pair.upper_ready (fun _ hi => List.mem_append_right _ hi)

end Dormant

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
