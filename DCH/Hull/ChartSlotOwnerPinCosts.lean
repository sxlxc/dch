module

public import DCH.Hull.ChartSlotOwnerPinEnter
import Mathlib.Tactic

/-! The primary charge of the tagged journal covers both the exact checked erasure and the local chunk repair. No visibility search is charged to the report. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open Kinetic.ChainTree JoinDelete BlockState

theorem primary_part (x : Head rep h) (own : x.Owned) (i : Address)
    (z : Deletion rep h) (raw : (x.erase hs own i).ret=some z) :
    ((BlockState.primary hs).erase (x.blocks.get z.slot) z.point).time ≤ (x.erase hs own i).time := by
  unfold Head.erase at raw ⊢
  split at raw
  · contradiction
  next cell hit =>
    split at raw
    · obtain rfl := Option.some.inj raw
      rename_i live
      simp only [live,↓reduceDIte,Outer.erase]
      omega
    · contradiction

theorem catalog_part (x : Catalog.Store rep h) (own : x.head.Owned)
    (i : Address) (size : ℕ) (z : Catalog.Removed rep h)
    (raw : (x.head.erase hs own i).ret=some z.primary)
    (seen : z.primary.hit=true) :
    (x.head.erase hs own i).time +
      (Catalog.update (x.chunks.get z.primary.slot) x.fresh size z.primary.point z.primary.exposed).time ≤
      (x.remove hs size own i).time := by
  simp only [Catalog.Store.remove,raw,seen,↓reduceIte]
  omega

theorem visible_costs (v : Tagged hs hp j) (p : Point) (big live) (seen : Visible v p live) :
    let r := Slot.target v p live
    let b := v.data.frame.epoch.head.blocks.get r
    ((BlockState.primary hs).erase b p).time+(localPatch v p live).time ≤
      (Journal.emitErase v p big live).primary := by
  let k := checkedRun (v.data.hit p) (v.data.LiveHit p) (v.data.actual_hit p live)
  let f := v.data.frame
  let z := f.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨raw,_,_⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2
    k.ret.1.1 z.data z.returned
  have hit : z.data.primary.hit=true := by rw [z.hit,k.ret.2.2.2];exact seen
  have prior := primary_part f.epoch.head f.epoch.valid.2.2 k.ret.1.1 z.data.primary raw
  have last := catalog_part f.store f.epoch.valid.2.2 k.ret.1.1 (rankBudget j) z.data raw hit
  have sum := (Nat.add_le_add_right prior _).trans last
  rw [z.exposed,z.slot,z.line,k.ret.2.2.2] at sum
  exact sum

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
