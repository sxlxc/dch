module

public import DCH.Hull.ChartSlotArchiveInstall
import Mathlib.Tactic

/-! The stamped owner remains bound to the correct card after promotion. The two owner pin writes preserve that binding even when they touch the same row. -/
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

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}

theorem Latched.more (old : Latched v d w book g)
    (cards : Preserves w z) (keep : Preserves book book') (same : ∀q∈v.book.domain,f q=g q) :
    Latched v d z book' f := by
  intro q hq
  obtain ⟨base,row,rd,hit,eq⟩ := old q hq
  rw [same _ (live_tickets _ q hq)]
  exact ⟨_,_,cards _ _ rd,keep _ _ hit,eq⟩

theorem Latched.add (old : Latched v d w book g)
    (p : Point) (big room fresh_) {held : Rows 6} {cs : List Merger.Physical.Cell} {link : Word}
    (cards : ∀q∈v.data.live,Paired c H w mate d q)
    (edit : Owner.Planted g cs link book held)
    (links : CardLinks H w z)
    (stamp : Owner.Installed d' z p g held book')
    (same : ∀q∈v.data.live,d'.base q=d.base q)
    (distinct : Set.InjOn g ↑(v.add p big room fresh_).ret.data.live) :
    Latched (v.add p big room fresh_).ret d' z book' g := by
  have ids : (v.add p big room fresh_).ret.data.live=Insert.insert p v.data.live :=
    (v.data.frame.add p big room fresh_).geometry
  obtain ⟨base,rd,st⟩ := stamp
  intro q hq
  rw [ids] at hq distinct
  rcases Finset.mem_insert.mp hq with rfl|hit
  · obtain ⟨row,found,mark⟩ := st.get
    exact ⟨base,row,rd,found,mark⟩
  have away : g q≠g p := fun eq => fresh_ ((distinct (Finset.mem_insert_of_mem hit)
    (Finset.mem_insert_self ..) eq) ▸ hit)
  obtain ⟨before,row,read_,saved,mark⟩ := old q hit
  obtain ⟨stored,valid,after⟩ := links _ (cards _ hit).live _ read_
  obtain ⟨u,at_,kept⟩ := edit.preserve saved
  rw [same q hit]
  exact ⟨stored,u,valid,(st.outside away).trans at_,(kept 2 (by decide)).trans (mark.trans after.symm)⟩

theorem Latched.preserve (old : Latched v d w book g) (ext : Preserves w z) :
    Latched v d z book g :=
  old.more ext (fun _ _ e => e) (fun _ _ => rfl)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
