module

public import DCH.Hull.ChartSlotArchiveMarks
import Mathlib.Tactic

/-! Recover the exact flags read by the PM cleanup loop from the permanent archive and the current registry. -/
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

theorem Latched.marks (old : Latched v d w book g)
    (lay : WithLinks c v d db ids s m w H mate r book g ln) :
    ArchiveMarks v (Grove.original v) d w H mate book g := by
  intro i _ q hq
  have h : q∈v.data.live := Lifted.slot_subset v.data.frame i hq
  obtain ⟨_,u,a,rd,ptr,⟨_,card,hit,_,_,_,to_⟩,off⟩ := lay.layout.points q h
  obtain ⟨_,_,row,owner,back⟩ := lay.cells.all_ q (live_tickets _ q h)
  obtain ⟨b,z,base,read_,eq⟩ := old q h
  cases Option.some.inj (rd.symm.trans base)
  cases Option.some.inj (owner.symm.trans read_)
  refine ⟨u,a,card,row,rd,ptr,hit,off,owner,?_,fun _ => h,fun _ => eq.trans ptr⟩
  rw [back,Lines.name,←lay.tag]
  exact to_

theorem ArchiveMarks.flags (marks : ArchiveMarks v past d w H mate book g)
    (post : Grove.Postponed v past)
    (lay : WithLinks c v d db ids s m w H mate r book g ln)
    (heap : s.heap=w ∪ frame)
    {i : Route (epochHeight j)} (hi : i∈v.data.frame.epoch.head.ranks.flatten) :
    Grove.Cleanup.Flags d H mate w frame v.data.live (past i).lines := by
  intro q hq
  obtain ⟨base,a,card,row,rd,ptr,read_,off,owner,link,alive⟩ := marks i hi q hq
  obtain ⟨on_,⟨line,desc,back,_⟩,u,found,id⟩ := lay.cells.all_ q (post.known i hi _ hq)
  cases Option.some.inj (owner.symm.trans found)
  have site (a : ℕ) (row : Slot.Row) (read : s.heap.lookup a=some row) (nl : a∉w) :
      frame.lookup a=some row := by
    rw [heap,Finmap.lookup_union_right nl] at read
    exact read
  have cell : g q∉w := fun h => lay.apart _ h (Finmap.mem_of_lookup_eq_some owner)
  exact ⟨base,a,card,Lines.name c v.book q,line,g q,row,rd,ptr,read_,off,
    link.trans id,site _ _ desc (fun h => lay.off _ h (loc_mem _ on_ none)),
    back,site _ _ (lay.cells.kept _ _ owner) cell,alive⟩

theorem ArchiveMarks.target (marks : ArchiveMarks v past d w H mate book g)
    (post : Grove.Postponed v past)
    (lay : WithLinks c v d db ids s m w H mate r book g ln)
    (heap : s.heap=w ∪ frame) (p : Point) (live : p∈v.data.live) :
    Grove.Cleanup.Flags d H mate w frame v.data.live ((past (Slot.target v p live)).lines.erase p) :=
  fun q hq => marks.flags post lay heap (Slot.target_active v p live) q (Finset.mem_of_mem_erase hq)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
