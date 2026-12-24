module

public import DCH.Hull.ChartSlotArchiveStamp
import Mathlib.Tactic

/-! Clearing an owner marks exactly one vertex. The merger reads all other flags as before. The marks survive a hidden erasure and arbitrary physical pruning at the chosen root. -/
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

def Cleared (v : Tagged hs hp j) (past : Grove.Archived rep j) (p : Point)
    (d : JoinDelete.Physical.Directory) (w : Rows 6) (H : Rows 9) (mate : ℕ → ℕ)
    (book : Rows 6) (g : Point → ℕ) :=
  ∀i∈v.data.frame.epoch.head.ranks.flatten,
    ∀q∈(past i).lines,MarkedPoint d H w mate book g (v.data.live.erase p) q

theorem ArchiveMarks.clear (marks : ArchiveMarks v past d w H mate book g)
    (post : Grove.Postponed v past)
    (cells : Lines.Cells c v.book k book g) (live : p∈v.data.live)
    (edit : Stamp g p .nil book book') : Cleared v past p d w H mate book' g :=
  fun i hi q hq => (marks i hi q hq).cleared edit
    (fun ne eq => ne (cells.injective (post.known _ hi _ hq) (live_tickets v _ live) eq))

theorem Cleared.keep (marks : Cleared v past p d w H mate book g)
    (keep : Kept H w mate K z next) : Cleared v past p d z K next book g :=
  fun i hi q hq => (marks i hi q hq).kept keep

theorem Cleared.finish (marks : Cleared v past p d w H mate book g)
    (big : 256≤j) (live : p∈v.data.live) {new_ : Grove.Archived rep j}
    (shrinks : ∀i,(new_ i).lines⊆(past i).lines) :
    ArchiveMarks (v.erase p big live).ret new_ d w H mate book g := by
  unfold ArchiveMarks
  rw [(erase_order v p big live).1,erased_live]
  exact fun i hi q hq => marks i hi q (shrinks _ hq)

theorem Cleared.hidden (marks : Cleared v past p d w H mate book g)
    (big : 256≤j) (live : p∈v.data.live) (ext : Preserves w z) :
    ArchiveMarks (v.erase p big live).ret past d z H mate book g :=
  (marks.keep (outside_more ext H mate)).finish big live (fun _ => Finset.Subset.refl _)

theorem Cleared.update (marks : Cleared v past p d w H mate book g)
    (big : 256≤j) (live : p∈v.data.live) {new_ : Block rep}
    (sub : new_.lines⊆(past (Slot.target v p live)).lines.erase p) :
    ArchiveMarks (v.erase p big live).ret
      (Function.update past (Slot.target v p live) new_) d w H mate book g := by
  apply marks.finish
  intro i
  by_cases eq : i=Slot.target v p live
  · subst i;rw [Function.update_self];exact sub.trans (Finset.erase_subset ..)
  rw [Function.update_of_ne eq]

theorem Cleared.target (marks : Cleared v past p d w H mate book g)
    (post : Grove.Postponed v past)
    (lay : WithLinks c v d db ids s m w H mate r book g ln)
    (heap : s.heap=w ∪ frame) (live : p∈v.data.live) :
    Grove.Cleanup.Flags d H mate w frame v.data.live ((past (Slot.target v p live)).lines.erase p) := by
  intro q h
  obtain ⟨ne,hq⟩ := Finset.mem_erase.mp h
  have hi := Slot.target_active v p live
  obtain ⟨base,a,card,row,rd,ptr,read_,off,owner,link,alive⟩ := marks _ hi q hq
  obtain ⟨on_,⟨line,desc,back,_⟩,u,found,id⟩ := lay.cells.all_ q (post.known _ hi _ hq)
  cases Option.some.inj (owner.symm.trans found)
  have site (a : ℕ) (row : Slot.Row) (read : s.heap.lookup a=some row) (nl : a∉w) :
      frame.lookup a=some row := by
    rw [heap,Finmap.lookup_union_right nl] at read
    exact read
  have cell : g q∉w := fun h => lay.apart _ h (Finmap.mem_of_lookup_eq_some owner)
  exact ⟨base,a,card,Lines.name c v.book q,line,g q,row,rd,ptr,read_,off,
    link.trans id,site _ _ desc (fun h => lay.off _ h (loc_mem _ on_ none)),
    back,site _ _ (lay.cells.kept _ _ owner) cell,by simpa [ne] using alive⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
