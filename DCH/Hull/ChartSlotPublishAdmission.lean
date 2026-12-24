module

public import DCH.Hull.ChartSlotPublishPlaced
import Mathlib.Tactic

/-! Registration supplies the post-intern tag, all owner positions and all six rank handles needed to begin the promotion. -/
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


set_option maxRecDepth 4096 in
theorem admit_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (ok : Placed c v d db ids s m w H mate r book g) (input : Ticket c v.book s w book p a) :
    let y := (v.add p big room fresh_).ret
    ∃t b book' frame f,Lines.openLine.Runs s t 115 (s.size+5) ∧
      Admitted (withBook b y.book) v y d db ids t m w H mate r book' frame f p ∧
      Lines.Change c b s.heap t.heap v.data.idx.db.links a (y.book.tag p) p ∧
      Lines.Extension s.heap book book' ∧ (∀q∈v.book.domain,f q=g q) ∧ t.reg 38=s.reg 38 := by
  obtain ⟨row,rd,ex⟩ := input.row
  obtain ⟨t,b,go,add,registered,saved,handle,count,arg⟩ := Lines.openLine_runs (p:=p) s
    ok.stored input.ptr rd input.free input.x input.y ok.count ex input.prior
  let y := (v.add p big room fresh_).ret
  obtain ⟨book',f,cells,more,same⟩ :=
    add.accumulate ok.stored ok.cells input.free input.separate
  obtain ⟨frame,heap,apart,dis⟩ := Lines.partition (add.preserve ok.read input.outside)
    cells.kept (more.apart ok.read ok.apart)
  have free (i) (hi : i∈w) := add.apart i (Lines.included ok.read hi) (ok.off _ hi)
  obtain ⟨post,read⟩ := Lines.project registered heap free cells.apart
  have tag (q) (hq : q∈v.data.live) : (withBook b y.book).tag q=c.tag q := by
    rw [ok.tag]
    exact (v.book.intern_ok p).1.tag q (live_tickets _ q hq)
  have start := ok.layout.retag tag add.old (saved_handles saved) saved.top saved.bot
  have dir := cell_directory (T:=y.book) cells read (live_tickets y)
  refine ⟨t,b,book',frame,f,go,
    ⟨start,rfl,count,heap,apart,dis,pins_extend ok.old more.preserve same,dir,
      ?_,?_,saved.x.trans input.x,saved.y.trans input.y,arg,handle,add.after.active⟩,
    add,more,same,saved.ticket⟩
  · exact ⟨cells.kept,cells.apart,fun q hq => by
      obtain ⟨on_,to_,from_⟩ := cells.all_ q hq
      exact ⟨on_,to_,from_⟩⟩
  · exact ⟨post.registry,post.closed,post.bound⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
