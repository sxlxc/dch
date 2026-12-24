module

public import DCH.Hull.ChartSlotPublishRestore
import Mathlib.Tactic

/-! One run registers the line, promotes the new block, records the owners and emits the complete command list. The incidence state still refers to the pre-dispatch index. -/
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


def registeredInsert : Code39 := .seq 0 Lines.openLine (Owner.publishPinned.bank 2)

set_option maxRecDepth 4096 in
theorem registeredInsert_with (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {before after : Shape j} (step : Carries v p big room fresh_ before after)
    (kept : before d db m H)
    (ok : Placed c v d db ids s m w H mate r book g) (input : Ticket c v.book s w book p a) :
    let y := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    ∃u b t k z K mate' d' e js held next frame f,
      let conf := withBook b y.book
      let row := ensureRow conf p r
      registeredInsert.Runs s t (2169*(j+1)+80075*job.primary+1583) (s.size+334*job.primary+35) ∧
      after d' e k K ∧ WithLinks conf y d' e js t k z K mate' (some row) next f v.data.idx.db.links ∧
      Writer.Ready conf (fixedRows K z mate') row (t.reg 19) job.journal.ret ∧ t.reg 38=s.reg 38 ∧
      Spared H w mate K z mate' ∧ db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      (∀q∈v.book.domain,f q=g q) ∧
      Lines.Change c b s.heap u v.data.idx.db.links a (y.book.tag p) p ∧
      Lines.Extension s.heap book held ∧ Lines.Cells b y.book u held f ∧
      u=w ∪ (held ∪ frame) ∧ w.Disjoint (held ∪ frame) ∧ held.Disjoint frame ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      ∃i,i∈y.data.frame.epoch.head.ranks.flatten ∧
        ∃q : Root d' K (y.data.frame.epoch.head.blocks.get i).lines (content k e i).block,
          Owner.Planted f q.cells (.ptr (e.addr i)) held next := by
  obtain ⟨u,b,held,frame,f,start,ready,change,ext,same,ptr⟩ :=
    admit_runs v p big room fresh_ ok input
  obtain ⟨l,k,z,K,mate',d',e,js,next,go,layout,heap,split_,dis,kept,grow,base,
      _,_,cert,queue,position,i,live,q,redirect⟩ :=
    Owner.publishPinned_with v p big room fresh_ step kept (desk u) ready.layout ready.heap ready.split
      ready.apart ready.old ready.directory ready.x ready.y_ ready.arg ready.handle ready.active ready.tag
  let t : Bench := l.extend (u.extra (R:=37) (K:=2))
  have bank := Owner.publishPinned.bank_runs (u.extra (R:=37) (K:=2)) go
  unfold desk at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 start bank
  have restored : desk t=l := Store.base_extend _ _
  have before := preserves_frame ready.heap ready.split ready.apart
  have after := preserves_frame heap split_ dis
  have live' : Preserves next l.heap := by
    rw [heap]
    exact Writer.preserve (First.retain _ _) (First.recover split_)
  have cells := restore_cells ready.cells ready.stored before after live' redirect
  have cap := start.output_size
  refine ⟨u.heap,b,t,k,z,K,mate',d',e,js,held,next,frame,f,
    full.mono (by omega) ?_,cert,⟨?_,ready.tag,.inr ready.count,?_,?_,?_,position,cells,
      restore_stored ready.stored after,ok.names.insert ok.tag change⟩,queue,ptr,kept,grow,base,same,change,ext,?_,
    ready.heap,ready.split,ready.apart,heap,split_,dis,i,live,q,redirect⟩
  · change max _ (u.size+_+_)≤_
    omega
  · rw [restored];exact layout
  · change Preserves z l.heap
    rw [heap];exact First.retain _ _
  · intro r hr mem
    exact split_ _ hr (Finmap.mem_union.mpr (.inr
      (Finmap.mem_keys.mp (IntervalTree.BucketMemory.Native.storage_live ready.stored.registry mem))))
  · exact ((Finmap.disjoint_union_right ..).mp split_).1
  · refine ⟨ready.cells.kept,ready.cells.apart,?_⟩
    intro q hq
    obtain ⟨on_,to_,from_⟩ := ready.cells.all_ q hq
    exact ⟨on_,to_,from_⟩

set_option maxRecDepth 4096 in
theorem registeredInsert_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (ok : Placed c v d db ids s m w H mate r book g) (input : Ticket c v.book s w book p a) :
    let y := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    ∃u b t k z K mate' d' e js held next frame f,
      let conf := withBook b y.book
      let row := ensureRow conf p r
      registeredInsert.Runs s t (2169*(j+1)+80075*job.primary+1583) (s.size+334*job.primary+35) ∧
      WithLinks conf y d' e js t k z K mate' (some row) next f v.data.idx.db.links ∧
      Writer.Ready conf (fixedRows K z mate') row (t.reg 19) job.journal.ret ∧ t.reg 38=s.reg 38 ∧
      Spared H w mate K z mate' ∧ db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      (∀q∈v.book.domain,f q=g q) ∧
      Lines.Change c b s.heap u v.data.idx.db.links a (y.book.tag p) p ∧
      Lines.Extension s.heap book held ∧ Lines.Cells b y.book u held f ∧
      u=w ∪ (held ∪ frame) ∧ w.Disjoint (held ∪ frame) ∧ held.Disjoint frame ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      ∃i,i∈y.data.frame.epoch.head.ranks.flatten ∧
        ∃q : Root d' K (y.data.frame.epoch.head.blocks.get i).lines (content k e i).block,
          Owner.Planted f q.cells (.ptr (e.addr i)) held next :=
  by
  obtain ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,_,post⟩ :=
    registeredInsert_with v p big room fresh_ (carries_any v p big room fresh_) trivial ok input
  exact ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,post⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
