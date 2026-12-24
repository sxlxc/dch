module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteLinked
import Mathlib.Tactic

/-! The registered insertion leaves the chunk marker invariant ready for an unrestricted local deletion. -/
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


open Grove Grove.Historical

set_option maxRecDepth 4096 in
theorem beforeLabels (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {target : Archived rep j} (promote : ArchiveStep v p big room fresh_ past target)
    (forest : ArchivedForest v past d db m H) (marks : ArchiveMarks v past d w H mate book g)
    (labels : Owner.Marker.Marked v g book)
    (ok : Placed c v d db ids s m w H mate r book g) (input : Ticket c v.book s w book p a) :
    let y := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    ∃u b t k z K mate' d' e js held next frame f,
      let conf := withBook b y.book
      let row := ensureRow conf p r
      registeredMarked.Runs s t (2169*(j+1)+80075*job.primary+1598) (s.size+334*job.primary+35) ∧
      ArchivedForest y target d' e k K ∧ WithLinks conf y d' e js t k z K mate' (some row) next f v.data.idx.db.links ∧
      Writer.Ready conf (fixedRows K z mate') row (t.reg 19) job.journal.ret ∧ t.reg 38=s.reg 38 ∧
      Spared H w mate K z mate' ∧ db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      (∀q∈v.book.domain,f q=g q) ∧
      Lines.Change c b s.heap u v.data.idx.db.links a (y.book.tag p) p ∧
      Lines.Extension s.heap book held ∧ Lines.Cells b y.book u held f ∧
      u=w ∪ (held ∪ frame) ∧ w.Disjoint (held ∪ frame) ∧ held.Disjoint frame ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      ArchiveMarks y target d' z K mate' next f ∧ Owner.Marker.Marked v f next := by
  cases promote with
  | current =>
    have carry : Carries v p big room fresh_ (Cover v) (Cover (v.add p big room fresh_).ret) := by
      intro d db ids m w frame H mate c prior s wait eq dis cards x y arg handle active
      exact Grove.packed_entry_fresh v p big room fresh_ prior s wait eq dis cards x y arg handle active
    obtain ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,trees,out,queue,pointer,spare,
      grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,latched,_,i,hi,q,mid,planted,installed⟩ :=
      registeredMarked_with v p big room fresh_ carry forest.2 (marks.latched forest.1) ok input
    exact ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,⟨Postponed.start _,trees⟩,out,
      queue,pointer,spare,grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,latched.marks out,
      labels.retarget ext.preserve same planted installed⟩
  | archived new_ =>
    obtain ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,trees,out,queue,pointer,spare,
      grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,latched,links,i,hi,q,mid,planted,installed⟩ :=
      registeredMarked_with v p big room fresh_ (Historical.carries d new_ big room fresh_)
        ⟨rfl,forest⟩ (marks.latched forest.1) ok input
    obtain ⟨_,_,active⟩ := ok.layout.ranks
    exact ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,trees.1,out,
      queue,pointer,spare,grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,
      marks.expand active.state forest p big room fresh_ trees links spare ext.preserve same
        planted installed latched out new_,labels.retarget ext.preserve same planted installed⟩

def registeredWindow : Lines.Code39 := .seq 0 registeredMarked (Owner.Marker.promote.bank 2)

set_option maxRecDepth 4096 in
theorem registeredWindow_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {target : Archived rep j} (promote : ArchiveStep v p big room fresh_ past target)
    (forest : ArchivedForest v past d db m H) (marks : ArchiveMarks v past d w H mate book g)
    (labels : Owner.Marker.Marked v g book)
    (ok : Placed c v d db ids s m w H mate r book g) (input : Ticket c v.book s w book p a) :
    let y := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    ∃u b t k z K mate' d' e js held next frame f,
      let conf := withBook b y.book
      let row := ensureRow conf p r
      registeredWindow.Runs s t (2169*(j+1)+80119*job.primary+1714) (s.size+334*job.primary+35) ∧
      ArchivedForest y target d' e k K ∧ WithLinks conf y d' e js t k z K mate' (some row) next f v.data.idx.db.links ∧
      Writer.Ready conf (fixedRows K z mate') row (t.reg 19) job.journal.ret ∧ t.reg 38=s.reg 38 ∧
      Spared H w mate K z mate' ∧ db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      (∀q∈v.book.domain,f q=g q) ∧
      Lines.Change c b s.heap u v.data.idx.db.links a (y.book.tag p) p ∧
      Lines.Extension s.heap book held ∧ Lines.Cells b y.book u held f ∧
      u=w ∪ (held ∪ frame) ∧ w.Disjoint (held ∪ frame) ∧ held.Disjoint frame ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      ArchiveMarks y target d' z K mate' next f ∧ Owner.Marker.Marked y f next := by
  obtain ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,trees,out,queue,pointer,spare,
    grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,flags,old⟩ :=
    beforeLabels v p big room fresh_ promote forest marks labels ok input
  obtain ⟨_,_,active⟩ := ok.layout.ranks
  obtain ⟨a,after,keys,step_,result,heap_,away,sep,edit,marked,head_,ptr⟩ :=
    Owner.Marker.promote_linked (v:=v) (p:=p) (big:=big) (room:=room) (fresh:=fresh_)
      old active.state out heap split_ dis queue
  have full := Routine.seq_runs 0 run step_
  have size := run.output_size
  refine ⟨u,b,a,k,z,K,mate',d',e,js,held,after,frame,f,full.mono (by omega) (by omega),trees,result,
    ?_,ptr.trans pointer,spare,grow,base,same,change,ext,cells,eq,free,apart,heap_,away,sep,edit.archive flags,marked⟩
  rw [head_];exact queue

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
