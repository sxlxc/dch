module

public import DCH.Hull.ChartSlotArchiveExpand
import Mathlib.Tactic

/-! A promotion may keep the complete historical set or a current set with no postponed deletions. -/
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

/-- Two proofs of the same physical program. A current forest may use
the functional blocks directly, a postponed one uses the archived inputs. -/
inductive ArchiveStep (v : Tagged hs hp j) (p : Point) (big : 256≤j)
    (room : v.data.count+1≤2^(j+1)) (fresh_ : p∉v.data.live) :
    Archived rep j → Archived rep j → Prop where
  | current : ArchiveStep v p big room fresh_ (original v) (original (v.add p big room fresh_).ret)
  | archived {past : Archived rep j} (new_ : Fresh v past p) :
      ArchiveStep v p big room fresh_ past (Historical.after v past p big room fresh_)

set_option maxRecDepth 4096 in
theorem registeredAdvance (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {target : Archived rep j} (promote : ArchiveStep v p big room fresh_ past target)
    (forest : ArchivedForest v past d db m H) (marks : ArchiveMarks v past d w H mate book g)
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
      ArchiveMarks y target d' z K mate' next f := by
  cases promote with
  | current =>
    have carry : Carries v p big room fresh_ (Cover v) (Cover (v.add p big room fresh_).ret) := by
      intro d db ids m w frame H mate c prior s wait eq dis cards x y arg handle active
      exact Grove.packed_entry_fresh v p big room fresh_ prior s wait eq dis cards x y arg handle active
    obtain ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,trees,out,queue,pointer,spare,
      grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,latched,_⟩ :=
      registeredMarked_with v p big room fresh_ carry forest.2 (marks.latched forest.1) ok input
    exact ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,⟨Postponed.start _,trees⟩,out,
      queue,pointer,spare,grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,latched.marks out⟩
  | archived new_ =>
    obtain ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,trees,out,queue,pointer,spare,
      grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,latched,links,i,hi,q,mid,planted,installed⟩ :=
      registeredMarked_with v p big room fresh_ (Historical.carries d new_ big room fresh_)
        ⟨rfl,forest⟩ (marks.latched forest.1) ok input
    obtain ⟨_,_,active⟩ := ok.layout.ranks
    exact ⟨u,b,t,k,z,K,mate',d',e,js,held,next,frame,f,run,trees.1,out,
      queue,pointer,spare,grow,base,same,change,ext,cells,eq,free,apart,heap,split_,dis,
      marks.expand active.state forest p big room fresh_ trees links spare ext.preserve same
        planted installed latched out new_⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
