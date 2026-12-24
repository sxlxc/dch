module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRegister
public import DCH.Hull.ChartSlotArchiveMarks
import Mathlib.Tactic

/-! The marker edit preserves the bidirectional line directory, ticket links and archive liveness state. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

variable {evidence : Prop} {ρ : Word}

open ChainTree
variable {r : Route (epochHeight j)} {mid : Rows 6}

open Buckets
open Buckets.Lines (Bench)
variable {T : TicketBook} {ln : Lines.Links} {h' : Rows 6} {link : Word}
  {fo : Option FallbackRow} {u bench : Bench} {slot : Word} {past : Grove.Archived rep j}

theorem restore_links (old : Lines.Cells c T h' book g) (stored : Lines.Stored c frame ln T)
    (before : Preserves frame h') (after : Preserves frame k) (store : Preserves next k)
    (more : Owner.Planted g X link book mid) (edit : Change mid next is) :
    Lines.Cells c T k next g := by
  refine ⟨store,?_,?_⟩
  · intro l hl
    apply old.apart l
    change l∈next.keys at hl
    rw [edit.same,more.keys] at hl;exact hl
  · intro q hq
    obtain ⟨active,⟨z,read,handle⟩,u,rd,back⟩ := old.all_ q hq
    have mem : Lines.name c T q∈frame.keys := stored.registry.loc_live none active
    obtain ⟨v,hr⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    have at_ := (after _ _ hr).trans ((before _ _ hr).symm.trans read)
    refine ⟨active,⟨z,at_,handle⟩,?_⟩
    obtain ⟨fresh,hit,kept⟩ := more.preserve rd
    obtain ⟨a,found,same⟩ := edit.keep _ _ hit
    exact ⟨a,found,(same 4 (by decide)).trans ((kept 4 (by decide)).trans back)⟩


theorem relink (ok : WithLinks c v d db ids u m w H mate fo book g ln)
    (cut : fo=some fb) (num : bench.reg 37=u.reg 37)
    (layout : Lift.Layout c (v.erase p big live).ret d db ids (desk bench) m z K nextMate (some fb))
    (old : u.heap=w ∪ (book ∪ frame)) (prior : w.Disjoint (book ∪ frame))
    (dis : book.Disjoint frame) (eq : bench.heap=z ∪ (next ∪ frame))
    (apart : z.Disjoint (next ∪ frame)) (free : next.Disjoint frame)
    (pins : Pins (v.erase p big live).ret db g next m K d)
    (change : Planted g X slot book mid) (edit : Change mid next is) :
    WithLinks c (v.erase p big live).ret d db ids bench m z K nextMate (some fb) next g ln := by
  obtain ⟨stored,_⟩ := Buckets.Lines.project ok.stored old ok.off ok.cells.apart
  have keep := preserves_frame eq apart free
  have owners : Preserves next bench.heap := by
    rw [eq];exact Writer.preserve (Buckets.First.retain _ _) (Buckets.First.recover apart)
  have cells := restore_links ok.cells stored (preserves_frame old prior dis) keep owners change edit
  refine ⟨layout,ok.tag,num.symm ▸ ok.count,?_,?_,((Finmap.disjoint_union_right ..).mp apart).1,
    pins,cells,restore_stored stored keep,cut ▸ ok.names⟩
  · rw [eq];exact Buckets.First.retain _ _
  intro i hi mem
  exact apart _ hi (Finmap.mem_union.mpr (.inr
    (IntervalTree.BucketMemory.Native.storage_live stored.registry mem)))


theorem Change.archive (edit : Change book next is)
    (marks : ArchiveMarks v past d w H mate book g) :
    ArchiveMarks v past d w H mate next g := by
  intro i hi q hq
  obtain ⟨base,a,card,row,rd,ptr,attached,off,owner,link,eq⟩ := marks i hi q hq
  obtain ⟨y,at_,same⟩ := edit.keep _ _ owner
  exact ⟨base,a,card,y,rd,ptr,attached,off,at_,link.trans (same 4 (by decide)).symm,
    by rw [same 2 (by decide)];exact eq⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
