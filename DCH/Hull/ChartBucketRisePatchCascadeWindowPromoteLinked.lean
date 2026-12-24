module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteRank
import Mathlib.Tactic

/-! Restore the controller's registered owner representation and low registers after writing chunk labels. -/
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

open Buckets.Stream (Input)
variable {prefix_ : List SCall} {owner : List ℕ} {rows : Rows 6}
  {room : v.data.count+1≤2^(j+1)} {fresh : p∉v.data.live}

open Buckets
open Buckets.Lines (Bench)
variable {u bench : Bench} {ln : Lines.Links}

theorem Change.linked
    (ok : WithLinks c v d db ids u m w H mate (some fb) book g ln)
    (eq : u.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (off : book.Disjoint frame)
    (lay : Layout next w frame (desk bench)) (same : saved (desk u) (desk bench))
    (count : bench.reg 37=u.reg 37) (edit : Change book next is) :
    WithLinks c v d db ids bench m w H mate (some fb) next g ln := by
  obtain ⟨stored,_⟩ := Lines.project ok.stored eq ok.off ok.cells.apart
  obtain ⟨heap,away,free⟩ := lay.assemble
  change bench.heap=w ∪ (next ∪ frame) at heap
  have keep := preserves_frame heap away free
  have owners : Preserves next bench.heap := by
    rw [heap];exact Writer.preserve (First.retain _ _) (First.recover away)
  have empty : Planted g [] .nil book book :=
    ⟨rfl,fun _ _ => rfl,fun _ h => nomatch h⟩
  have links := restore_links ok.cells stored (preserves_frame eq dis off) keep owners empty edit
  have pins := pins_preserved ok.old edit
  have hold : Saved (ports (desk u)) (ports (desk bench)) :=
    ⟨same 5 (by decide) (by decide),same 10 (by decide) (by decide),
      same 12 (by decide) (by decide),same 13 (by decide) (by decide),same 14 (by decide) (by decide)⟩
  have rel : Release w ((desk bench).reg 25) := by
    rw [same 25 (by decide) (by decide)];exact ok.layout.ranks.release
  have ready := Solo.extend_layout ok.layout (fun _ _ h => h) rel hold
    (same 35 (by decide) (by decide)) (same 36 (by decide) (by decide))
  refine ⟨ready,ok.tag,count.symm ▸ ok.count,?_,ok.off,((Finmap.disjoint_union_right ..).mp away).1,
    pins,links,restore_stored stored keep,ok.names⟩
  rw [heap];exact First.retain _ _

theorem promote_linked {start : Blocks.Work} {e : Slot.Table (epochHeight j)}
    {js : List ℕ} {header : Rows 6}
    (old : Marked v g book)
    (state : Blocks.State v db ids start m)
    (ok : WithLinks c (v.add p big room fresh).ret d e js u header w H mate (some fb) book g ln)
    (eq : u.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (off : book.Disjoint frame)
    (queue : Writer.Ready c (fixedRows H w mate) fb (u.reg 19)
      (Journal.emitAdd v p big room fresh).journal.ret) :
    let a := (v.add p big room fresh).ret
    let cost := (Journal.emitAdd v p big room fresh).primary
    ∃t k keys,(promote.bank 2).Runs u t (44*cost+115) u.size ∧
      WithLinks c a d e js t header w H mate (some fb) k g ln ∧
      t.heap=w ∪ (k ∪ frame) ∧ w.Disjoint (k ∪ frame) ∧ k.Disjoint frame ∧
      Change book k keys ∧ Marked a g k ∧ t.reg 19=u.reg 19 ∧ t.reg 38=u.reg 38 := by
  obtain ⟨_,read⟩ := Lines.project ok.stored eq ok.off ok.cells.apart
  have dir := Solo.directory ok read (live_tickets _)
  obtain ⟨a,k,keys,run,lay,edit,labels,regs⟩ :=
    promote_rank (s:=desk u) old state dir (Layout.opened eq dis off)
      queue (PairPage.mask_keep _ _)
  let t := a.extend (u.extra (R:=37) (K:=2))
  have bank := promote.bank_runs (u.extra (R:=37) (K:=2)) run
  unfold desk at bank
  rw [Store.extend_base] at bank
  have ee : desk t=a := Store.base_extend _ _
  obtain ⟨heap,away,free⟩ := lay.assemble
  have out := edit.linked (bench:=t) ok eq dis off (ee.symm ▸ lay) (ee.symm ▸ regs) rfl
  exact ⟨t,k,keys,bank,out,heap,away,free,edit,labels,regs 19 (by decide) (by decide),rfl⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
