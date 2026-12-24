module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowCollect
public import DCH.Hull.ChartSlotGroveTableRestore
import Mathlib.Tactic

/-! Launch a nonzero-rank deletion preserving the exact local retirement record. -/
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
  {z k : Rows 6} {u : Desk}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}
structure Routed (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (c : Config) (d : JoinDelete.Physical.Directory) (db : Slot.Table (epochHeight j))
    (ids : List ℕ) (m w k : Rows 6) (H : Rows 9) (mate : ℕ → ℕ) (fb : Fallback)
    (g : Point → ℕ) (book frame : Rows 6) (s : Desk)
    (evidence : Prop := Grove.Cover v d db m H) : Prop where
  path : Positive v p big live db m H d s
  keptImage : evidence
  ready : Lift.Layout c v d db ids s m k H mate (some fb)
  split : s.heap=k ∪ (book ∪ frame)
  apart : k.Disjoint (book ∪ frame)
  separated : book.Disjoint frame
  kept : Preserves w k
  pins : Pins v db g book m H d
  origin : Origin c g frame p
  input : s.reg 33=incidence c p
  marked : Marked v g book
  saved : Collected v p live g book c (fixedRows H k mate) (s.reg 34)

def routeTree : Code37 := .seq 0 collect (.seq 0 (Solo.reload.code 0) (openOccurrence.code 0))

theorem routeTree_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d)
    (dir : Directory c g book frame v.data.live) (marks : Marked v g book) (arg : s.reg 33=incidence c p)
    (seen : Visible v p live) (bottom : ¬rankZero v p live) {evidence : Prop} (cover : evidence) :
    let n := lineCount (update v p live).retired
    ∃t k,routeTree.Runs s t (62*n+143) (s.size+n+1) ∧
      Routed v p big live c d db ids m w k H mate fb g book frame t evidence := by
  have origin := dir.origins p live
  obtain ⟨b,k,push,heap,free,ext,ready,handle,_,_,stack⟩ :=
    collect_runs s ok eq dis apart old dir marks arg seen
  have lay : Layout book k frame b := Layout.opened heap free apart
  obtain ⟨x,run,hold,ptr⟩ := Solo.reload_runs v p live b ready lay old origin handle seen
  have size : x.size=b.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
  have input : x.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans handle
  obtain ⟨t,call,same,kept,entry⟩ := openOccurrence_runs v p live x (hold.reuse ready).ranks
    (hold.layout lay) old origin input ptr seen
  have use_ : Chosen x t := ⟨same,fun i h _ => kept i h⟩
  have pos : Positive v p big live db m H d t := ⟨seen,bottom,entry,traversal v p big live seen⟩
  have all_ := Routine.seq_runs 0 push (Routine.seq_runs 0 run call)
  have cap := push.output_size
  refine ⟨t,k,all_.mono (by omega) (by omega),pos,cover,use_.reuse (hold.reuse ready),
    same.trans (hold.heap.trans heap),free,apart,ext,old,origin,(kept 33 (by decide)).trans input,marks,?_⟩
  rw [kept 34 (by decide),hold.same 34 (by decide) (by decide)]
  exact stack

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
