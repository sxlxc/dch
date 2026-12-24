module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowSuffix
import Mathlib.Tactic

/-! Locate the precise retiring interval in the pre-update chart. -/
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

open ChainTree

def Marked (v : Tagged hs hp j) (g : Point → ℕ) (book : Rows 6) :=
  ∀r∈v.data.frame.epoch.head.ranks.flatten,
    ∀b∈sequence (v.data.frame.chunks.get r),Labelled g book b

abbrev priorPtr (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (g : Point → ℕ) (book : Rows 6) :=
  wordAt (address g book) (update v p live).left

theorem initial (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (lay : Layout book w frame s) (old : Pins v db g book m H d)
    (dir : Directory c g book frame v.data.live) (marks : Marked v g book)
    (arg : s.reg 33=incidence c p) (seen : Visible v p live)
    (patch : PatchAt (removedLines v p live) p (rankBudget j) (update v p live) before after_) :
    let z := update v p live
    ∃a,locate.Runs (savedRanks s) a (22*lineCount z.retired+46) s.size ∧ fixed (savedRanks s) a ∧
      a.reg 0=priorPtr v p live g book ∧ a.reg 5=.scalar (lineCount z.retired) ∧
      Writer.PointsOn (packedRows H mate) c w (a.reg 4) (z.retired.flatMap Piece.points++after_) := by
  obtain ⟨_,_,state⟩ := ok.ranks
  have hr := Slot.target_active v p live
  obtain ⟨_,⟨r⟩⟩ := state.roots _ hr
  have pins : PinnedAt g book r := by
    intro x hx
    obtain ⟨row,rd,_,ptr⟩ := old _ hr r x hx
    exact ⟨row,rd,ptr⟩
  have valid := v.data.frame.valid (Slot.target v p live)
  have tape := tagged_tape lay state.start.data.heap r pins dir
    (fun _ h => member (r:=Slot.target v p live) h) ok.points valid.1 (marks _ hr)
  obtain ⟨row,rd,ptr⟩ := dir.origins p live
  have ticket : Linked s.heap (s.reg 33) 3 (.ptr (g p)) :=
    ⟨_,_,arg,lay.resident rd,ptr⟩
  obtain ⟨inside,region⟩ := find_region valid seen tape ticket v.data.frame.fresh (revealed v p live)
  obtain ⟨a,run,keep,prev,first,count⟩ := locate_runs (s:=savedRanks s) region
  refine ⟨a,run,keep,prev,count,?_⟩
  have src := suffix state.start.data.heap r pins
    (fun _ h => ok.points _ (member (r:=Slot.target v p live) h))
    (patch.source.trans (List.append_assoc _ _ _))
  change p∈(update v p live).retired.flatMap Piece.points at inside
  change a.reg 4=startAt (address g book) ((update v p live).retired.flatMap Piece.points) at first
  rw [first]
  cases e : (update v p live).retired.flatMap Piece.points with
  | nil => rw [e] at inside;cases inside
  | cons x xs => rw [e] at src;exact src

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
