module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteLabels
import Mathlib.Tactic

/-! Read the journal length bound and run the last publication marker pass over a pinned rank. -/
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

variable {evidence : Prop} {ρ : Word}

open ChainTree
variable {r : Route (epochHeight j)} {mid : Rows 6}

open Buckets.Stream (Input)
variable {prefix_ : List SCall} {owner : List ℕ} {rows : Rows 6}
  {room : v.data.count+1≤2^(j+1)} {fresh : p∉v.data.live}

theorem queue_length (v : Tagged hs hp j) (p : Point) (big room fresh) :
    let job := Journal.emitAdd v p big room fresh
    job.journal.ret.length ≤ job.primary+2 := by
  have bound (cs : List Native.Change) : cs.length≤(cs.map Writer.volume).sum := by
    induction cs with
    | nil => exact le_rfl
    | cons x xs ih => simp only [List.length_cons,List.map_cons,List.sum_cons,Writer.volume];omega
  dsimp only
  rw [←Native.queue_meaning v p big room fresh,List.length_map]
  exact (bound _).trans (Writer.queue_volume v p big room fresh)

set_option maxRecDepth 4096 in
theorem promote_rank {start : Blocks.Work}
    (old : Marked v g book)
    (state : Blocks.State v db ids start m)
    (dir : Directory c g book frame (v.add p big room fresh).ret.data.live)
    (lay : Layout book w frame s)
    (queue : Writer.Ready c rows fb (s.reg 19) (Journal.emitAdd v p big room fresh).journal.ret)
    (read : Preserves rows w) :
    let a := (v.add p big room fresh).ret
    let cost := (Journal.emitAdd v p big room fresh).primary
    ∃t k keys,promote.Runs s t (44*cost+115) s.size ∧
      Layout k w frame t ∧ Change book k keys ∧ Marked a g k ∧ saved s t := by
  let a := (v.add p big room fresh).ret
  obtain ⟨r,pick⟩ := carried v p big room fresh
  obtain ⟨active,bound⟩ := price v p big room fresh state pick
  obtain ⟨prefix_,last,eq⟩ := (promotion pick).1
  have limit := queue_length v p big room fresh
  dsimp only at limit
  rw [eq,List.length_append,List.length_singleton] at limit
  rw [eq] at queue
  have flat : (piecesAt a r).flatMap Piece.points=chain a r := (a.data.frame.valid r).1
  have here (q) (hq : q∈(piecesAt a r).flatMap Piece.points) := member (v:=a) (r:=r) (flat ▸ hq)
  have unique_ : ((piecesAt a r).flatMap Piece.points).Nodup := by
    rw [flat]
    exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  obtain ⟨t,k,run,out,edit,labels,saved_⟩ := promote_runs lay queue read
    (fun q hq => ⟨dir.origins q (here q hq),dir.allocated q (here q hq)⟩)
    (unique_.map_on (fun _ hx _ hy h => dir.distinct (here _ hx) (here _ hy) h))
  have count : lineCount (piecesAt a r)≤(Journal.emitAdd v p big room fresh).primary+2 := by
    rw [lineCount,flat];exact bound
  refine ⟨_,_,_,run.mono ?_ le_rfl,out,edit,old.add pick dir edit labels active,saved_⟩
  change 9*prefix_.length+35*lineCount (piecesAt a r)+27≤_
  omega

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
