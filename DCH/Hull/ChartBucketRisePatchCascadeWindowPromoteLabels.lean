module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteFinal
import Mathlib.Tactic

/-! Transport labels through ticket creation, the owner repin pass and the historical liveness write. -/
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

variable {f : Point → ℕ} {held : Rows 6} {slot : Word}

theorem Marked.retarget (old : Marked v g book)
    (ext : Preserves book held) (same : ∀q∈v.book.domain,f q=g q)
    (planted : Planted f X slot held mid) (install : Installed d w p f mid next) :
    Marked v f next := by
  obtain ⟨_,_,stamp⟩ := install
  intro i hi b hb
  have names (q) (hq : q∈b.points) : f q=g q := by
    apply same
    apply live_tickets v
    apply member (r:=i)
    unfold chain;rw [←(v.data.frame.valid _).1]
    exact List.mem_flatMap.mpr ⟨b,hb,hq⟩
  constructor
  intro q hq
  rw [names _ hq,names _ b.last_mem]
  obtain ⟨row,rd,hit⟩ := (old _ hi _ hb).label q hq
  obtain ⟨a,now,keep⟩ := planted.preserve (ext _ _ rd)
  obtain ⟨y,found,still⟩ := stamp.keep now
  exact ⟨y,found,(still 3 (by decide)).trans ((keep 3 (by decide)).trans hit)⟩

abbrev piecesAt (v : Tagged hs hp j) (r : Route (epochHeight j)) :=
  sequence (v.data.frame.chunks.get r)

theorem Marked.add (old : Marked v g book)
    (pick : Carried v p big room fresh r)
    (dir : Directory c g book frame (v.add p big room fresh).ret.data.live)
    (edit : Change book next (((piecesAt (v.add p big room fresh).ret r).flatMap Piece.points).map g))
    (labels : ∀piece∈piecesAt (v.add p big room fresh).ret r,Labelled g next piece)
    (active : r∈(v.add p big room fresh).ret.data.frame.epoch.head.ranks.flatten) :
    Marked (v.add p big room fresh).ret g next := by
  let a := (v.add p big room fresh).ret
  intro i hi b hb
  by_cases same : i=r
  · subst i;exact labels _ hb
  have mem (q) (hq : q∈b.points) : q∈chain a i := by
    unfold chain;rw [←(a.data.frame.valid _).1]
    exact List.mem_flatMap.mpr ⟨b,hb,hq⟩
  have born (q) (hq : q∈(piecesAt a r).flatMap Piece.points) : q∈chain a r := by
    unfold chain;rw [←(a.data.frame.valid _).1];exact hq
  obtain ⟨u,hu,tree⟩ := (promotion pick).2 i hi same
  rw [tree] at hb
  refine (old u hu b hb).kept dir edit (fun y hy => member (mem y hy))
    (fun y hy => member (born y hy)) ?_
  intro y hy h
  exact same (unique active hi (born y h) (mem y hy))

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
