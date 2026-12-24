module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowTrees
import Mathlib.Tactic

/-! Maintain all owner labels across visible deletion, including unchanged exterior pieces and untouched ranks. -/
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

theorem Labelled.planted (labels : Labelled g book piece) {slot : Word}
    (set_ : Planted g X slot book mid) : Labelled g mid piece := by
  constructor
  intro q hq
  obtain ⟨row,rd,hit⟩ := labels.label q hq
  obtain ⟨x,found,fields⟩ := set_.preserve rd
  exact ⟨x,found,(fields 3 (by decide)).trans hit⟩

theorem Labelled.kept {live_ : Finset Point} (labels : Labelled g mid piece)
    (dir : Directory c g book frame live_) (edit : Change mid next (ps.map g))
    (before : ∀q∈piece.points,q∈live_) (after : ∀q∈ps,q∈live_) (off : List.Disjoint piece.points ps) :
    Labelled g next piece := by
  constructor
  intro q hq
  have outside : g q∉ps.map g := by
    intro h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    obtain rfl := dir.distinct (after _ hp) (before _ hq) eq
    exact off hq hp
  obtain ⟨row,rd,hit⟩ := labels.label q hq
  exact ⟨row,(edit.outside _ outside).trans rd,hit⟩

theorem Marked.erase (marks : Marked v g book) (seen : Visible v p live)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (written : Written v p live db d K node g book mid)
    (edit : Change mid next (((update v p live).born.flatMap Piece.points).map g))
    (labels : ∀piece∈(update v p live).born,Labelled g next piece) :
    Marked (v.erase p big live).ret g next := by
  let z := update v p live
  let i := Slot.target v p live
  let a := (v.erase p big live).ret
  have active : i∈a.data.frame.epoch.head.ranks.flatten := by
    rw [show a=(v.erase p big live).ret from rfl,(erase_order v p big live).1]
    exact Slot.target_active v p live
  have target : a.data.frame.chunks.get i=z.tree := (at_target v p big live).trans (ite_eq_left seen)
  obtain ⟨_,_,_,_,_,_,set_⟩ := written
  obtain ⟨_,⟨L,R,old,now,_⟩,_⟩ := update_complete (v.data.frame.chunks.get i) (removedLines v p live)
    (rankBudget j) v.data.frame.fresh (Nat.add_pos_left (by decide) _)
    (v.data.frame.valid i) p seen (revealed v p live) rfl
  change sequence (v.data.frame.chunks.get i)=L++z.retired++R at old
  change sequence z.tree=L++z.born++R at now
  have flat : chain a i=L.flatMap Piece.points++z.born.flatMap Piece.points++R.flatMap Piece.points := by
    unfold chain
    rw [←(a.data.frame.valid i).1,target]
    change (sequence z.tree).flatMap Piece.points=_
    rw [now,List.flatMap_append,List.flatMap_append]
  have born (y) (hy : y∈z.born.flatMap Piece.points) : y∈chain a i := by
    rw [flat];exact List.mem_append_left _ (List.mem_append_right _ hy)
  intro r hr b hb
  have mem (y) (hy : y∈b.points) : y∈chain a r := by
    unfold chain
    rw [←(a.data.frame.valid r).1];exact List.mem_flatMap.mpr ⟨_,hb,hy⟩
  have priorRank := hr
  rw [(erase_order v p big live).1] at priorRank
  have keep (prior : b∈sequence (v.data.frame.chunks.get r)) (off : List.Disjoint b.points
      (z.born.flatMap Piece.points)) : Labelled g next b :=
    ((marks r priorRank b prior).planted set_).kept dir edit
      (fun y hy => member (mem y hy)) (fun y hy => member (born y hy)) off
  by_cases same : r=i
  · subst r
    change b∈sequence (a.data.frame.chunks.get i) at hb
    rw [target,now,List.mem_append,List.mem_append] at hb
    have unique_ : (chain a i).Nodup :=
      (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
    rw [flat] at unique_
    obtain ⟨left,_,outer⟩ := List.nodup_append.mp unique_
    rcases hb with (hb|hb)|hb
    · apply keep (by rw [old];exact List.mem_append_left _ (List.mem_append_left _ hb))
      intro y hy in_
      exact (List.nodup_append.mp left).2.2 _ (List.mem_flatMap.mpr ⟨_,hb,hy⟩) _ in_ rfl
    · exact labels _ hb
    apply keep (by rw [old];exact List.mem_append_right _ hb)
    intro y hy in_
    exact outer _ (List.mem_append_right _ in_) _ (List.mem_flatMap.mpr ⟨_,hb,hy⟩) rfl
  rw [((Slot.erase_held v p big live).2 _ same).2] at hb
  apply keep hb
  intro y hy in_
  exact same (unique active hr (born y in_) (mem y hy))

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
