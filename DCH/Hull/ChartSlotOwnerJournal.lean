module

public import DCH.Hull.ChartSlotOwnerBottom
import Mathlib.Tactic

/-! The visible delete journal uses the exact neighboring chunks. A rank-zero repair necessarily retires one ticket and creates no arcs. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open Kinetic.ChainTree JoinDelete

def removedLines (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :=
  (v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines

def localPatch (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :=
  let f := v.data.frame
  let S := removedLines v p live
  Catalog.update (f.chunks.get (Slot.target v p live)) f.fresh (rankBudget j) p
    (newlyVisible S (S.erase p))

theorem visible_journal (v : Tagged hs hp j) (p : Point) (big live) (seen : Visible v p live) :
    let pat := (localPatch v p live).ret
    let fresh := buildSymbolic pat.left pat.right pat.born
    let ids := pat.retired.flatMap (fun x => x.points.map v.book.tag)
    (Journal.emitErase v p big live).journal=
      ⟨[.publish ids fresh.ret,.erase (v.book.tag p)],fresh.time+4*lineCount pat.retired+4⟩ := by
  let k := checkedRun (v.data.hit p) (v.data.LiveHit p) (v.data.actual_hit p live)
  let f := v.data.frame
  let z := f.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨_,_,pat,_⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2
    k.ret.1.1 z.data z.returned
  have hit : z.data.primary.hit=true := by rw [z.hit,k.ret.2.2.2];exact seen
  change z.data.emit v.book.tag=_
  simp only [Removed.emit,pat,hit,ite_true,z.exposed,z.slot,z.line,k.ret.2.2.2]
  rfl

theorem visible_chunks (v : Tagged hs hp j) (p : Point) (live) (seen : Visible v p live) :
    let S := removedLines v p live
    let z := (localPatch v p live).ret
    ∃L R : List Piece,
      UpperChain S = L.flatMap Piece.points ++ z.retired.flatMap Piece.points ++ R.flatMap Piece.points ∧
      UpperChain (S.erase p) = L.flatMap Piece.points ++ z.born.flatMap Piece.points ++ R.flatMap Piece.points ∧
      z.left=(L.flatMap Piece.points).getLast? ∧ z.right=(R.flatMap Piece.points).head? := by
  let f := v.data.frame
  let r := Slot.target v p live
  let S := removedLines v p live
  let z := (localPatch v p live).ret
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨rep,⟨L,R,before,after,l,r',_⟩,_⟩ :=
    update_complete (f.chunks.get r) S (rankBudget j) f.fresh pos (f.valid r) p seen
      (newlyVisible S (S.erase p)) rfl
  have pre : (sequence (f.chunks.get r)).flatMap Piece.points=UpperChain S := (f.valid r).1
  have post : (sequence z.tree).flatMap Piece.points=UpperChain (S.erase p) := rep.1
  change sequence z.tree=L++z.born++R at after
  rw [before,List.flatMap_append,List.flatMap_append] at pre
  rw [after,List.flatMap_append,List.flatMap_append] at post
  exact ⟨L,R,pre.symm,post.symm,l,r'⟩

theorem bottom_journal (v : Tagged hs hp j) (p : Point) (big live) (bottom : rankZero v p live) :
    (Journal.emitErase v p big live).journal.ret=
      [.publish [v.book.tag p] [],.erase (v.book.tag p)] := by
  have eq : removedLines v p live={p} := leaf_lines v p live bottom
  have seen : Visible v p live := by
    change p∈UpperChain (removedLines v p live)
    rw [eq,BlockState.singleton_chain];simp
  let pat := (localPatch v p live).ret
  obtain ⟨L,R,prior,result,_,_⟩ := visible_chunks v p live seen
  rw [eq,Finset.erase_singleton,show UpperChain ∅=[] from (empty_rep 1).1.symm] at result
  obtain ⟨⟨l,b⟩,r⟩ := (show ((L.flatMap Piece.points=[] ∧ pat.born.flatMap Piece.points=[]) ∧
      R.flatMap Piece.points=[]) by simpa [pat,and_assoc] using result.symm)
  have n := count_le_points pat.born
  rw [b,List.length_nil] at n
  have none_ : pat.born=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero n)
  rw [eq,BlockState.singleton_chain,l,r,List.nil_append,List.append_nil] at prior
  have ids : pat.retired.flatMap (fun x => x.points.map v.book.tag)=[v.book.tag p] := by
    simpa only [List.map_flatMap,List.map_cons,List.map_nil] using congrArg (List.map v.book.tag) prior.symm
  rw [visible_journal v p big live seen]
  dsimp only
  unfold pat at ids none_
  rw [ids,none_]
  rfl

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
