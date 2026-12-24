module

public import DCH.Merger.Machine.ScanPivotNativeTrimMark
import Mathlib.Tactic

/-! Only the private directory is modified by the marker setup. Old guards, historical incoming links, clean hidden handles, source-position records and the entire caller frame all remain valid. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

theorem key (st : Staged w J dir l r A B loc seen) : dir∈w.heap.keys :=
  Retained.read_live st.roots.leftHeader

theorem marker (st : Staged w J dir l r A B loc seen) :
    Marker (withMarker w dir loc U).heap dir loc U.dropLast.getLast? := by
  simp [Marker,withMarker,set_read (key st)]

theorem marked (snap : Snapshot D h w dir l r A B I d p L left right loc) :
    Snapshot D h (withMarker w dir loc U) dir l r A B I d p L left right loc := by
  have live := key snap.staged
  have safe (z) (hz : z∈(target_).points) : loc z≠dir := by
    apply (snap.staged.privateHeaders z _).2.2
    rw [List.map_append,snap.staged.left,snap.staged.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp hz).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  refine ⟨Crossing.retarget (m:=withMarker w dir loc U) snap.staged rfl ?_,snap.bases,snap.old,snap.now,
    snap.guards,snap.incoming,snap.nil_,snap.lo,snap.hi,?_,?_⟩
  · intro i f ne
    simp [withMarker,set_read live,ne]
  · intro q hq vis f hf
    simpa [withMarker,set_read live,safe _ (upperVertices_subset _ (mem_upperChain.mp vis))] using
      snap.keep q hq vis f hf
  · intro q hq hidden
    simpa [withMarker,set_read live,safe _ hq] using snap.blank _ hq hidden

theorem preserved (i : ℕ) (off : i≠dir) :
    (withMarker w dir loc U).heap.lookup i=w.heap.lookup i := by
  simp only [withMarker,setField]
  split
  · rfl
  · simp [Finmap.lookup_insert_of_ne,off]

theorem marked_size : (withMarker w dir loc U).heap.keys=w.heap.keys :=
  set_keys ..

theorem updated (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (rep : Ready a I dir l r A B es) (cut : Tie.Cut I d p L U V) :
    pre.map Cell.point=U ∧ post.map Cell.point=V := by
  have src : I.side d=(cells d A B).map Cell.point := by
    cases d <;> first | exact rep.left.symm | exact rep.right.symm
  rw [up.split,List.map_append,List.map_cons,up.point] at src
  have inc := (BaseChain.of_canonical (rep.legal.side_canonical d)).increasing
  rw [src] at inc
  have absent : p∉pre.map Cell.point := fun h =>
    lt_irrefl _ ((List.pairwise_append.mp inc).2.2 _ h _ List.mem_cons_self)
  have eq := src.symm.trans cut.old
  have split {P Q U V : List Point} (a : p∉P) (b : p∉U) (e : P++p::Q=U++p::V) : P=U ∧ Q=V := by
    induction P generalizing U with
    | nil =>
      cases U with
      | nil => simpa using e
      | cons u us =>
        have id : p=u := (List.cons.inj e).1
        exact False.elim (b (by simp [id]))
    | cons x xs ih =>
      cases U with
      | nil =>
        have id : x=p := (List.cons.inj e).1
        exact False.elim (a (by simp [id]))
      | cons u us =>
        obtain ⟨rfl,tail⟩ := List.cons.inj e
        obtain ⟨left,right⟩ := ih (U:=us) (fun h => a (List.mem_cons_of_mem _ h))
          (fun h => b (List.mem_cons_of_mem _ h)) tail
        exact ⟨by rw [left],right⟩
  exact split absent cut.left eq

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
