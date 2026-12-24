module

public import DCH.Merger.Machine.ScanPivotNativeZigSequence
import Mathlib.Tactic

/-! The edited side can expose only the old two source neighbors and packet entries. Points outside that slab keep both old incident edges and hence keep their visible status. -/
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

def slab (U L V : List Point) := U.getLast?.toList++L++V.head?.toList
def bounded (U L V : List Point) := U++L++V.head?.toList

theorem slab_size : (slab U L V).length≤2+L.length := by
  have a : U.getLast?.toList.length≤1 := by cases U.getLast? <;> simp
  have b : V.head?.toList.length≤1 := by cases V <;> simp
  simp only [slab,List.length_append]
  omega

theorem split_first (V : List Point) : V.head?.toList++V.tail=V := by cases V <;> rfl

theorem split_last (U : List Point) : U.dropLast++U.getLast?.toList=U := by
  cases U using List.reverseRecOn with
  | nil => rfl
  | append_singleton => simp

theorem split_bounded : U.dropLast++slab U L V=bounded U L V := by
  simp only [slab,bounded,←List.append_assoc,split_last]

theorem split_after (cut : Tie.Cut I d p L U V) :
    (target_).side d=bounded U L V++V.tail := by
  rw [cut.after,bounded,List.append_assoc (U++L),split_first]

theorem slab_visible (ok : I.Legal) (legal : LegalReplace I d p L) (cut : Tie.Cut I d p L U V)
    (vis : q∈fresh_) (hit : q∈(target_).side d) :
    q∈slab U L V := by
  let v : SpliceView := ⟨U.dropLast,U.getLast?,p,L,V.head?,V.tail⟩
  have before : v.oldList=I.side d := by
    rw [cut.old]
    simp only [v,SpliceView.oldList,split_last,List.append_assoc,split_first,List.nil_append,List.cons_append]
  have after : v.newList=(target_).side d := by
    rw [cut.after]
    simp only [v,SpliceView.newList,split_last,List.append_assoc,split_first]
  have valid : v.Valid (I.side d).toFinset ((target_).side d).toFinset := by
    refine ⟨by rw [before];exact BaseChain.of_canonical (ok.side_canonical d),
      by rw [after];exact BaseChain.of_canonical (legal.result.side_canonical d),?_,?_,?_⟩
    · intro empty
      change U.dropLast=[];rw [List.getLast?_eq_none_iff.mp (show U.getLast?=none from empty)];rfl
    · intro empty
      change V.tail=[];rw [List.head?_eq_none_iff.mp (show V.head?=none from empty)];rfl
    · intro z hz inside
      exact cut.fresh _ hz (List.mem_toFinset.mp inside)
  by_contra no
  obtain ⟨n,eq,old,new⟩ := valid.unchanged (List.mem_toFinset.mpr hit) no
  obtain ⟨now,absent⟩ := List.mem_filter.mp vis
  have live := mem_upperChain.mp now
  have side : (target_).side (!d)=I.side (!d) := by cases d <;> rfl
  rw [←side_union _ d,side,←eq] at live
  have was := (unchanged_neighbors_visibility old new).mpr live
  rw [side_union,eq] at was
  exact (of_decide_eq_true absent) (mem_upperChain.mpr was)

theorem slab_bound (ok : I.Legal) (legal : LegalReplace I d p L) (cut : Tie.Cut I d p L U V)
    (vis : q∈fresh_) (hit : q∈(target_).side d) : q∈bounded U L V := by
  rw [←split_bounded]
  exact List.mem_append_right _ (slab_visible ok legal cut vis hit)

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
