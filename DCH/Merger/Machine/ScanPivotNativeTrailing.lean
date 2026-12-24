module

public import DCH.Merger.Machine.ScanPivotNativeRepairTangent
import Mathlib.Tactic

/-! Preconditions for a trailing tangent scan stated in the old chain and edited input, independently of the output. Deleting a last vertex whose predecessor was visible can expose an unbounded number of hidden vertices on the other side. -/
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

namespace Tangent

def Trailing (I J : Inputs) (d : Bool) (p : Point) :=
  ∀q∈J.side d,∃z∈I.visible,q.1≤z.1 ∧ z.1<p.1

theorem of_trailing (legal : LegalReplace I d p L) (missing : p∉(target_).points)
    (end_ : Trailing I target_ d p) : Run I target_ p := by
  intro left right cut
  have chain : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice missing legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  rw [cut] at inc
  have now := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at now
  rw [chain,List.append_assoc] at now
  refine ⟨!d,?_⟩
  intro q hq
  have rear : q∈fresh_++right :=
    List.mem_append.mpr ((List.mem_append.mp hq).imp_right fun h => List.mem_of_mem_head? (Option.mem_toList.mp h))
  have vis : q∈(target_).visible := by rw [chain,List.append_assoc];exact List.mem_append_right _ rear
  have mem := upperVertices_subset _ (mem_upperChain.mp vis)
  rw [←side_union _ d] at mem
  apply List.mem_toFinset.mp
  refine (Finset.mem_union.mp mem).resolve_left ?_
  intro hit
  obtain ⟨z,hz,low,high⟩ := end_ _ (List.mem_toFinset.mp hit)
  rw [cut] at hz
  rcases List.mem_append.mp hz with old|tail
  · exact low.not_gt ((List.pairwise_append.mp now).2.2 z old q rear)
  · rcases List.mem_cons.mp tail with rfl|last
    · exact high.false
    · exact high.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ last)

theorem of_visible_predecessor (old : I.Legal) (source : I.side d=left++[p])
    (before : ∀q∈left.getLast?,q∈I.visible) :
    Trailing I (I.replace d p []) d p := by
  have inc := (BaseChain.of_canonical (old.side_canonical d)).increasing
  rw [source] at inc
  have past q (hq : q∈left) : q.1<p.1 := (List.pairwise_append.mp inc).2.2 _ hq _ List.mem_cons_self
  have gone : p∉left := fun hp => (past _ hp).false
  intro q hq
  rw [Solo.side_after,source,splice_at _ _ _ _ gone,List.append_nil,List.append_nil] at hq
  have ne := List.ne_nil_of_mem hq
  have last := List.getLast?_eq_some_getLast ne
  refine ⟨_,before _ last,?_,past _ (List.getLast_mem ne)⟩
  have order := (List.pairwise_append.mp inc).1
  obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
  generalize left.getLast ne=z at eq ⊢
  rw [eq] at hq order
  rcases List.mem_append.mp hq with here|same
  · exact ((List.pairwise_append.mp order).2.2 _ here _ List.mem_cons_self).le
  · exact (List.mem_singleton.mp same).symm ▸ le_rfl

theorem of_silent (legal : LegalReplace I d p L) (empty : fresh_=[]) : Run I target_ p := by
  intro left right cut
  rw [empty,List.nil_append]
  cases right with
  | nil => exact ⟨false,by simp⟩
  | cons q qs =>
    have mem : q∈I.visible := cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have inc := upperChain_increasing I.points
    change List.Pairwise _ I.visible at inc
    rw [cut] at inc
    have lt : p.1<q.1 := (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 q List.mem_cons_self
    obtain ⟨g,hq⟩ := Retained.visible_owned _ (legal.survivors mem (fun eq => lt.ne' (congrArg Prod.fst eq)))
    exact ⟨g,by simpa using hq⟩

end Tangent

namespace Init
theorem Primed.search (c : Primed h s.heap D I dir xs)
    (slot : s.reg 0=.ptr x.addr) (hx : x∈xs) (point : x.point=p)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : ∀q∈L,D.base q∈h.keys) (one : Tangent.Run I target_ p) :
    ∃t loc,(dispatch Tangent.update).Runs s t (281+37*L.length+127*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧ Answer c t d p L loc := by
  have entry := c.locators _ hx
  rw [point] at entry
  obtain ⟨t,loc,go,out⟩ := dispatch_runs (code:=Tangent.update) (cost:=272+37*L.length+127*(fresh_).length)
    c.current c.known rfl slot entry rfl packet legal away
    (fun _ initial arg root pkt => Tangent.update_runs initial arg root pkt legal gone away dis (c.durable live) one)
  exact ⟨t,loc,go.mono (by omega) le_rfl,c.answer out⟩

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
