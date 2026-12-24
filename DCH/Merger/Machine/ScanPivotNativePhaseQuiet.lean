module

public import DCH.Merger.Machine.ScanPivotNativePhaseWatch
import Mathlib.Tactic

/-! When the old mixed endpoint carries no opposite mark, the new contact cannot evict a marked opposite contact. -/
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

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Quiet (I : Inputs) (d : Bool) (left : List Point) :=
  ∀a∈left.getLast?,¬Watch I (!d) a

theorem safe (cut : I.visible=left++p::y::right) (own : p∈I.side d)
    (initial : ∀a∈left.getLast?,a∈I.side (!d)) (quiet : Quiet I d left)
    (off : exclusive I) (watch : Watch I (!d) u)
    (cap : Ceiling (I.side (!d)) y (some u)) : False := by
  have public_ := watch.1.1
  have ne := visible_away off own public_
  have pre : u∈left := by
    have vis := public_.2
    rw [cut] at vis
    refine (List.mem_append.mp vis).resolve_right ?_
    intro m
    rcases (List.mem_cons.mp m).resolve_left ne with rest
    have inc := upperChain_increasing I.points
    change List.Pairwise _ I.visible at inc
    rw [cut] at inc
    rcases List.mem_cons.mp rest with rfl|later
    · exact cap.1.false
    · exact cap.1.asymm ((List.pairwise_cons.mp
        (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).2).1 _ later)
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  rw [cut] at inc
  obtain ⟨a,at_,le⟩ := Trim.last_ge pre (List.pairwise_append.mp inc).1
  have adj := (prev_iff cut).mp at_
  have py := advance_guard cut (show y∈(y::right).head? from rfl)
  have seen := mem_upperChain.mpr adj.1
  have ge := cap.excludes public_.1 seen (initial _ at_) py.1 (adj.2.2.1.trans py.2)
  have eq := upperVertex_x_injective (mem_upperChain.mp public_.2) adj.1 (le.antisymm ge)
  exact quiet a at_ (eq ▸ watch)


namespace Change

variable (e : Change I d p L left right)
include e

theorem splice_stable (old : Law I f) : Stable I d f (spliced f p L) := by
  intro u watch x hit hidden
  have visible := watch.1.1
  have mem := upperVertices_subset _ (mem_upperChain.mp visible.2)
  have link : f u=some x := (asc hit).1
  have diff := visible_away e.off e.legal.present visible
  have stay := detach_keeps old (upperVertices_subset _ (mem_upperChain.mp e.legal.exposed)) link
    diff (fun eq => hidden (eq ▸ e.legal.exposed))
  simp [spliced,fresh e.ok e.legal e.gone e.dis mem,stay,link]

end Change

theorem stable_enroll (cut : I.visible=left++p::y::right) (own : p∈I.side d)
    (initial : ∀a∈left.getLast?,a∈I.side (!d)) (high : y∈I.side d)
    (quiet : Quiet I d left) (off : exclusive I) (old : Law I f) (after : Law I (enroll f q y))
    (hit : enroll f q y y=some q) (low : q.1≤y.1) :
    Stable I d f (enroll f q y) := by
  intro u watch x seen hidden
  have vis := watch.1.1
  have yvis := (advance_guard cut (show y∈(y::right).head? from rfl)).1
  have hy := upperVertices_subset _ (mem_upperChain.mp yvis)
  have yh := (after.close _ hy _ hit).1
  have opp : x∈I.side d := by simpa using (held off old vis.1 seen).1
  have uy := visible_away off high vis
  have xy : x≠y := fun eq => hidden (eq ▸ yvis)
  have pair : u≠q ∧ x≠q := by
    obtain ⟨g,side,self|contact⟩ := after.cap _ hy _ hit low
    · rw [self.1];exact ⟨uy,xy⟩
    · have same := unique_owner off side high
      have eq : g=(!d) := by rw [←same];simp
      subst g
      exact ⟨fun id => safe cut own initial quiet off watch (id ▸ contact.2),
        distinct off opp contact.1⟩
  have link : f u=some x := (asc seen).1
  have u₁ := detach_keeps old yh link pair.1 pair.2
  have u₂ := detach_keeps (old.detach yh) hy u₁ uy xy
  simp [enroll,pair.1,uy,u₂,link]

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
