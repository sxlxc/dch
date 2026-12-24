module

public import DCH.Merger.Machine.ScanPivotNativeBackAccounting
import Mathlib.Tactic

/-! The right endpoint of an edited run disappears. Its predecessor is still public on the edited side and supplies a lower bound for the opposite guard's new contact. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Exit (I : Inputs) (d : Bool) (p u y : Point) :=
  u∈I.side d ∧ y∈I.side (!d) ∧ ∃left right,I.visible=left++u::p::y::right

theorem Exit.edges (h : Exit I d p u y) :
    Adjacent (upperVertices I.points) u p ∧ Adjacent (upperVertices I.points) p y := by
  obtain ⟨_,_,left,right,cut⟩ := h
  exact ⟨(prev_iff (show I.visible=(left++[u])++p::y::right by simpa using cut)).mp (by simp),
    (prev_iff (show I.visible=(left++[u,p])++y::right by simpa using cut)).mp (by simp)⟩

theorem Exit.after (h : Exit I d p u y) (legal : LegalReplace I d p L) :
    Public target_ d u ∧ Public target_ (!d) y := by
  obtain ⟨a,b⟩ := h.edges
  have low : u≠p := fun eq => a.2.2.1.ne (congrArg Prod.fst eq)
  have high : y≠p := fun eq => b.2.2.1.ne' (congrArg Prod.fst eq)
  exact ⟨⟨keep_side h.1 low,legal.survivors (mem_upperChain.mpr a.1) low⟩,
    ⟨keep_side h.2.1 high,legal.survivors (mem_upperChain.mpr b.2.1) high⟩⟩

theorem Exit.contact (h : Exit I d p u y) : Ceiling (I.side d) y (some p) := by
  have adj := h.edges.2
  refine ⟨adj.2.2.1,?_⟩
  intro z hz
  rw [←dual_eq_slope adj.2.2.1,←le_edgeHeight_iff]
  exact upperEdge_support adj _ (upperClosure_mono (Tangent.side_subset I d) hz)

theorem Exit.lower (h : Exit I d p u y) (legal : LegalReplace I d p L) :
    Lower ((target_).side d) y u := by
  obtain ⟨hu,hy⟩ := h.after legal
  have uy := h.edges.1.2.2.1.trans h.edges.2.2.2.1
  refine ⟨hu.1,uy,?_⟩
  intro z own lt
  have bend := upperVertex_slopes (mem_upperChain.mp hu.2)
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr own))
    (upperVertices_subset _ (mem_upperChain.mp hy.2)) lt uy
  rw [←dual_le_left (lt.trans uy),←dual_eq_slope uy,dual_le_left lt]
  exact bend.le

theorem Exit.visible (h : Exit I d p u y) (ok : I.Legal)
    (hp : p∈I.side d) (hz : z∈I.side d) (before : u.1<z.1) :
    p.1≤z.1 := by
  exact le_of_not_gt (Region.no_gap ok h.edges.1 h.1 hp hz before)

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
