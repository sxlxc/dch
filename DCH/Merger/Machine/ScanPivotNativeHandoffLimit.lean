module

public import DCH.Merger.Machine.ScanPivotNativeHandoffWindow
import Mathlib.Tactic

/-! At most one old edited-side vertex strictly past the pivot can precede the replacement contact. This is a consequence of the old supporting line and strict source convexity. -/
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

theorem Exit.middle (h : Exit I d p u y) (legal : LegalReplace I d p L) (ok : I.Legal)
    (cap : Ceiling ((target_).side d) y (some x)) (hx : x∈(target_).side d)
    (hz : z∈I.side d) (hq : q∈I.side d)
    (pz : p.1<z.1) (zq : z.1<q.1) (qx : q.1<x.1) : False := by
  have zy := zq.trans (qx.trans cap.1)
  have up := h.contact
  have mz := subset_upperClosure _ (List.mem_toFinset.mpr hz)
  have bound := (dual_eq_slope up.1).le.trans (up.2 z mz)
  rw [dual_le_right pz] at bound
  have slope := bound.trans ((dual_le_left zy _).mp (up.2 z mz))
  have bend := upperVertex_slopes (member ok hz) (List.mem_toFinset.mpr legal.present)
    (List.mem_toFinset.mpr hq) pz zq
  have down : edgeSlope z y<edgeSlope q y := by
    rw [←dual_lt_left (qx.trans cap.1),←dual_eq_slope zy,dual_lt_right zq]
    exact bend.trans_le slope
  have z' : z∈(target_).side d := keep_side hz (fun eq => pz.ne' (congrArg Prod.fst eq))
  have q' : q∈(target_).side d := keep_side hq (fun eq => (pz.trans zq).ne' (congrArg Prod.fst eq))
  have turn_ := upperVertex_slopes (member legal.result q') (List.mem_toFinset.mpr z')
    (List.mem_toFinset.mpr hx) zq qx
  have weak : edgeSlope z q<edgeSlope q y := by
    have lt := bend.trans_le slope
    exact lt.trans down
  have strict : edgeSlope q y<edgeSlope x y := by
    rw [←dual_lt_left cap.1,←dual_eq_slope (qx.trans cap.1),dual_lt_right qx]
    exact turn_.trans weak
  exact strict.not_ge ((dual_le_left (qx.trans cap.1) _).mp
    (cap.2 q (subset_upperClosure _ (List.mem_toFinset.mpr q'))))

theorem list_gap (ok : I.Legal) (u x : Point) (except : Finset Point)
    (bound : ∀z∈I.side d,u.1≤z.1 → z.1<x.1 → z∈except) :
    prefixLen (I.side d) x≤prefixLen (I.side d) u+except.card := by
  let before := fun v : Point => (I.side d).filter (fun q => decide (q.1<v.1))
  have ord := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  have nd : (I.side d).Nodup := ord.imp (fun h e => h.ne (congrArg Prod.fst e))
  have sub : (before x).toFinset⊆(before u).toFinset∪except := by
    intro q mem
    obtain ⟨hq,high⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
    rcases lt_or_ge q.1 u.1 with lt|le
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hq,decide_eq_true lt⟩))
    · exact Finset.mem_union_right _ (bound _ hq le (of_decide_eq_true high))
  have fee := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  simpa only [prefixLen,before,List.toFinset_card_of_nodup (nd.filter _)] using fee

theorem Exit.pivot (h : Exit I d p u y) (ok : I.Legal) (hp : p∈I.side d) :
    prefixLen (I.side d) p≤prefixLen (I.side d) u+1 := by
  have fee := list_gap (d:=d) ok u p {u} (by
    intro z hz low high
    have eq := low.antisymm (le_of_not_gt (fun lt => high.not_ge (h.visible ok hp hz lt)))
    exact Finset.mem_singleton.mpr (upperVertex_x_injective (member ok hz) (member ok h.1) eq.symm))
  simpa using fee

theorem Exit.limit (h : Exit I d p u y) (legal : LegalReplace I d p L) (ok : I.Legal)
    (cap : Ceiling ((target_).side d) y (some x)) (hx : x∈(target_).side d) :
    prefixLen (I.side d) x≤prefixLen (I.side d) p+2 := by
  let gap := (I.side d).toFinset.filter fun z => p.1<z.1 ∧ z.1<x.1
  have fee := list_gap (d:=d) ok p x (insert p gap) (by
    intro z hz low high
    rcases low.eq_or_lt with eq|lt
    · exact Finset.mem_insert.mpr (.inl
        (upperVertex_x_injective (member ok hz) (member ok legal.present) eq.symm))
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz,lt,high⟩))
  have n : gap.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,la,ua⟩ := Finset.mem_filter.mp ha
    obtain ⟨mb,lb,ub⟩ := Finset.mem_filter.mp hb
    have ma := List.mem_toFinset.mp ma
    have mb := List.mem_toFinset.mp mb
    rcases lt_trichotomy a.1 b.1 with lt|eq|gt
    · exact False.elim (h.middle legal ok cap hx ma mb la lt ub)
    · exact upperVertex_x_injective (member ok ma) (member ok mb) eq
    · exact False.elim (h.middle legal ok cap hx mb ma lb gt ua)
  have bound := Finset.card_insert_le p gap
  omega

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
