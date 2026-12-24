module

public import DCH.Merger.Machine.ScanPivotNativeHandoffCall
import Mathlib.Tactic

/-! A blocker removed at the bridge can open only the new packet. The nearest old contact moves left by at most three ranks. -/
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

theorem Exit.available (h : Exit I d p u y) (ok : I.Legal) (legal : LegalReplace I d p L) :
    (FreshZone target_ (!d) y).card≤(FreshZone I (!d) y).card+L.length := by
  have part : FreshZone target_ (!d) y⊆FreshZone I (!d) y∪L.toFinset := by
    simp only [FreshZone,Bool.not_not]
    intro z hz
    by_cases fresh : z∈L
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr fresh)
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hz
    have now := List.mem_toFinset.mp mem
    rw [Solo.side_after] at mem
    have old := (List.mem_append.mp (Anchor.splice_bounds.2 (List.mem_toFinset.mp mem))).resolve_right fresh
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr old,?_⟩)
    rintro ⟨a,own,visible,le,lt⟩
    by_cases eq : a=p
    · subst a
      have strict := le.lt_of_ne (fun id => by
        obtain rfl := upperVertex_x_injective (Region.member ok old) (Region.member ok legal.present) id
        exact Tie.erased ok legal fresh now)
      have before := le_of_not_gt (fun gt => strict.not_ge (h.visible ok legal.present old gt))
      obtain ⟨low,_⟩ := h.after legal
      exact no ⟨u,low.1,low.2,before,h.edges.1.2.2.1.trans lt⟩
    · exact no ⟨a,keep_side own eq,legal.survivors visible eq,le,lt⟩
  exact (Finset.card_le_card part).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

theorem Exit.lower_rank (h : Exit I d p u y) (ok : I.Legal) (legal : LegalReplace I d p L)
    (path : Climb target_ d y u R j) :
    prefixLen (I.side d) p ≤ prefixLen ((target_).side d) (target R y)+2 := by
  have a := h.pivot ok legal.present
  have b := lower_splice (u:=u) I d p L
  have c := (h.climb_bound legal ok path).2.2
  omega

theorem Exit.previous (h : Exit I d p u y) (ok : I.Legal) (off : exclusive I) (hp : p∈I.side d)
    (valid : Relay.Valid I wallet) (hit : wallet (!d)=some (b,x)) (le : b.1≤y.1) :
    rank (revive f wallet (!d)) b (I.side d)≤prefixLen (I.side d) p+1 := by
  obtain ⟨_,vb⟩ := (valid _ _ _ hit).1
  rcases le.eq_or_lt with e|lt
  · obtain rfl := upperVertex_x_injective (mem_upperChain.mp vb) h.edges.2.2.1 e
    have mh : p∈I.side (!(!d)) := by simpa using hp
    have ch : Ceiling (I.side (!(!d))) b (some p) := by simpa using h.contact
    obtain ⟨mx,cx⟩ := Back.lower_contact valid hit off mh ch
    have fee := Back.close ok mh mx ch cx
    have id := (Back.rank_at (f:=f) (I:=I) hit).trans (Back.pos_of hit cx.1)
    simpa using id.le.trans fee
  · obtain ⟨_,_,P,Q,cut⟩ := h
    have low := Stride.lower_edge
      (show I.visible=(P++[u,p])++y::Q by simpa using cut) vb lt (show p∈(P++[u,p]).getLast? by simp)
    exact (Stride.prior_rank low).trans (Nat.le_succ _)

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
