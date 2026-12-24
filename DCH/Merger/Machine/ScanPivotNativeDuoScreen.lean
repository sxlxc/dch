module

public import DCH.Merger.Machine.ScanPivotNativeDuoActual
import Mathlib.Tactic

/-! Shrinking the opposing input preserves the protected chord. The retained tangent witnesses the bound for every fresh point as well. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem guarded (ok : I.Legal) (track : Tracked I (!d) b u wallet) (off : exclusive I)
    (legal : LegalReplace I d p L) :
    ∀q∈(target_).side d,q.1<u.1 → ¬Scan.strictTurn b q u := by
  intro q hq before
  obtain ⟨x,hit⟩ := track.hit
  obtain ⟨high,⟨g,hg,branch_⟩,_⟩ := track.valid _ _ _ hit
  have eq : g=d := by simpa using unique_owner off hg high.1
  subst g
  have lower := subset_upperClosure _ (List.mem_toFinset.mpr hq)
  rcases branch_ with self|⟨own,cap⟩
  · exact False.elim (before.not_ge (self.2.keep legal _ lower))
  have no := track.below x (by simpa using own) cap.1
  have le : edgeSlope x u≤edgeSlope q u :=
    (dual_le_left before _).mp ((cap.keep legal).2 q lower)
  have bu := track.toSpan.maximal (p:=b) ok track.low.1
  rcases bu.eq_or_lt with eq|lt
  · obtain rfl := upperVertex_x_injective (mem_upperChain.mp track.low.2)
      (mem_upperChain.mp track.high.2) eq
    unfold Scan.strictTurn;linarith
  have slope : edgeSlope b u≤edgeSlope x u := by
    rw [edgeSlope,edgeSlope,div_le_div_iff₀ (sub_pos.mpr lt) (sub_pos.mpr cap.1)]
    unfold Scan.strictTurn at no
    linarith
  have test := slope.trans le
  rw [edgeSlope,edgeSlope,div_le_div_iff₀ (sub_pos.mpr lt) (sub_pos.mpr before)] at test
  unfold Scan.strictTurn
  linarith

theorem retained (ok : I.Legal) (track : Tracked I (!d) b u wallet) (off : exclusive I)
    (legal : LegalReplace I d p L) (after : u.1<p.1) (hit : wallet (!d)=some (u,x)) :
    Tracked target_ (!d) b u (Peel.solo (!d) u x) ∧
      stock target_ (!d) u (Peel.solo (!d) u x) ≤ stock I (!d) u wallet+180*L.length := by
  have ne : u≠p := fun eq => after.ne (congrArg Prod.fst eq)
  have left : b≠p := Ne.symm (distinct off legal.present track.low.1)
  obtain ⟨high,ray,hx⟩ := track.valid _ _ _ hit
  have keep : x≠p := fun eq => (ray.le.trans_lt after).ne (congrArg Prod.fst eq)
  have high_ : Public target_ (!d) u :=
    ⟨keep_side track.high.1 ne,legal.survivors track.high.2 ne⟩
  have valid : Relay.Valid target_ (Peel.solo (!d) u x) := by
    intro g y z eq
    by_cases side : g=(!d)
    · subst g
      obtain ⟨rfl,rfl⟩ : u=y ∧ x=z := by simpa [Peel.solo,renew] using eq
      exact ⟨high_,ray.keep legal keep ne,retains_input hx keep⟩
    · simp [Peel.solo,renew,side,Relay.empty] at eq
  have newHit : Peel.solo (!d) u x (!d)=some (u,x) := by simp [Peel.solo,renew]
  refine ⟨⟨⟨⟨keep_side track.low.1 left,legal.survivors track.low.2 left⟩,high_,
    by rw [Solo.other_after];exact track.last,?_⟩,valid,⟨x,newHit⟩⟩,?_⟩
  · rw [Bool.not_not]
    exact guarded ok track off legal
  · have bound := Back.rank_add (I:=I) (p:=p) (L:=L) (u:=u) (newHit.trans hit.symm)
    unfold stock
    omega

end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
