module

public import DCH.Merger.Machine.ScanPivotNativeBackTie
import Mathlib.Tactic

/-! The backward walk pays by a drop in prefix rank. The bound uses actual retained contacts, so two equal-slope contacts still cost at most one tie adjustment each. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def pos (wallet : Wallet) (I : Inputs) (d : Bool) (u : Point) :=
  rank (revive bare wallet d) u (I.side (!d))

theorem rank_at (hit : wallet d=some (u,x)) :
    rank (revive f wallet d) u (I.side (!d))=pos wallet I d u := by
  simp only [pos,rank,prior,revive_at hit]

theorem pos_of (hit : wallet d=some (u,x)) (lt : x.1<u.1) :
    pos wallet I d u=prefixLen (I.side (!d)) x := by
  simp [pos,rank,prior,revive_at hit,Option.filter,lt]

theorem lower_contact (valid : Relay.Valid I wallet) (hit : wallet d=some (u,x))
    (off : exclusive I) (hz : z∈I.side (!d)) (cap : Ceiling (I.side (!d)) u (some z)) :
    x∈I.side (!d) ∧ Ceiling (I.side (!d)) u (some x) := by
  obtain ⟨hu,rel,_⟩ := valid _ _ _ hit
  obtain ⟨g,side,self|other⟩ := rel
  · have eq : g=(!d) := by rw [←unique_owner off side hu.1];simp
    subst g
    exact False.elim (cap.1.not_ge (self.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr hz))))
  · have eq : g=(!d) := by rw [←unique_owner off side hu.1];simp
    exact eq ▸ other

theorem zero (valid : Relay.Valid I wallet) (hit : wallet d=some (u,x))
    (off : exclusive I) (cap : Ceiling (I.side (!d)) u none) : pos wallet I d u=0 := by
  obtain ⟨hu,rel,_⟩ := valid _ _ _ hit
  rcases Relay.Directed.vertices off rel hu.1 with rfl|⟨m,c⟩
  · simp [pos,rank,prior,revive_at hit,Option.filter]
  · exact False.elim (c.1.not_ge (cap _ (subset_upperClosure _ (List.mem_toFinset.mpr m))))

theorem Common.cost (h : Common I d u y) (ok : I.Legal) (off : exclusive I)
    (old : Relay.Valid I wallet) (hit : wallet d=some (u,x))
    (next : Relay.Valid I new_) (poss : new_ d=some (y,v)) :
    pos wallet I d u≤pos new_ I d y+2 ∧ pos new_ I d y≤pos wallet I d u+2 := by
  rcases h with ⟨a,b⟩|⟨z,hz,cu,cy⟩
  · rw [zero old hit off a,zero next poss off b];omega
  · obtain ⟨mx,cx⟩ := lower_contact old hit off hz cu
    obtain ⟨mv,cv⟩ := lower_contact next poss off hz cy
    rw [pos_of hit cx.1,pos_of poss cv.1]
    have a := close ok mx hz cx cu
    have b := close ok hz mx cu cx
    have c := close ok mv hz cv cy
    have e := close ok hz mv cy cv
    omega

theorem Walk.travel (path : Walk I d y wallet mid_ j)
    (valid : Relay.Valid I wallet) (hit : wallet d=some (u,x)) (ok : I.Legal)
    (vy : y∈I.visible) (lt : y.1<u.1) :
    (∃v,mid_ d=some (y,v)) ∧ j+pos mid_ I d y≤pos wallet I d u+1 := by
  cases path with
  | stayed no => exact False.elim (no ⟨_,_,hit,lt⟩)
  | @seek z P R Q arc right bad pair _ head_ path =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pair.symm.trans hit))
    have link : renew wallet d y (target R y) d=some (y,target R y) := by simp [renew]
    have a : Hit I (!d) z (revive bare wallet d) P := ⟨revive_at pair,head_⟩
    have b : Hit I (!d) y (revive bare (renew wallet d y (target R y)) d) R :=
      ⟨revive_at link,complete head_ ok vy (valid _ _ _ pair).1.2 lt path⟩
    refine ⟨⟨_,link⟩,?_⟩
    rw [pos,pos,rank_of_hit ok a,rank_of_hit ok b,path.best.1,List.length_append,List.length_reverse]
    omega

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
