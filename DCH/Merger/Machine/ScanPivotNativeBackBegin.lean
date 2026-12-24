module

public import DCH.Merger.Machine.ScanPivotNativeBackCone
import Mathlib.Tactic

/-! Construct the bounded opposing prefix from the resident finger. The search covers every possible visible predecessor and skips nothing to the right of the old contact. -/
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

theorem visible_prefix (h : Head I g u P) (ok : I.Legal)
    (vu : u∈I.visible) (hz : z∈I.side g) (vis : z∈I.visible) (lt : z.1<u.1) : z∈P := by
  have cap := h.cap
  cases last : P.getLast? with
  | none =>
    rw [last] at cap
    exact False.elim (lt.not_ge (cap _ (subset_upperClosure _ (List.mem_toFinset.mpr hz))))
  | some x =>
    rw [last] at cap
    have hx := List.mem_of_getLast? last
    obtain ⟨tail,eq⟩ := h.part
    have le := cap.excludes (h.members hx) vis hz vu lt
    have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
    rw [eq] at ord hz
    exact (List.mem_append.mp hz).resolve_right
      (fun m => le.not_gt ((List.pairwise_append.mp ord).2.2 _ hx _ m))

theorem beginning (valid : Relay.Valid I wallet) (hit : wallet d=some (u,x))
    (off : exclusive I) : ∃P,x=target P u ∧ Head I (!d) u P := by
  obtain ⟨hu,rel,_⟩ := valid _ _ _ hit
  rcases Relay.Directed.vertices off rel hu.1 with eq|⟨mx,cap⟩
  · subst x
    obtain ⟨g,own,c⟩ := rel
    have same : g=(!d) := by rw [←unique_owner off own hu.1];simp
    subst g
    exact ⟨[],rfl,⟨_,rfl⟩,(c.resolve_right (fun m => m.2.1.false)).2⟩
  · obtain ⟨P,Q,cut⟩ := List.append_of_mem mx
    exact ⟨P++[x],by simp [target],⟨Q,by simpa using cut⟩,by simpa using cap⟩

def Earlier (wallet : Wallet) (d : Bool) (y : Point) :=
  ∃u x,wallet d=some (u,x) ∧ y.1<u.1

inductive Walk (I : Inputs) (d : Bool) (y : Point) (wallet : Wallet) :
    Wallet → ℕ → Prop
  | stayed (no : ¬Earlier wallet d y) : Walk I d y wallet wallet 0
  | seek {u : Point} {P R Q arc right bad : List Point}
      (hit : wallet d=some (u,target P u)) (lt : y.1<u.1) (head_ : Head I (!d) u P)
      (path : Retreat I arc right (!d) Q y P R bad) :
      Walk I d y wallet (renew wallet d y (target R y)) bad.length

theorem walk (valid : Relay.Valid I wallet) (ok : I.Legal) (off : exclusive I)
    (vy : y∈I.visible) (high : y∈I.side d) : ∃mid_ k,Walk I d y wallet mid_ k := by
  by_cases h : Earlier wallet d y
  · obtain ⟨u,x,hit,lt⟩ := h
    obtain ⟨P,rfl,head_⟩ := beginning valid hit off
    obtain ⟨Q,U,side⟩ := List.append_of_mem high
    obtain ⟨arc,right,cut⟩ := List.append_of_mem vy
    have pos : I.visible=[]++arc++y::right := cut
    have site : Slice I [] arc right (!d) P Q y := by
      refine ⟨ok,off,pos,⟨U,by simpa using side⟩,head_.part,?_⟩
      intro z hz own
      have vis : z∈I.visible := cut ▸ List.mem_append_left _ hz
      exact visible_prefix head_ ok (valid _ _ _ hit).1.2 own vis ((below pos hz).trans lt)
    obtain ⟨_,_,path⟩ := retreat site
    exact ⟨_,_,.seek hit lt head_ path⟩
  exact ⟨_,_,.stayed h⟩

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
