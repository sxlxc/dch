module

public import DCH.Merger.Machine.ScanPivotNativeBackDetect
import Mathlib.Tactic

/-! Run the backward pass on the original published rows. Its output satisfies the full contact invariant for the next phase. -/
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

theorem Walk.valid (path : Walk I d y wallet mid_ j) (valid : Relay.Valid I wallet) (ok : I.Legal)
    (vy : y∈I.visible) (high : y∈I.side d) : Relay.Valid I mid_ := by
  cases path with
  | stayed => exact valid
  | @seek u P R Q arc right bad hit lt head_ path =>
    have cap := complete head_ ok vy (valid _ _ _ hit).1.2 lt path
    intro g z q eq
    by_cases side : g=d
    · subst g
      obtain ⟨rfl,rfl⟩ : y=z ∧ target R y=q := by simpa [renew] using eq
      refine ⟨⟨high,vy⟩,cap.directed (by simpa using high),?_⟩
      unfold target
      cases last : R.getLast? with
      | none => exact upperVertices_subset _ (mem_upperChain.mp vy)
      | some x =>
        exact Tangent.side_subset _ (!d) (List.mem_toFinset.mpr (cap.members (List.mem_of_getLast? last)))
    · exact valid g z q (by simpa [renew,side] using eq)

def whenSame (d : Bool) : Routine 14 9 :=
  .seq 0 (detect d) (.branch (.equal 3 0) (pull d) (.skip 14 9))

theorem Walk.runs (path : Walk I d y wallet mid_ j)
    (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (tab : Table s.heap I loc f) (valid : Relay.Valid I wallet) (vy : y∈I.visible)
    (arg : s.reg 0=.ptr (loc p)) (next : s.reg 4=.ptr (loc y)) :
    ∃t,(whenSame d).Runs (Relay.enter s loc wallet) (Relay.enter t loc mid_) (246+180*j) s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 := by
  obtain ⟨b,first,eq,keep,pkt,high,root,test⟩ := detect_runs d st heap valid vy arg next
  have size : b.size=s.size := by simp [Store.size,eq]
  have sz : (Relay.enter b loc wallet).size=b.size := rfl
  cases path with
  | stayed no =>
    rw [decide_eq_false no] at test
    have act := Routine.branch_runs (P:=pull d) test (Routine.skip_runs (Relay.enter b loc wallet))
    exact ⟨b,(Routine.seq_runs 0 first act).mono (by omega) (by simp [sz,size]),eq,keep,pkt,root⟩
  | seek hit lt head_ path =>
    rw [decide_eq_true (show Earlier wallet d y from ⟨_,_,hit,lt⟩)] at test
    obtain ⟨t,body,same,a,b',dir_⟩ := pull_runs st (eq.trans heap) (eq ▸ tab)
      (valid _ _ _ hit).1.2 hit head_ path (high.trans next)
    have act := Routine.branch_runs (Q:=.skip 14 9) test body
    exact ⟨t,(Routine.seq_runs 0 first act).mono (by omega) (by simp [sz,size]),
      same.trans eq,a.trans keep,b'.trans pkt,dir_.trans root⟩

inductive Approach (I : Inputs) (d : Bool) (right : List Point) (wallet : Wallet) :
    Wallet → ℕ → Prop
  | pass (no : ¬Same I d right) : Approach I d right wallet wallet 0
  | inspect {y : Point} {mid_ : Wallet} {j : ℕ} (pos : y∈right.head?) (high : y∈I.side d)
      (walk : Walk I d y wallet mid_ j) : Approach I d right wallet mid_ j

theorem choose (valid : Relay.Valid I wallet) (ok : I.Legal) (off : exclusive I)
    (cut : I.visible=left++p::right) : ∃mid_ j,Approach I d right wallet mid_ j := by
  by_cases h : Same I d right
  · obtain ⟨y,pos,high⟩ := h
    obtain ⟨_,_,path⟩ := walk valid ok off (advance_guard cut pos).1 high
    exact ⟨_,_,.inspect pos high path⟩
  · exact ⟨_,_,.pass h⟩

theorem Approach.valid (path : Approach I d right wallet mid_ j)
    (valid : Relay.Valid I wallet) (ok : I.Legal) (cut : I.visible=left++p::right) :
    Relay.Valid I mid_ := by
  cases path with
  | pass => exact valid
  | inspect pos high walk => exact walk.valid valid ok (advance_guard cut pos).1 high

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
