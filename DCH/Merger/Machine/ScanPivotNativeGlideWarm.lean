module

public import DCH.Merger.Machine.ScanPivotNativeGlideCall
import Mathlib.Tactic

/-! A hit on the right guard survives the pivot splice. The second pass uses precisely that contact. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

theorem same_position {U V : List Point} (cut : I.visible=left++p::right)
    (other : I.visible=U++p::V) : left=U ∧ right=V := by
  have split {P Q : List Point} (eq : I.visible=P++p::Q) : p∉P := by
    have inc := upperChain_increasing I.points
    change List.Pairwise _ I.visible at inc
    rw [eq] at inc
    exact fun m => lt_irrefl _ ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self)
  exact unique_position (split cut) (split other) (cut.symm.trans other)

theorem memo_keeps (walk : Memo.Receipt I d p L f F skipped)
    (ok : I.Legal) (legal : LegalReplace I d p L) (law : Law I f)
    (away : p∉I.side (!d)) (dis : exclusive target_) (own : y∈I.side d)
    (cut : I.visible=left++p::y::right) (on : Memo.Active f y) :
    F y=f y := by
  rcases walk with ⟨_,rfl,_⟩|⟨gone,U,V,P,Q,_,where_,plan⟩
  · rfl
  obtain ⟨rfl,rfl⟩ := same_position cut where_
  have stay : y≠p := fun eq => (advance_guard cut (show y∈(y::right).head? from rfl)).2.ne'
    (congrArg Prod.fst eq)
  have warm := active_after ok legal gone law dis away own stay on
  have unchanged : spliced f p L y=f y := by
    obtain ⟨x,pair,_⟩ := warm
    unfold spliced detach at pair ⊢
    split at pair <;> try contradiction
    split at pair <;> try contradiction
    simp_all only [↓reduceIte]
  cases plan with
  | empty _ no => contradiction
  | @search arc rest g Q z P cold_ bad F top _ _ seed path walk =>
    have eq : y=z := Option.some.inj top
    subst z
    have side := Trim.unique_owner seed.site.dis seed.site.own_y (keep_side (d:=d) own stay)
    cases path with
    | direct wrong => rw [wrong] at side;cases g <;> contradiction
    | consult _ route => rw [(route.cached warm).2];exact unchanged

def Next (I : Inputs) (d : Bool) (p y : Point) :=
  y∈I.side d ∧ ∃left right,I.visible=left++p::y::right

def credit (I : Inputs) (f : Mate) (d : Bool) (x : Point) :=
  150*((I.side (!d)).length-rank f x (I.side (!d)))

theorem Receipt.bound (path : Receipt I d p L f F j skipped) (ok : I.Legal)
    (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    j≤(I.side (!d)).length ∧ skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀x∈skipped,x∉fresh_ := by
  obtain ⟨left,right,M,cut,move,plan⟩ := path
  exact ⟨(move.sweep law ok legal.present (was_exclusive away dis) cut).2.1,plan.bound⟩

theorem Receipt.warm (path : Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (h : Next I d p y) (pos : x=p ∨ x=y) :
    150*j+credit target_ F d y≤credit I f d x ∧ (Screened I d p y → skipped=[]) := by
  obtain ⟨left,right,M,cut,move,plan⟩ := path
  obtain ⟨own,P,Q,where_⟩ := h
  obtain ⟨rfl,rfl⟩ := same_position where_ cut
  obtain ⟨mid,_,guard⟩ := move.sweep law ready.legal legal.present (was_exclusive away dis) cut
  obtain ⟨on,starting,ending⟩ := guard y rfl own
  have eq := memo_keeps plan ready.legal legal mid away dis own cut on
  have same : (target_).side (!d)=I.side (!d) := Solo.other_after I d p L
  have cost : rank F y ((target_).side (!d))=rank M y (I.side (!d)) := by
    simp only [rank,prior,eq,same]
  constructor
  · unfold credit
    rw [cost,same]
    have le : rank M y (I.side (!d))≤(I.side (!d)).length := rank_le
    rcases pos with rfl|rfl <;> omega
  · intro screen
    have paid := plan.paid ready mid legal away dis screen
    simp only [Memo.reserve,ite_eq_left on] at paid
    exact List.eq_nil_of_length_eq_zero (by omega)

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
