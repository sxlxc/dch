module

public import DCH.Merger.Machine.ScanPivotNativeShieldSpan
import Mathlib.Tactic

/-! A whole family of retained intervals can be edited in arbitrary order. Visibility and the stored rays determine the side and the guard checks automatically. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem Shelter.neighbors (shelter : Shelter I d b u x wallet) (valid : Relay.Valid I wallet)
    (off : exclusive I) (vis : p∈I.visible) (lo : b.1<p.1) (hi : p.1<u.1) :
    Test I d p f wallet := by
  obtain ⟨left,right,cut⟩ := List.append_of_mem vis
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  rw [cut] at inc
  have be : b∈left := by
    have hit := shelter.left
    rw [cut] at hit
    refine (List.mem_append.mp hit).resolve_right ?_
    intro h
    rcases List.mem_cons.mp h with rfl|after
    · exact lo.false
    · exact lo.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ after)
  have ue : u∈right := by
    have hit := shelter.right.2
    rw [cut] at hit
    rcases List.mem_append.mp hit with earlier|last
    · exact False.elim (hi.asymm ((List.pairwise_append.mp inc).2.2 _ earlier _ List.mem_cons_self))
    exact (List.mem_cons.mp last).resolve_left (fun e => hi.ne' (congrArg Prod.fst e))
  obtain ⟨v,hv,le⟩ := last_ge be (List.pairwise_append.mp inc).1
  obtain ⟨y,tail,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ue)
  have step := advance_guard cut (show y∈(y::tail).head? from rfl)
  have bound : y.1≤u.1 := by
    rcases List.mem_cons.mp ue with rfl|after
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_append.mp inc).2.1).2).1 _ after).le
  have low := (prev_iff cut).mp hv
  have line := shelter.line_at valid (mem_upperChain.mpr low.1) le (low.2.2.1.trans hi)
  exact ⟨_,_,cut,_,rfl,shelter.source valid off step.1 (lo.trans step.2) bound,
    .inr (.inl ⟨_,_,shelter.hit,bound,line.imp_right (fun h => ⟨_,hv,h⟩)⟩)⟩

structure Interval where
  side : Bool
  lo : Point
  hi : Point

variable {a₀ a₁ : Interval} {intervals : List Interval}

def Guarded (I : Inputs) (wallet : Wallet) (a : Interval) :=
  ∃x,Shelter I a.side a.lo a.hi x wallet

def Inside (intervals : List Interval) (p : Point) :=
  (∃a∈intervals,a.lo.1<p.1 ∧ p.1<a.hi.1) ∧
  ∀a∈intervals,p≠a.lo ∧ p≠a.hi

theorem Guarded.keep (h : Guarded I wallet a₀) (legal : LegalReplace I d p L)
    (off : p≠a₀.lo ∧ p≠a₀.hi) : Guarded target_ wallet a₀ := by
  obtain ⟨x,st⟩ := h
  exact ⟨x,legal.survivors st.left off.1.symm,
    ⟨keep_side st.right.1 off.2.symm,legal.survivors st.right.2 off.2.symm⟩,st.lt,st.hit,st.line⟩

theorem Receipt.retain (path : Receipt I d p L f wallet F new_ k j skipped)
    (valid : Relay.Valid I wallet) (off : exclusive I) (legal : LegalReplace I d p L)
    (guards : ∀a∈intervals,Guarded I wallet a) (inside : Inside intervals p) :
    Test I d p f wallet ∧ new_=wallet ∧ ∀a∈intervals,Guarded target_ new_ a := by
  obtain ⟨⟨a,ha,lo,hi⟩,free⟩ := inside
  obtain ⟨x,st⟩ := guards a ha
  have own := st.source valid off legal.exposed lo hi.le
  have eq := Trim.unique_owner off legal.present own
  subst d
  have test : Test I a.side p f wallet := st.neighbors valid off legal.exposed lo hi
  obtain ⟨_,_,rfl,_⟩ := path.resolve_right (fun h => h.1 test)
  have same : trim wallet a.side p=wallet := by
    funext g
    simp [trim,st.hit,(free a ha).2.symm]
  rw [same]
  exact ⟨test,rfl,fun z hz => (guards z hz).keep legal (free z hz)⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
