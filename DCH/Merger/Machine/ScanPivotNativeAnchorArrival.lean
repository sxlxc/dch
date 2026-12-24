module

public import DCH.Merger.Machine.ScanPivotNativeAnchorPass
import Mathlib.Tactic

/-! The reserve carries across an arbitrary number of input-side crossings, changes in the surviving guard and an arbitrary terminal call. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {o o' : Spot}

inductive Passage (I : Inputs) (d : Bool) (p : Point) (L : List Point) (o : Spot) : Spot → Prop
  | edit {left right : List Point} {y : Point}
      (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
      (from_ : From I d p left o ∨ o=.vertex y) : Passage I d p L o (.vertex y)
  | leave {left right : List Point} {y : Point}
      (cut : I.visible=left++p::y::right) (own : y∈I.side (!d)) (from_ : From I d p left o) :
      Passage I d p L o (.across y)
  | last (active : o≠.done) : Passage I d p L o .done

theorem Receipt.paid (path : Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (pass : Passage I d p L o o') :
    150*j+320*skipped.length+potential target_ F d o'≤potential I f d o+470 := by
  cases pass with
  | last active => exact (path.last ready.legal law legal away dis active).trans (Nat.le_add_right _ _)
  | leave cut own from_ =>
    exact (path.leave ready.legal away dis cut own from_).trans (Nat.le_add_right _ _)
  | @edit left right y cut h from_ =>
    obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path
    obtain ⟨rfl,rfl⟩ := same_position cut eq
    have old := was_exclusive away dis
    obtain ⟨mid,_,guards⟩ := move.sweep law ready.legal legal.present old cut
    obtain ⟨on,starting,ending⟩ := guards y rfl h.1
    have same : (target_).side (!d)=I.side (!d) := Solo.other_after I d p L
    have le : rank M y (I.side (!d))≤(I.side (!d)).length := rank_le
    unfold potential
    rw [ite_eq_right (by intro h;cases h),same,saved]
    rcases from_ with src|rfl
    · obtain ⟨eq,up,down⟩ := plan.warm ready legal mid away dis h on (Or.inl rfl)
      have bound := src.cost ready.legal law legal.present old cut
      have cost : rank F y ((target_).side (!d))=rank M y (I.side (!d)) := by
        simp only [rank,prior,eq,same]
      rw [ite_eq_right src.open_]
      unfold Swing.Both.potential Glide.credit at bound ⊢
      rw [cost,same]
      omega
    · obtain ⟨eq,up,down⟩ := plan.warm ready legal mid away dis h on (Or.inr rfl)
      have cost : rank F y ((target_).side (!d))=rank M y (I.side (!d)) := by
        simp only [rank,prior,eq,same]
      rw [ite_eq_right (by intro h;cases h),saved]
      unfold Swing.Both.potential Glide.credit
      rw [cost,same]
      omega

theorem billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Passage I d p L o o') :
    ∃F j skipped t es loc time,Receipt I d p L f F j skipped ∧
      (algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+potential target_ F d o'≤potential I f d o+3062*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    runs initial law tab arg root packet legal away dis private_
  have cost := path.paid ready law legal away dis pass
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
