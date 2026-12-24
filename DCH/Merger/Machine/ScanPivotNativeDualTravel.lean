module

public import DCH.Merger.Machine.ScanPivotNativeDualTotal
import Mathlib.Tactic

/-! Both fingers can start cold. Each may stay or advance as long as its next guard still has a same-source successor. No shape restriction on a pure deletion report is needed. -/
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

namespace Zig.Dual
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem Protected.keep (m : Protected I g u) (legal : LegalReplace I d p L) (ne : u≠p)
    (away : ∀v,Adjacent (upperVertices I.points) u v → v∈I.side g → v≠p) :
    Protected target_ g u := by
  obtain ⟨low,v,own,adj⟩ := m
  have off := away _ adj own
  have lo := keep_side (p:=p) (d:=d) (L:=L) low ne
  have hi := keep_side (p:=p) (d:=d) (L:=L) own off
  exact ⟨lo,v,hi,adjacent_persists adj legal.union_shrinks
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr lo))
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr hi))⟩

theorem Protected.idle (m : Protected I (!d) u) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) : Protected target_ (!d) u :=
  m.keep legal (fun eq => away (eq ▸ m.1)) (fun _ _ own eq => away (eq ▸ own))

theorem Protected.after (m : Protected I d y) (legal : LegalReplace I d p L)
    (step : Next I d p y) : Protected target_ d y := by
  obtain ⟨_,P,Q,cut⟩ := step
  have lt := (advance_guard cut (show y∈(y::Q).head? from rfl)).2
  exact m.keep legal (fun eq => lt.ne' (congrArg Prod.fst eq))
    (fun _ adj _ eq => (lt.trans adj.2.2.1).ne' (congrArg Prod.fst eq))

open History

def Valid (I : Inputs) (a : PositionPair) :=
  ∀d u,a d=.vertex u → Protected I d u

def set (a : PositionPair) (d : Bool) (y : Point) : PositionPair :=
  fun g => if g=d then .vertex y else a g

theorem set_current {a : PositionPair} : set a d y d=.vertex y := by simp [set]
theorem set_other {a : PositionPair} : set a d y (!d)=a (!d) := by cases d <;> simp [set]

variable {a₀ : PositionPair}

theorem Valid.after (old : Valid I a₀) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (step : Next I d p y) (forward : Protected I d y) :
    Valid target_ (set a₀ d y) := by
  intro g u eq
  by_cases side : g=d
  · subst g
    rw [set_current] at eq
    obtain rfl := Spot.vertex.inj eq
    exact forward.after legal step
  · have id : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    subst g
    rw [set_other] at eq
    exact (old _ _ eq).idle legal away

def Travel (a : PositionPair) (I : Inputs) (d : Bool) (p : Point) (L : List Point) (y : Point) :=
  Next I d p y ∧ Protected I d y ∧ (L=[] ∨ Swing.Eligible I d p L y) ∧
    (a d=.start ∨ a d=.vertex p ∨ a d=.vertex y)

theorem Travel.motion (step : Travel a₀ I d p L y) (old : Valid I a₀) :
    Motion I d p L a₀ (set a₀ d y) := by
  obtain ⟨next,forward,rule,from_⟩ := step
  have high := next
  obtain ⟨own,P,Q,cut⟩ := next
  have h : Swing.Eligible I d p L y := rule.elim
    (fun empty => ⟨own,P,Q,cut,Or.inl empty⟩) id
  refine ⟨?_,?_,set_other⟩
  · rw [set_current]
    apply Or.inl
    refine Passage.edit cut h ?_
    rcases from_ with eq|eq|eq
    · rw [eq];exact Or.inl trivial
    · rw [eq];exact Or.inl rfl
    · exact Or.inr eq
  · by_cases parked : Parked (a₀ (!d))
    · exact Or.inl parked
    unfold Parked at parked
    push Not at parked
    obtain ⟨u,eq⟩ := parked
    exact Or.inr ⟨u,eq,old _ _ eq,y,high,forward⟩

end Zig.Dual

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
