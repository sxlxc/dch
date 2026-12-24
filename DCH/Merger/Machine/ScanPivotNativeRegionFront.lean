module

public import DCH.Merger.Machine.ScanPivotNativeRegionFlexible
import Mathlib.Tactic

/-! Every edit at the front of a run with only opposite-source output is covered, including interior nonempty packets. -/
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

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}

def Front (I : Inputs) (d : Bool) (p : Point) :=
  ∃left right,I.visible=left++p::right ∧ ∀a∈left.getLast?,a∈I.side (!d)

theorem Front.covered (front : Front I d p) (ready : Ready a I dir l r A B es)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (gone : p∉L) (out : fresh_ ⊆ I.side (!d)) : Flexible I d p L := by
  obtain ⟨left,right,cut,low⟩ := front
  by_cases right_ : ∀a∈right.head?,a∈I.side (!d)
  · exact Or.inr ⟨left,right,cut,low,right_,gone,out⟩
  push Not at right_
  obtain ⟨y,at_,no⟩ := right_
  obtain ⟨right,rfl⟩ := List.head?_eq_some_iff.mp at_
  have high : y∈I.side d := (Swing.side_or (show y∈I.visible by simp [cut])).resolve_right no
  have sibling : fresh_ ⊆ (target_).side (!d) := by rw [Solo.other_after];exact out
  refine Or.inl ⟨left,right,y,⟨cut,high,low⟩,Or.inr ⟨gone,?_,high,left,right,cut,Or.inr (Or.inl ?_)⟩⟩
  · intro u m own
    exact False.elim (distinct dis own (sibling m) rfl)
  have now : (target_).visible=left++fresh_++y::right :=
    JoinDelete.chain_splice (absent ready legal gone away) legal.union_shrinks
      (fun _ m ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp m)) ne) cut
  generalize fresh_=R at sibling now
  cases R using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at now
    exact Or.inl (no_report now)
  | append_singleton P q =>
    exact Or.inr (Or.inl ⟨q,sibling (by simp),(prev_iff now).mp (by simp)⟩)

def AllVisible (I : Inputs) (d : Bool) := I.side d ⊆ I.visible

theorem AllVisible.delete (all_ : AllVisible I d) (ready : Ready a I dir l r A B es)
    (legal : LegalReplace I d p []) (away : p∉I.side (!d)) :
    AllVisible (I.replace d p []) d ∧ I.report (I.replace d p []) ⊆ I.side (!d) := by
  let J := I.replace d p []
  have subset : J.side d ⊆ I.side d := by
    have step : J.side d=splice p [] (I.side d) := by cases d <;>rfl
    rw [step]
    simpa using (Anchor.splice_bounds (p:=p) (L:=[]) (P:=I.side d)).2
  constructor
  · intro x m
    apply legal.survivors (all_ (subset m))
    rintro rfl
    exact absent ready legal (by simp) away (Tangent.side_subset J d (List.mem_toFinset.mpr m))
  · intro x m
    obtain ⟨seen,no⟩ := List.mem_filter.mp m
    have side : x∈J.side (!d) := (Swing.side_or seen).resolve_left
      (fun h => of_decide_eq_true no (all_ (subset h)))
    rw [←Solo.other_after I d p []];exact side

def Deletions (d : Bool) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => e.side=d ∧ e.packet=[] ∧ Front I d e.point ∧ Deletions d (e.next I) es

theorem deletions (run : Anchor.Executes D h dir l r before f jobs after F time peak j skipped)
    (all_ : AllVisible before.input d) (front : Deletions d before.input jobs) :
    AllVisible after.input d ∧ Flexible.Fixed d before.input jobs := by
  induction run with
  | nil => exact ⟨all_,trivial⟩
  | @cons _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ head _ ih =>
    obtain ⟨rfl,empty,pass,rest⟩ := front
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    have eligible := head.eligible
    have legal := eligible.edit
    rw [empty] at legal
    obtain ⟨vis,out⟩ := all_.delete ready legal eligible.away
    rw [←empty] at vis out
    have rule := pass.covered ready eligible.edit eligible.away eligible.exclusive (by simp [empty]) out
    rw [←head.update] at rest
    obtain ⟨final_,fixed⟩ := ih (by rw [head.update];exact vis) rest
    rw [head.update] at fixed
    exact ⟨final_,rfl,rule,fixed⟩

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
