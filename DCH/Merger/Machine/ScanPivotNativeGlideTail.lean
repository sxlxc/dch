module

public import DCH.Merger.Machine.ScanPivotNativeGlideBilled
import Mathlib.Tactic

/-! The last reported point detects an incoming crossing automatically. An empty report is screened by the surviving chord. -/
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

theorem no_report (cut : J.visible=left++y::right) :
    Covered (J.side (!d)) left y := by
  intro z hz lt
  have m := Tangent.side_subset _ _ (List.mem_toFinset.mpr hz)
  cases eq : left.getLast? with
  | none =>
    have prev := Publish.previous_of_cut cut
    rw [eq] at prev
    have in_ := subset_upperClosure J.points m
    obtain ⟨⟨a,ha,hax⟩,_⟩ := (Overlay.closure_iff_roof.mp in_).1
    exact (lt.not_ge ((prev a (mem_upperChain.mp ha)).trans hax)).elim
  | some a =>
    exact ⟨a,rfl,fun h => March.line ((prev_iff cut).mp eq) m h.2⟩

def Tail (I : Inputs) (d : Bool) (p : Point) (L : List Point) (y : Point) :=
  Next I d p y ∧ (p∈L ∨ ∀x∈(I.report (I.replace d p L)).getLast?,x∈I.side (!d))

theorem Tail.window (a : Tail I d p L y)
    (legal : LegalReplace I d p L) (gone : p∉L) (missing : p∉(target_).points) : Window I d p L y := by
  refine ⟨a.1,?_⟩
  obtain ⟨⟨own,left,right,cut⟩,condition⟩ := a
  have tail_ := condition.resolve_left gone
  have after : (target_).visible=left++fresh_++y::right :=
    JoinDelete.chain_splice missing legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  generalize eq : fresh_=R at tail_ after
  cases R using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at after
    exact .inl ⟨own,left,right,cut,by rw [←Solo.other_after I d p L];exact no_report after⟩
  | append_singleton P x =>
    have side := tail_ x (by simp)
    refine .inr ⟨x,by rw [Solo.other_after];exact side,?_⟩
    exact (prev_iff after).mp (by simp)

theorem own_prev (ok : I.Legal) (legal : LegalReplace I d p L)
    (part : Tie.Cut I d p L U V) (cut : I.visible=left++p::right)
    (homogeneous : ∀q∈left.getLast?,q∈I.side d) : U.getLast?=left.getLast? := by
  have h := Publish.previous_of_cut ((ok.side_canonical d).symm.trans part.old)
  have eq := Publish.Routing.resolve legal.present h (bridge:=none) (fun q => by
    simp
    exact fun adj => homogeneous _ ((prev_iff cut).mpr adj)) (Publish.previous_of_cut cut)
  exact eq

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
