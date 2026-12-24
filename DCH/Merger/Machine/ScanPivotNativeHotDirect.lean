module

public import DCH.Merger.Machine.ScanPivotNativeHotBudget
import Mathlib.Tactic

/-! A hot edit may remove any interior visible vertex with a cached right contact, including a run of successive deletions advancing toward the left. -/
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

namespace Zig.Hot
open March Memo Trim Region Glide Turn Phase Bypass Fence
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Interior (I : Inputs) (d : Bool) (p : Point) (L : List Point) (y : Point) :=
  Safe I d p L ∧ I.report (I.replace d p L)=[] ∧ Next I d p y

theorem Interior.paid (pass : Interior I d p L y) (active : Memo.Active f y)
    (ready : Ready a I dir l r A B es) (old : Law I f)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (run : Bypass.Receipt I d p L f F j skipped) :
    Memo.Active F y ∧ 150*j+350*skipped.length+Fence.joint target_ F≤
      Fence.joint I f+500+800*L.length := by
  obtain ⟨safe,none_,own,left,right,cut⟩ := pass
  have gone := safe.1
  have after : (target_).visible=left++fresh_++y::right :=
    JoinDelete.chain_splice (absent ready legal gone away) legal.union_shrinks
      (fun _ m ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp m)) ne) cut
  have e : Site I d p L left right y f :=
    ⟨⟨cut,after,gone,legal,ready.legal,dis,was_exclusive away dis⟩,own,active,none_,safe⟩
  obtain ⟨rfl,up,down,next⟩ := e.trace old ready run
  have a := e.active_cost old
  have b := Loss.cost e.toChange (Or.inl (Or.inl ⟨y,rfl,keep_side own e.stay⟩)) old
    (Fence.splice_stable e.toChange old)
  refine ⟨next,?_⟩
  rw [Fence.joint_at (d:=d),Fence.joint_at (I:=I) (d:=d)]
  omega

def Admitted (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) :=
  Fence.Gate I d p L ∨ ∃y,Interior I d p L y ∧ Memo.Active f y

theorem Admitted.paid (pass : Admitted I d p L f) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (run : Bypass.Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+Fence.joint target_ F≤
      Fence.joint I f+650+800*L.length+500*(fresh_).length := by
  rcases pass with entry|⟨y,interior,hot⟩
  · exact entry.paid ready old next legal away dis run
  · have fee := (interior.paid hot ready old legal away dis run).2
    omega

end Zig.Hot

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
