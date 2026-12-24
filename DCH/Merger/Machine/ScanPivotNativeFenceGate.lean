module

public import DCH.Merger.Machine.ScanPivotNativeFenceCharge
import Mathlib.Tactic

/-! The low-end entry may alternate between sources. When the replacement clears an entire intervening band, both the missing right neighbor and the newly joined run are covered. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Gate (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  Safe I d p L ∧ Starts I d p L ∧
    (I.report (I.replace d p L) ⊆ I.side (!d) ∨
      (∃left right y,I.visible=left++p::y::right ∧ y∈I.side d) ∨
      (∃x∈(I.report (I.replace d p L)).getLast?,x∈(I.replace d p L).side d))

theorem Gate.idle (pass : Gate I d p L) (e : Change I d p L left right)
    (old : Law I f) (open_ : ¬Chord I d p left right)
    (path : Full.Receipt I d p L f F j skipped) :
    potential target_ (!d) F≤potential I (!d) f+800*L.length := by
  obtain ⟨_,firstCase,good⟩ := pass
  suffices Opened target_ d left fresh_ right ∧ Anchored I d f F by
    obtain ⟨protect,stable⟩ := this
    exact Loss.cost e protect old stable
  rcases firstCase with ⟨⟨P,Q,y,w,_⟩,_⟩|⟨P,Q,alone⟩|⟨P,Q,b,y,cut,base,own,high,_⟩
  · obtain ⟨rfl,rfl⟩ := same_position w.cut e.cut
    have ne : y≠p := fun eq => w.prev.2.2.1.ne' (congrArg Prod.fst eq)
    exact ⟨Or.inl (Or.inl ⟨y,rfl,keep_side w.high ne⟩),
      stable_same e old w.initial w.high open_ path⟩
  · obtain ⟨rfl,rfl⟩ := same_position alone.cut e.cut
    exact ⟨Or.inr (by rw [Solo.other_after];exact ⟨alone.initial,alone.sibling⟩),alone_anchored alone e old path⟩
  · obtain ⟨rfl,rfl⟩ := same_position cut e.cut
    refine ⟨?_,stable_other e old high path⟩
    rcases good with all_|⟨U,V,u,pos,side⟩|last
    · exact Or.inr (by rw [Solo.other_after];exact ⟨by simpa [base] using own,all_⟩)
    · obtain ⟨_,same⟩ := same_position cut pos
      exact False.elim (distinct e.off side high (List.cons.inj same).1.symm)
    · exact Or.inl (Or.inr last)

theorem Gate.paid (pass : Gate I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (run : Bypass.Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+joint target_ F≤joint I f+650+800*L.length+500*(fresh_).length := by
  have gone : p∉L := pass.1.1
  have change {P Q : List Point} (cut : I.visible=P++p::Q) : Change I d p L P Q :=
    ⟨cut,JoinDelete.chain_splice (absent ready legal gone away) legal.union_shrinks
      (fun _ m ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp m)) ne) cut,
      gone,legal,ready.legal,dis,was_exclusive away dis⟩
  rw [joint_at (d:=d),joint_at (I:=I) (d:=d)]
  cases run with
  | chord pos hit =>
    obtain ⟨y,hy,own,b,hb,cap⟩ := hit
    obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp hy
    have e := change pos
    have active : Bypass.Pass I d p L _ R y b :=
      ⟨e,own,((mixed_iff _ _ _ _).mp hb).1,(Anchor.contact e.off legal.present pos hb).1,cap⟩
    have fee := chord_paid active old pass.1
    have ne : y≠p := fun eq => active.window.prev.2.2.1.ne' (congrArg Prod.fst eq)
    have idle := Loss.cost e (Or.inl (Or.inl ⟨y,rfl,keep_side own ne⟩)) old (splice_stable e old)
    rw [Bypass.kept,ite_eq_right gone] at fee ⊢
    simp only [List.length_nil];omega
  | standard pos open_ path =>
    have main := Fence.paid pass.1 pass.2.1 ready old next legal away dis path
    have idle := pass.idle (change pos) old open_ path
    omega

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
