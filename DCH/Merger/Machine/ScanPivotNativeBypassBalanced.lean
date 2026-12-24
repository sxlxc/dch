module

public import DCH.Merger.Machine.ScanPivotNativeBypassStable
import Mathlib.Tactic

/-! Both sides' reserves suffice when the guard may hold an arbitrary prior contact. When the chord succeeds any number of newly exposed points is allowed. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Balanced (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  p∉L ∧ ∃left right y,I.visible=left++p::y::right ∧
    (Chord I d p left (y::right) ∨
     Starts I d p L ∧ ((y∈I.side d ∧ ∀a∈left.getLast?,a∈I.side (!d)) ∨
       (y∈I.side (!d) ∧ ∃x∈(I.report (I.replace d p L)).getLast?,x∈(I.replace d p L).side d)))

theorem Balanced.extend (h : Phase.Balanced I d p L) : Balanced I d p L := by
  obtain ⟨firstCase,gone,left,right,y,cut,a|b⟩ := h
  · exact ⟨gone,left,right,y,cut,.inr ⟨firstCase,.inl ⟨a.1,a.2.1⟩⟩⟩
  · exact ⟨gone,left,right,y,cut,.inr ⟨firstCase,.inr b⟩⟩

theorem Balanced.paid (pass : Balanced I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+joint target_ F≤
      joint I f+650+650*L.length+500*(fresh_).length := by
  obtain ⟨gone,left,right,y,cut,condition⟩ := pass
  have after : (target_).visible=left++fresh_++y::right :=
    JoinDelete.chain_splice (absent ready legal gone away) legal.union_shrinks
      (fun _ m ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp m)) ne) cut
  have e : Change I d p L left (y::right) :=
    ⟨cut,after,gone,legal,ready.legal,dis,was_exclusive away dis⟩
  cases path_ with
  | chord pos hit =>
    obtain ⟨rfl,rfl⟩ := same_position cut pos
    obtain ⟨z,hz,own,b,hb,cap⟩ := hit
    obtain rfl : y=z := Option.some.inj hz
    have active : Pass I d p L left right y b :=
      ⟨e,own,((mixed_iff _ _ _ _).mp hb).1,(Anchor.contact e.off legal.present cut hb).1,cap⟩
    have fee := active.cost old
    simp only [List.length_nil];omega
  | standard pos open_ path =>
    obtain ⟨rfl,rfl⟩ := same_position cut pos
    obtain ⟨firstCase,entry⟩ := condition.resolve_left open_
    have main := Phase.paid firstCase ready old next legal away dis path
    have idle : Phase.potential target_ (!d) F≤Phase.potential I (!d) f+650*L.length := by
      rcases entry with ⟨high,mixed⟩|⟨high,last⟩
      · have stay : y≠p := fun eq => (advance_guard cut (show y∈(y::right).head? from rfl)).2.ne'
          (congrArg Prod.fst eq)
        exact e.cost (Or.inl ⟨y,rfl,keep_side high stay⟩) old (stable_same e old mixed high open_ path)
      · exact e.cost (Or.inr last) old (stable_other e old high path)
    rw [joint_at (d:=d),joint_at (I:=I) (d:=d)]
    omega

theorem Balanced.billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Balanced I d p L) :
    ∃F j skipped t es loc time,Receipt I d p L f F j skipped ∧
      (algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+joint target_ F≤joint I f+4042*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    runs initial law tab arg root packet legal away dis private_
  have cost := pass.paid ready law ok legal away dis path
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
