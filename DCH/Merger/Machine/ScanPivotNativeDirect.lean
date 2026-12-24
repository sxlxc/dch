module

public import DCH.Merger.Machine.ScanPivotNativeOperation
import Mathlib.Tactic

/-! Execute Replace when the newly exposed interval and its right guard require no mixed bridge. The successor slot is actively reset, even for an empty report. -/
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

theorem clock_closed (n k m : ℕ) : clock n k m=140+k+37*n+51*m := by
  change 37*n+76+1+(k+1+(scanBound+1+(seed.cost+1+
    (checkEnd.cost+1+(m*(emitCost+2)+1)+1+(enterStitch.cost+1+
      (m*(rowStep.cost+2)+1+1+footStep.cost))))+1+(7*m+4)))=_
  have base : 76+1+(0+1+(scanBound+1+(seed.cost+1+
      (checkEnd.cost+1+(0+1)+1+(enterStitch.cost+1+(0+1+1+footStep.cost))))+1+(0+4)))=140 := by decide
  have step : emitCost+2+(rowStep.cost+2)+7=51 := by decide
  have mult := congrArg (fun i => m*i) step
  simp only [Nat.mul_add] at mult ⊢
  omega

def clearGuard : Small := .branch (.equal 5 0) .skip (.atom (.write 5 5 0))

theorem clearGuard_runs (snap : Snapshot D h w dir l r A B I d p L left right loc) :
    let m : Memory := ⟨w.regs,resetGuard w.heap loc right⟩
    (clearGuard.code 0).Runs ⟨w.regs,w.heap⟩ ⟨m.regs,m.heap⟩ 2 w.heap.keys.card := by
  let s : Local := ⟨w.regs,w.heap⟩
  apply (clearGuard.sound 0 (s:=s) (t:=⟨w.regs,resetGuard w.heap loc right⟩) ?_).1
  have hi := snap.hi
  have nil_ := snap.nil_
  cases right with
  | nil => simp [clearGuard,Script.exec,s,Comparison.target,nil_,hi,Publish.encode,resetGuard,Edit.apply]
  | cons q qs =>
    have vis : q∈(target_).visible := snap.now ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨_,value⟩ := (snap.staged.refs _ (snap.staged.mem_visible vis)).1
    obtain ⟨row,at_,_⟩ := fetch value.primary
    simp [clearGuard,Script.exec,s,Comparison.target,nil_,hi,Publish.encode,resetGuard,Edit.apply,
      Atom.exec,setField,at_]

def NoCross (I J : Inputs) (p : Point) : Prop :=
  ∀left right,I.visible=left++p::right → ∀e,¬Needed I J right e

theorem direct (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (simple : NoCross I target_ p) :
    ∃t es loc,(replace (clearGuard.code 0) d).Runs s t (clock L.length 2 (fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut (clearGuard.code 0) 2 (fun w _ _ _ _ loc _ snap => by
      refine ⟨⟨w.regs,resetGuard w.heap loc right⟩,clearGuard_runs snap,?_⟩
      exact repaired snap legal (absent ready legal gone away) dis (edges:=[])
        (fun e => ⟨by simp,fun h => (simple _ _ cut e h).elim⟩) rfl (fun _ _ => rfl))
  exact ⟨t,es,loc,run,⟨reg,ready⟩,result⟩

theorem single_chain (I J : Inputs) (p : Point) (g : Bool) (only : ∀x∈J.visible,x∈J.side g)
    (dis : exclusive J) : NoCross I J p := by
  intro _ _ _ e edge
  obtain ⟨_,⟨x,y,_⟩,outside⟩ := edge
  have a := only _ (mem_upperChain.mpr x)
  have b := only _ (mem_upperChain.mpr y)
  cases g with
  | false => exact outside (by simp [chooseSide,show e.2∈J.left from b];exact a)
  | true =>
    have off : e.2∉J.left := fun h =>
      Finset.disjoint_left.mp dis (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr b)
    exact outside (by simp [chooseSide,off];exact a)

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
