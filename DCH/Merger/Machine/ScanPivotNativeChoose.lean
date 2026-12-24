module

public import DCH.Merger.Machine.ScanPivotNativeEcho
import Mathlib.Tactic

/-! One routine executes the legal retained-coordinate and proper-edit cases. When one input is empty the output condition follows from geometry for every legal edit. -/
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

namespace Init

def choose (d : Bool) : Routine 10 9 :=
  .seq 0 (compareHead.code 0) (.branch (.equal 6 7) ((assign (.clear 0)).code 0) (Mark.exposed d))

theorem choose_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (all_ : p∉L → fresh_=L) :
    ∃t es loc,(choose d).Runs s t (200+37*L.length+51*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨u,exec,heap,entry,pkt,dir_,test⟩ := compareHead_exec initial arg packet legal
  have sz : u.size=s.size := by simp [Store.size,heap]
  have check := (compareHead.sound 0 exec).1
  have paid : compareHead.cost≤12 := by decide
  have pass {es t loc} (out : Result D u t dir l r A B es I d p L start loc) :
      Result D s t dir l r A B es I d p L start loc :=
    ⟨sz ▸ out.size,out.stable,out.valid,out.output,by rw [←heap];exact out.resident,by rw [←heap];exact out.frame⟩
  by_cases keep : p∈L
  · rw [decide_eq_true keep] at test
    obtain ⟨reg,es,ready,_⟩ := initial.1.expose
    have tiny : ((assign (.clear 0)).code 0).Runs u (u.put 0 .nil) 1 u.size :=
      ((assign (.clear 0)).sound 0 (s:=u) (t:=u.put 0 .nil) rfl).1
    have branch := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=Mark.exposed d) test tiny
    exact ⟨_,es,start,(Routine.seq_runs 0 check branch).mono (by omega) (by omega),
      ⟨reg,ready⟩,pass (unchanged (heap ▸ initial) legal keep)⟩
  · rw [decide_eq_false keep] at test
    obtain ⟨t,es,loc,run,at_,out⟩ :=
      Mark.exposed_runs (s:=u) (heap ▸ initial) (entry.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal keep away dis private_ (all_ keep)
    have branch := Routine.branch_runs (P:=(assign (.clear 0)).code 0) (Q:=Mark.exposed d) test run
    exact ⟨_,es,loc,(Routine.seq_runs 0 check branch).mono (by omega) (by omega),
      heap ▸ at_,pass out⟩

theorem emptySide (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (other : I.side (!d)=[]) (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃t es loc,(choose d).Runs s t (200+37*L.length+51*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  have empty := (Solo.other_after I d p L).trans other
  have dis : exclusive target_ := by
    cases d
    · change (I.replace false p L).right=[] at empty
      simp [exclusive,empty]
    · change (I.replace true p L).left=[] at empty
      simp [exclusive,empty]
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.present
  exact choose_runs initial arg root packet legal (by simp [other]) dis private_
    (fun gone => (Solo.edit_geometry initial.1.index.choose_spec.legal legal other cut gone).2.1)

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
