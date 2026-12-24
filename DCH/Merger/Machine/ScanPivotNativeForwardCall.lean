module

public import DCH.Merger.Machine.ScanPivotNativeForwardGate
import Mathlib.Tactic

/-! A single routine inspects the guards, chooses the direction, and executes the corresponding repair and publication. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
def algorithm (d : Bool) : Routine 10 9 := Clip.selectCall (replace (repair d) d) (repair d) d

theorem actual_owned (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (cut : I.visible=left++p::right) (gate : Gate I d left right)
    (allowed : Allows I d p L) (gone : p∉L) :
    ∃t es loc,(replace (repair d) d).Runs s t (1190+377*L.length+391*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨U,V,view⟩ := Tie.split ready.legal legal gone
  obtain ⟨t,loc,run,result⟩ := end_owned initial ready rfl align_ arg root packet legal gone away
    dis private_ cut view gate (by simpa [gate] using allowed gone left right cut)
  exact ⟨t,es,loc,run,⟨reg,ready⟩,result⟩

theorem fast_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (cut : I.visible=left++p::right) (gate : Gate I d left right)
    (allowed : Allows I d p L) :
    ∃t es loc,(algorithm d).Runs s t (1207+377*L.length+391*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨t,es,loc,go,ready,result⟩ := Clip.select_owned
    (budget:=1190+377*L.length+391*(fresh_).length)
    (idle:=replace (repair d) d) (repair:=repair d) initial arg root packet legal (by omega)
    (fun rep lo hi pkt eq => actual_owned rep lo hi pkt legal away dis private_ cut gate allowed (by simp [eq]))
    (fun rep lo hi pkt gone _ => actual_owned rep lo hi pkt legal away dis private_ cut gate allowed gone)
  exact ⟨t,es,loc,go.mono (by omega) le_rfl,ready,result⟩

def merger (d : Bool) : Routine 10 9 := .seq 0 ((inspect d).code 0)
  (.branch (.equal 2 3) (Split.algorithm d) (algorithm d))

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (allowed : Allows I d p L) :
    ∃t es loc,(merger d).Runs s t (1230+377*L.length+391*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨u,ev,heap,keep,pkt,dir_,test⟩ := inspect_exec d initial arg cut
  have size : u.size=s.size := by simp [Store.size,heap]
  have cap : (inspect d).cost≤21 := by cases d <;> decide +kernel
  have first := ((inspect d).sound 0 ev).1
  by_cases mode : Gate I d left right
  · rw [decide_eq_false (not_not.mpr mode)] at test
    obtain ⟨t,es,loc,run,at_,out,frame⟩ :=
      fast_runs (s:=u) (heap ▸ initial) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal away dis private_ cut mode allowed
    have go := Routine.branch_runs (P:=Split.algorithm d) test run
    refine ⟨t,es,loc,(Routine.seq_runs 0 first go).mono (by omega) (by omega),heap ▸ at_,
      Handoff.result_change out heap rfl rfl,?_⟩
    simpa [OutputOwned,heap] using frame
  · rw [decide_eq_true mode] at test
    have pass : Split.Allows I d p L := by
      intro gone P Q eq
      obtain ⟨rfl,rfl⟩ := Glide.same_position cut eq
      simpa [mode,editedEnds] using allowed gone _ _ cut
    obtain ⟨t,es,loc,run,at_,out,frame⟩ :=
      Split.runs (s:=u) (heap ▸ initial) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal away dis private_ pass
    have go := Routine.branch_runs (Q:=algorithm d) test run
    refine ⟨t,es,loc,(Routine.seq_runs 0 first go).mono (by omega) (by omega),heap ▸ at_,
      Handoff.result_change out heap rfl rfl,?_⟩
    simpa [OutputOwned,heap] using frame

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
