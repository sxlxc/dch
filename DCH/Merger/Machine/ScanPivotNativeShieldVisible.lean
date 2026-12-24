module

public import DCH.Merger.Machine.ScanPivotNativeShieldIntervals
import Mathlib.Tactic

/-! Find the final public guard on a requested source by following the public predecessor links. The total cost is linear at creation. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def previous (d : Bool) : Small :=
  .branch (.equal 1 0) (assign (.copy 9 4))
    (.seq (load 1 (SharedHandle.side d) 4) (.branch (.equal 4 0) (load 1 1 1) .skip))

def find (d : Bool) : Routine 10 9 := .repeatWhile (.equal 4 0) 0 ((previous d).code 0)

theorem last_step (ev : (previous d).exec s=some t) (zero : s.reg 0=.nil)
    (enter : s.reg 4=.nil) (stop : t.reg 4≠.nil) (unchanged : t.reg 0=.nil) (heap : t.heap=s.heap) :
    (find d).Runs s t (12+12*P.length) s.size := by
  have yes_ : (Comparison.equal 4 0).target s=some true := by simp [Comparison.target,zero,enter]
  have no_ : (Comparison.equal 4 0).target t=some false := by simp [Comparison.target,stop,unchanged]
  have run := Routine.while_step (reg:=0) yes_ ((previous d).sound 0 ev).1 (Routine.while_done no_)
  have cap : (previous d).cost+3≤12 := by cases d <;> decide
  have size : t.size=s.size := by simp [Store.size,heap]
  exact run.mono (by omega) (by simp [size])

theorem find_runs (d : Bool) (initial : Stored D dir l r A B I loc s.heap)
    (cut : I.visible=P++Q) (root : s.reg 9=.ptr dir)
    (zero : s.reg 0=.nil) (enter : s.reg 4=.nil) (cur : s.reg 1=Publish.encode loc P.getLast?) :
    ∃t,(find d).Runs s t (12+12*P.length) s.size ∧
      t.heap=s.heap ∧ t.reg 0=.nil ∧ t.reg 9=.ptr dir ∧
      t.reg 1=Publish.encode loc (P.filter fun q => decide (q∈I.side d)).getLast? := by
  induction P using List.reverseRecOn generalizing s Q with
  | nil =>
    let t := s.put 4 (s.reg 9)
    have test : (Comparison.equal 1 0).target s=some true := by simp [Comparison.target,cur,zero,Publish.encode]
    have ev : (previous d).exec s=some t := by rw [previous,Script.exec,test];rfl
    have halt : t.reg 4≠.nil := by simp [t,Store.put,root]
    exact ⟨t,last_step ev zero enter halt zero rfl,rfl,zero,root,cur⟩
  | append_singleton P x ih =>
    have pos : I.visible=P++x::Q := by simpa using cut
    have vis : x∈I.visible := by simp [pos]
    have addr : s.reg 1=.ptr (loc x) := by simpa [Publish.encode] using cur
    have flag : (Comparison.equal 1 0).target s=some false := by simp [Comparison.target,addr,zero]
    obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
    obtain ⟨tag,read,mark_⟩ := ready_members ready _ vis d
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp vis)))] at read
    let b := s.put 4 tag
    have load_ : (load 1 (SharedHandle.side d) 4).exec s=some b := load_exec addr read
    by_cases here : x∈I.side d
    · have halt : b.reg 4≠.nil := mark_.mpr here
      have off : (Comparison.equal 4 0).target b=some false := by
        simp [Comparison.target,halt,show b.reg 0=.nil from zero]
      have ev : (previous d).exec s=some b := by simp [previous,Script.exec,flag,load_,off]
      exact ⟨b,last_step ev zero enter halt zero rfl,rfl,zero,root,by
        change s.reg 1=_
        simp [addr,here,Publish.encode]⟩
    have nil_ : b.reg 4=.nil := not_not.mp (mt mark_.mp here)
    have test : (Comparison.equal 4 0).target b=some true := by
      simp [Comparison.target,nil_,show b.reg 0=.nil from zero]
    have links := initial.1.neighbors
    rw [pos,List.map_append,List.map_cons] at links
    have link : FingerTree.Code.read s.heap (loc x) 1=some (Publish.encode loc P.getLast?) := by
      simpa [name,Publish.encode,Option.map_map,Function.comp_def] using links.guards.1
    let v := b.put 1 (Publish.encode loc P.getLast?)
    have next_ : (load 1 1 1).exec b=some v := load_exec (s:=b) (i:=loc x) addr link
    have ev : (previous d).exec s=some v := by simp [previous,Script.exec,flag,load_,test,next_]
    obtain ⟨t,rest,heap,blank,dir_,last_⟩ := ih (s:=v) initial pos root zero nil_ rfl
    have check : (Comparison.equal 4 0).target s=some true := by simp [Comparison.target,zero,enter]
    have go := Routine.while_step (reg:=0) check ((previous d).sound 0 ev).1 rest
    have cap : (previous d).cost+2≤12 := by cases d <;> decide
    refine ⟨t,go.mono ?_ (by rw [show v.size=s.size from rfl];simp),heap,blank,dir_,by simpa [here] using last_⟩
    rw [List.length_append,List.length_singleton]
    omega

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
