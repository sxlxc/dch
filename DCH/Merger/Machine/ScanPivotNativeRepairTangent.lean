module

public import DCH.Merger.Machine.ScanPivotNativeRim
import Mathlib.Tactic

/-! Repair the whole interval whenever the reported points and the optional right guard share a source. Only the guard and handles reached from it are read. The source itself is selected by resident ownership fields. -/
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

namespace Tangent

def code : Routine 10 9 := .branch (.equal 5 0) rim bounded

theorem bounds (n : ℕ) : rimCost n≤131+76*n ∧ boundedCost n≤131+76*n := by
  have r : rimCost 0=125 := by decide
  have b : boundedCost 0=131 := by decide
  simp only [boundedCost,rimCost,finishCost,walkCost,show bodyCost=74 by decide,add_mul,one_mul,zero_mul]
    at b r ⊢
  omega

theorem repair (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points) (dis : exclusive target_)
    (one : ∃g,∀q∈fresh_++right.head?.toList,q∈(target_).side g) :
    ∃m : Memory,code.Runs ⟨w.regs,w.heap⟩ ⟨m.regs,m.heap⟩ (132+76*(fresh_).length) w.heap.keys.card ∧
      Repaired w m target_ loc := by
  obtain ⟨g,all_⟩ := one
  have body (q) (hq : q∈fresh_) := all_ q (List.mem_append_left _ hq)
  have done_ {m : Memory} := Mark.completed (m:=m) snap legal gone dis g body
  let s : Local := ⟨w.regs,w.heap⟩
  obtain ⟨r,b⟩ := bounds (fresh_).length
  cases right with
  | nil =>
    obtain ⟨t,run,linked⟩ := rim_runs (arc:=fresh_) (left:=left) snap.staged dis
      (by simpa using snap.now) body snap.nil_ snap.lo
    have check : (Comparison.equal 5 0).target s=some true := by
      simp [Comparison.target,s,snap.hi,snap.nil_,Publish.encode]
    have go := Routine.branch_runs (P:=rim) (Q:=bounded) check run
    exact ⟨t,go.mono (by omega) (max_self _).le,done_ linked⟩
  | cons q qs =>
    obtain ⟨t,run,linked⟩ := bounded_runs snap.staged dis snap.now (all_ q (by simp)) body
      snap.nil_ snap.lo snap.hi
    have check : (Comparison.equal 5 0).target s=some false := by
      simp [Comparison.target,s,snap.hi,snap.nil_,Publish.encode]
    have go := Routine.branch_runs (P:=rim) (Q:=bounded) check run
    exact ⟨t,go.mono (by omega) (max_self _).le,done_ linked⟩

def Run (I J : Inputs) (p : Point) : Prop :=
  ∀left right,I.visible=left++p::right → ∃g,∀q∈I.report J++right.head?.toList,q∈J.side g

def update : Bool → Routine 10 9 := replace code

theorem update_runs (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (one : Run I target_ p) :
    ∃t es loc,(update d).Runs s t (272+37*L.length+127*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨t,loc,run,result⟩ := end_to_end initial ready rfl align_ arg root packet legal gone away
    dis private_ cut code (132+76*(fresh_).length)
    (fun _ _ _ _ _ _ _ snap => repair snap legal (absent ready legal gone away) dis (one _ _ cut))
  rw [clock_closed] at run
  exact ⟨t,es,loc,run.mono (by omega) le_rfl,⟨reg,ready⟩,result⟩

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
