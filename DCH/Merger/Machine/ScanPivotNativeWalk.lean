module

public import DCH.Merger.Machine.ScanPivotNativeAttempt
import Mathlib.Tactic

/-! On a single-source final run, the predecessor loop makes exactly one successful advance per report point and one terminal comparison. Both sources use identical text. -/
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
variable {b : Point} {g : Bool}

def walk : Routine 10 9 := .repeatWhile (.equal 7 0) 0 body
def walkCost (n : ℕ) := (n+1)*(bodyCost+2)+1

theorem walk_runs (st : Staged w J dir l r A B loc L) (heap : s.heap=w.heap) (dis : exclusive J)
    (cut : J.visible=left++arc++b::right) (src : b∈J.side g) (one : ∀q∈arc,q∈J.side g)
    (nil_ : s.reg 0=.nil) (entry : s.reg 1=.ptr (loc b))
    (base : s.reg 4=Publish.encode loc left.getLast?) (start_ : s.reg 7=.nil) :
    ∃t,walk.Runs s t (walkCost arc.length) s.size ∧ Frame s t ∧
      t.reg 1=Publish.encode loc (arc++[b]).head? := by
  induction arc using List.reverseRecOn generalizing s b right with
  | nil =>
    have vis : b∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
    have old (x) (hx : x∈left.getLast?) : x∈J.visible :=
      cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hx))
    obtain ⟨route⟩ : Nonempty (SourcePred s.heap J loc b) := heap ▸ PaperReplace.staged_source st vis
    have geo := route.geom
    rw [same_side dis src] at geo
    have halt := stop (left:=left) geo (by simpa using
      (Publish.previous_of_cut (show J.visible=left++b::right by simpa using cut)))
    obtain ⟨t,act,done_⟩ := body_runs st heap nil_ entry base vis old route
    rw [halt] at done_
    have enter : (Comparison.equal 7 0).target s=some true := by simp [Comparison.target,start_,nil_]
    have stop_ : (Comparison.equal 7 0).target t=some false := by
      have ne : t.reg 7≠.nil := fun h => done_.scanning.mp h rfl
      simp [Comparison.target,done_.preserved 0 (by decide),nil_,ne]
    have go := Routine.while_step (reg:=0) enter act (Routine.while_done stop_)
    rw [done_.size] at go
    exact ⟨t,go.mono (by simp [walkCost]) (by simp),done_.toFrame,done_.cur⟩
  | append_singleton arc q ih =>
    have vis : b∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
    have old (x) (hx : x∈left.getLast?) : x∈J.visible :=
      cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hx))
    obtain ⟨route⟩ : Nonempty (SourcePred s.heap J loc b) := heap ▸ PaperReplace.staged_source st vis
    have geo := route.geom
    rw [same_side dis src] at geo
    have hq := one q (by simp)
    have next := (advance (left:=left) (arc:=arc) (right:=right) (by simpa using cut) src hq geo).1
    obtain ⟨u,act,done_⟩ := body_runs st heap nil_ entry base vis old route
    rw [next] at done_
    have enter : (Comparison.equal 7 0).target s=some true := by simp [Comparison.target,start_,nil_]
    obtain ⟨t,tail,frame,out⟩ := ih (s:=u) (b:=q) (right:=b::right) (done_.heap.trans heap)
      (by simpa using cut) hq (fun _ h => one _ (List.mem_append_left _ h))
      ((done_.preserved 0 (by decide)).trans nil_) done_.cur
      ((done_.preserved 4 (by decide)).trans base) (done_.scanning.mpr (by simp))
    have go := Routine.while_step (reg:=0) enter act tail
    rw [done_.size] at go
    refine ⟨t,go.mono ?_ (by simp),done_.toFrame.trans frame,?_⟩
    · simp only [walkCost,List.length_append,List.length_singleton,add_mul,one_mul]
      omega
    · cases arc <;> exact out

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
