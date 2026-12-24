module

public import DCH.Merger.Machine.ScanPivotNativeTurn
import Mathlib.Tactic

/-! Follow a source predecessor, compare it against the left guard and either move the cursor or terminate. Absent guards and exhausted source chains are handled in the same program. -/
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
variable {b : Point} {edge prev : Option Point}

def check : Small := .branch (.equal 7 0) (assign (.copy 1 7))
  (.branch (.equal 4 0) stepLeft turn)

structure Attempt (s t : Local) (loc : Point → ℕ) (b : Point) (hit : Option Point) : Prop extends Frame s t where
  cur : t.reg 1=.ptr (loc (hit.getD b))
  scanning : t.reg 7=.nil ↔ hit≠none

theorem check_exec (nil_ : s.reg 0=.nil) (entry : s.reg 1=.ptr (loc b))
    (base : s.reg 4=Publish.encode loc edge)
    (cand : s.reg 7=Publish.encode loc prev)
    (cur : At s.heap (loc b) b) (fixed : ∀x∈edge,At s.heap (loc x) x)
    (read : ∀x∈prev,At s.heap (loc x) x) :
    ∃t,check.exec s=some t ∧ Attempt s t loc b (take b edge prev) := by
  cases prev with
  | none =>
    refine ⟨s.put 7 (s.reg 1),?_,⟨⟨rfl,?_⟩,?_,?_⟩⟩
    · simp [check,Script.exec,cand,Publish.encode,nil_,Comparison.target,assign,Atom.exec,Assignment.eval]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl
    · simpa [Store.put,take] using entry
    · simp [Store.put,take,entry]
  | some q =>
    have next : s.reg 7=.ptr (loc q) := cand
    cases edge with
    | none =>
      refine ⟨(s.put 1 (s.reg 7)).put 7 .nil,?_,⟨⟨rfl,?_⟩,?_,?_⟩⟩
      · simp [check,Script.exec,next,base,Publish.encode,nil_,Comparison.target,stepLeft,assign,Atom.exec,Assignment.eval]
      · intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl <;> rfl
      · simp [Store.put,take,next]
      · simp [Store.put,take]
    | some a =>
      obtain ⟨t,go,frame,final_,scan⟩ := turn_exec (fixed a rfl) (read q rfl) cur base next entry
      refine ⟨t,?_,frame,?_,?_⟩
      · simp [check,Script.exec,Comparison.target,base,Publish.encode,next,nil_,go]
      · rw [final_,take]
        split <;> rfl
      · rw [scan,take]
        by_cases pass : test b q a <;> simp [pass]

def body : Routine 10 9 := .seq 0 (narrow report (ownPrevious.code 5)) (check.code 0)
def bodyCost := ownPrevious.cost+1+check.cost

theorem read_ports : Fits report (ownPrevious.code 5) := by unfold Fits; decide +kernel

theorem body_runs (st : Staged w J dir l r A B loc L) (heap : s.heap=w.heap)
    (nil_ : s.reg 0=.nil) (entry : s.reg 1=.ptr (loc b)) (base : s.reg 4=Publish.encode loc edge)
    (visible : b∈J.visible) (fixed : ∀x∈edge,x∈J.visible) (src : SourcePred s.heap J loc b) :
    ∃t,body.Runs s t bodyCost s.size ∧ Attempt s t loc b (take b edge (src.prior.map Cell.point)) := by
  let prior := src.prior.map Cell.point
  let v := (widen s).put 32 (Publish.encode loc prior)
  let u := select report v
  have own : ownPrevious.exec (widen s)=some v := ownPrevious_exec (s:=widen s) (I:=J) (loc:=loc) (p:=b) src entry nil_
  have start : (narrow report (ownPrevious.code 5)).Runs s u ownPrevious.cost s.size := by
    have first := runs report _ read_ports (ownPrevious.sound 5 own).1
    rwa [select_widen] at first
  have member (x : Point) (hx : x∈prior) : x∈J.points := by
    have geo : Publish.Previous (upperVertices (J.side (chooseSide J b)).toFinset) b prior := src.geom
    rw [show prior=some x from hx] at geo
    exact side_subset J _ (upperVertices_subset _ geo.1)
  have at_ x (hx : x∈J.points) : At u.heap (loc x) x := by
    change At s.heap _ _
    rw [heap]
    exact fields st hx
  obtain ⟨t,ev,attempt⟩ := check_exec (s:=u) (edge:=edge) (prev:=prior) (loc:=loc) (b:=b)
    nil_ entry base rfl (at_ _ (upperVertices_subset _ (mem_upperChain.mp visible)))
    (fun x hx => at_ _ (upperVertices_subset _ (mem_upperChain.mp (fixed x hx))))
    (fun x hx => at_ _ (member x hx))
  refine ⟨t,(Routine.seq_runs 0 start (check.sound 0 ev).1).mono le_rfl (max_self _).le,?_,
    attempt.cur,attempt.scanning⟩
  refine Frame.trans (t:=u) ⟨rfl,?_⟩ attempt.toFrame
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rfl

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
