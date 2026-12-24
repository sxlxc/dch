module

public import DCH.Merger.Machine.ScanPivotNativeWalk
import Mathlib.Tactic

/-! Read the rightmost new handle from the right guard and disambiguate an empty report by comparing the cursor with the original guard. This prepares the two boundary writes without a list traversal. -/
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

def prepare : Small := ops [.assignment (.copy 1 8),.assignment (.copy 5 1),.assignment (.copy 4 2)]
def shift : Small := .branch (.equal 1 8)
  (.seq (assign (.clear 1)) (assign (.copy 4 8)))
  (.seq (assign (.copy 8 1)) (assign (.copy 7 8)))
def extract : Routine 10 9 :=
  .seq 0 (prepare.code 0) (.seq 0 (narrow report (ownPrevious.code 5)) (shift.code 0))
def extractCost := prepare.cost+1+(ownPrevious.cost+1+shift.cost)

theorem extract_runs (st : Staged w J dir l r A B loc L) (heap : s.heap=w.heap) (dis : exclusive J)
    (cut : J.visible=left++arc++b::right) (src : b∈J.side g) (one : ∀q∈arc,q∈J.side g)
    (nil_ : s.reg 0=.nil) (entry : s.reg 1=Publish.encode loc (arc++[b]).head?)
    (base : s.reg 4=Publish.encode loc left.getLast?) (stop_ : s.reg 5=.ptr (loc b)) :
    ∃t,extract.Runs s t extractCost s.size ∧ Frame s t ∧ t.reg 2=s.reg 4 ∧
      t.reg 1=Publish.encode loc arc.head? ∧ t.reg 8=Publish.encode loc (left++arc).getLast? := by
  have vis : b∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨route⟩ : Nonempty (SourcePred s.heap J loc b) := heap ▸ PaperReplace.staged_source st vis
  let a := ((s.put 8 (s.reg 1)).put 1 (s.reg 5)).put 2 (s.reg 4)
  let v := (widen a).put 32 (Publish.encode loc (route.prior.map Cell.point))
  let u := select report v
  have initial := (prepare.sound 0 (s:=s) (t:=a) rfl).1
  have step : ownPrevious.exec (widen a)=some v :=
    ownPrevious_exec (s:=widen a) (I:=J) (loc:=loc) (p:=b) route stop_ nil_
  have read_ : (narrow report (ownPrevious.code 5)).Runs a u ownPrevious.cost s.size := by
    have first := runs report _ read_ports (ownPrevious.sound 5 step).1
    rwa [select_widen] at first
  have runs_ {t} (ev : shift.exec u=some t) : extract.Runs s t extractCost s.size :=
    (Routine.seq_runs 0 initial (Routine.seq_runs 0 read_ (shift.sound 0 ev).1)).mono le_rfl (by
      change max s.size (max s.size s.size) ≤ _
      simp)
  have front : u.reg 8=Publish.encode loc (arc++[b]).head? := entry
  have rear : u.reg 1=.ptr (loc b) := stop_
  cases arc with
  | nil =>
    refine ⟨(u.put 1 .nil).put 8 (u.reg 4),runs_ ?_,⟨rfl,?_⟩,rfl,rfl,?_⟩
    · simp [shift,Script.exec,Comparison.target,front,rear,Publish.encode,assign,Atom.exec,Assignment.eval,Store.put]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl
    · simp [Store.put,show u.reg 4=Publish.encode loc left.getLast? from base]
  | cons q qs =>
    have hq : q∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have nd : J.visible.Nodup := (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
    rw [cut] at nd
    have neq : loc b≠loc q := fun eq =>
      (List.nodup_append'.mp nd).2.2 (List.mem_append_right _ List.mem_cons_self)
        (st.unique _ (st.mem_visible vis) _ (st.mem_visible hq) eq ▸ List.mem_cons_self)
    refine ⟨(u.put 1 (u.reg 8)).put 8 (u.reg 7),runs_ ?_,⟨rfl,?_⟩,rfl,?_,?_⟩
    · simp [shift,Script.exec,Comparison.target,front,rear,Publish.encode,neq,assign,Atom.exec,Assignment.eval,Store.put]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl
    · simpa [Store.put] using front
    · let ys := q::qs
      obtain ⟨ps,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast (show ys≠[] by simp [ys]))
      have geo := route.geom
      rw [same_side dis src] at geo
      let z := ys.getLast (by simp [ys])
      have last : ys=ps++[z] := eq
      have hz : z∈ys := by simp [z]
      have tail := (advance (left:=left) (arc:=ps) (right:=right) (by
        rw [cut,show q::qs=ps++[z] from last,List.append_assoc left ps [z]]) src (one _ hz) geo).2
      change Publish.encode loc (route.prior.map Cell.point)=_
      rw [tail,show q::qs=ps++[z] from last]
      simp

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
