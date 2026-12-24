module

public import DCH.Merger.Machine.ScanPivotNativeClipRoute
import Mathlib.Tactic

/-! One finite pointer loop visits every inserted row exactly once, charging the candidate test, each successor step and the final halt. The work is linear in the supplied packet, including hidden candidates. -/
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

namespace Clip

def step (d : Bool) : Small :=
  .seq inspect (.branch (.equal 7 5) (assign (.copy 7 2)) (advance d))
def sweep (d : Bool) : Routine 10 9 := .repeatWhile (.equal 2 0) 0 ((step d).code 0)
def sweepCost (d : Bool) (n : ℕ) := n*((step d).cost+2)+1

variable {edge : Option Point} {b : Point}

theorem sweep_runs (q : Point) (st : Staged w J dir l r A B loc L) (heap : s.heap=w.heap)
    (path : Route w.heap d loc (q::arc)) (members : ∀x∈q::arc,x∈J.points)
    (uniq : ((q::arc).map loc).Nodup) (prior : ∀x∈edge,x∈J.points) (high : b∈J.points)
    (zero : s.reg 0=.nil) (guard_ : s.reg 1=.ptr (loc b)) (flag : s.reg 2=.nil)
    (base : s.reg 4=Publish.encode loc edge) (stop_ : s.reg 5=Publish.encode loc (q::arc).getLast?)
    (cur : s.reg 7=.ptr (loc q)) :
    ∃t,(sweep d).Runs s t (sweepCost d (q::arc).length) s.size ∧ t.heap=s.heap ∧
      t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 ∧
      t.reg 4=Publish.encode loc ((q::arc).foldl (selectPoint b) edge) := by
  induction arc generalizing q s edge with
  | nil =>
    have at_ x (hx : x∈J.points) : Tangent.At s.heap (loc x) x := heap ▸ Tangent.fields st hx
    obtain ⟨u,ev,held,out⟩ := inspect_exec (fun _ h => at_ _ (prior _ h))
      (at_ _ (members q List.mem_cons_self)) (at_ _ high) base cur guard_ zero
    let t := u.put 2 (u.reg 7)
    have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,flag,zero]
    have act : (step d).exec s=some t := by
      simp [step,Script.exec,ev,Comparison.target,held.cand,held.last,cur,stop_,Publish.encode,t,assign,Atom.exec,Assignment.eval]
    have halt : (Comparison.equal 2 0).target t=some false := by
      simp [Comparison.target,t,Store.put,held.cand,held.nil_,zero,cur]
    have run := Routine.while_step (reg:=0) enter ((step d).sound 0 act).1 (Routine.while_done halt)
    have size : t.size=s.size := by simp [t,Store.put,Store.size,held.heap]
    rw [size] at run
    exact ⟨t,run.mono (by simp [sweepCost]) (by simp),held.heap,held.nil_,held.cur,held.edge,out⟩
  | cons y ys ih =>
    have at_ x (hx : x∈J.points) : Tangent.At s.heap (loc x) x := heap ▸ Tangent.fields st hx
    obtain ⟨u,ev,held,out⟩ := inspect_exec (fun _ h => at_ _ (prior _ h))
      (at_ _ (members q List.mem_cons_self)) (at_ _ high) base cur guard_ zero
    have route : Next u.heap d loc q y := by rw [held.heap,heap];exact path.1
    obtain ⟨z,move,same,key,nil_,saved⟩ := advance_exec route (held.cand.trans cur)
    have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,flag,zero]
    have last : s.reg 5=Publish.encode loc (y::ys).getLast? := by simpa using stop_
    have diff : s.reg 7≠s.reg 5 := by
      rw [cur,last]
      cases h : (y::ys).getLast? with
      | none => simp [Publish.encode]
      | some x =>
        intro eq
        exact (List.nodup_cons.mp uniq).1
          (List.mem_map.mpr ⟨x,List.mem_of_getLast? h,(Word.ptr.inj eq).symm⟩)
    have act : (step d).exec s=some z := by
      simp [step,Script.exec,ev,Comparison.target,held.cand,held.last,diff,move]
    have clean : z.reg 0=s.reg 0 := (saved 0 (by decide)).trans held.nil_
    have ready : z.reg 1=s.reg 1 := (saved 1 (by decide)).trans held.cur
    have low : z.reg 9=s.reg 9 := (saved 9 (by decide)).trans held.edge
    have mem x (hx : x∈selectPoint b edge q) : x∈J.points := by
      rcases selected (L:=[q]) hx with old|new
      · exact prior _ old
      · exact members _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp new)))
    obtain ⟨t,tail,h,ok,top,edge_,scan⟩ := ih y (s:=z) (same.trans (held.heap.trans heap))
      path.2 (fun _ h => members _ (List.mem_cons_of_mem _ h)) (List.nodup_cons.mp uniq).2 mem
      (clean.trans zero) (ready.trans guard_) nil_ ((saved 4 (by decide)).trans out)
      ((saved 5 (by decide)).trans (held.last.trans last)) key
    have run := Routine.while_step (reg:=0) enter ((step d).sound 0 act).1 tail
    have size : z.size=s.size := by simp [Store.size,same,held.heap]
    rw [size] at run
    refine ⟨t,run.mono ?_ (by simp),h.trans (same.trans held.heap),ok.trans clean,
      top.trans ready,edge_.trans low,scan⟩
    simp only [sweepCost,List.length_cons,add_mul,one_mul]
    omega

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
