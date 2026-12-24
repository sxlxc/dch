module

public import DCH.Merger.Machine.ScanPivotNativeZigLast
import Mathlib.Tactic

/-! Close the final run after either source is exhausted. The final current locator is retained for returning to the merger directory, including when the right side of the window is open. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

theorem close_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y) (closed : ¬openLeft left.getLast? P)
    (blank : Blank w.heap loc arc) (arg : Args s loc left P y) :
    ∃t,close.Runs s t (140+76*arc.length) s.size ∧ Wired w.heap t.heap J loc (arc++[y]) ∧
      Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head? ∧ t.reg 2≠.nil := by
  let h := setField w.heap (loc y) 5 .nil
  let b : Local := {s with heap:=h}
  have live : loc y∈w.heap.keys := Retained.read_live (st.refs _ (st.mem_visible site.visible)).2.2.1
  have ev : erase.exec s=some b := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
    simp [erase,Script.exec,Atom.exec,arg.cur,arg.zero,b,heap,h,setField,lk]
  have first := erase.sound 0 ev
  have frame i f (safe : f≠5 ∨ i≠loc y) :
      FingerTree.Code.read h i f=FingerTree.Code.read w.heap i f := by
    have ne : ¬(i=loc y ∧ f=5) := by tauto
    simp [h,set_read live,ne]
  have staged := Crossing.retarget (m:={w with heap:=h}) st rfl (fun _ _ ne => frame _ _ (.inl ne))
  have empty : Blank h loc (arc++[y]) := by
    intro x hx
    rcases List.mem_append.mp hx with a|e
    · exact (frame _ _ (.inr (Crossing.apart st site.cut a List.mem_cons_self))).trans (blank x a)
    · simp [List.mem_singleton.mp e,h,set_read live]
  obtain ⟨u,go,wired,f,cur⟩ := end_runs (s:=b) staged rfl site closed empty
    ⟨arg.zero,arg.cur,arg.cand,arg.base⟩
  let t := u.put 2 (u.reg 1)
  have done_ := ((assign (.copy 1 2)).sound 0 (s:=u) (t:=t) rfl).1
  have size : u.size=b.size := congrArg Finset.card wired.keys
  have act := Routine.seq_runs 0 first.1 (Routine.seq_runs 0 go done_)
  rw [size,first.2] at act
  refine ⟨t,act.mono (by rw [show erase.cost=1 by decide,show (assign (.copy 1 2) : Small).cost=1 by decide];omega) (by simp),⟨wired.keys.trans (set_keys ..),?_,wired.hit⟩,
    ⟨f.nil_,f.base,f.far_⟩,cur,?_⟩
  · intro i j safe
    exact (wired.frame _ _ safe).trans (frame _ _ (safe.imp_right fun none_ eq =>
      none_ (by simp [eq])))
  · change u.reg 1≠.nil
    rw [cur]
    cases arc <;> simp [Publish.encode]

def body : Routine 10 9 :=
  .seq 0 (gate.code 0) (.branch (.equal 2 0) (round.code 0) close)

def sweep : Routine 10 9 := .repeatWhile (.equal 2 0) 0 body

theorem active (site : Slice J left arc right d (P++[x]) Q y)
    (live : Live left.getLast? x) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (arg : Args s loc left (P++[x]) y) :
    ∃u,Tangent.Frame s u ∧ Args u loc left (P++[x]) y ∧
      ∀t,round.exec u=some t → body.Runs s t 298 s.size := by
  obtain ⟨u,ev,f,flag⟩ := gate_exec site st heap arg
  have yes_ := flag.mpr ⟨x,by simp,live⟩
  have cmp : (Comparison.equal 2 0).target u=some true := by
    simp [Comparison.target,yes_,f.preserved 0 (by decide),arg.zero]
  refine ⟨u,f.toFrame,arg.keep f,?_⟩
  intro t go
  have act := Routine.branch_runs (P:=round.code 0) (Q:=close) cmp (round.sound 0 go).1
  rw [f.size] at act
  exact (Routine.seq_runs 0 (gate.sound 0 ev).1 act).mono (by decide +kernel) (by simp)

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
