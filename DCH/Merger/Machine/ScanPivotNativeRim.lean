module

public import DCH.Merger.Machine.ScanPivotNativeBounded
import Mathlib.Tactic

/-! Without a right guard, the two source headers and the vertical tie comparison give the extreme vertex. The left guard comparison detects an empty report. A nonempty report starts its walk at the extreme vertex. -/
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
variable {g : Bool}

def halt : Routine 10 9 := (.skip : Small).code 0
def finish : Routine 10 9 :=
  .seq 0 ((assign (.clear 7)).code 0)
    (.seq 0 walk (.seq 0 ((assign (.copy 4 2)).code 0) Mark.write))
def rim : Routine 10 9 := .seq 0 (openEnd.code 0) (.branch (.equal 1 4) halt finish)
def finishCost (n : ℕ) := 1+1+(walkCost n+1+(1+1+Mark.edge.cost))
def rimCost (n : ℕ) := openEnd.cost+1+(finishCost n+1)

theorem finish_runs {b : Point} (st : Staged w J dir l r A B loc L) (fr : Frame ⟨w.regs,w.heap⟩ s)
    (dis : exclusive J) (cut : J.visible=left++(arc++[b])) (one : ∀q∈arc++[b],q∈J.side g)
    (nil_ : w.regs 0=.nil) (base : w.regs 4=Publish.encode loc left.getLast?)
    (start_ : s.reg 1=.ptr (loc b)) :
    ∃t,finish.Runs s ⟨t.regs,t.heap⟩ (finishCost arc.length) s.size ∧ Mark.Linked w t J loc left (arc++[b]) [] := by
  let a := s.put 7 .nil
  have initial := ((assign (.clear 7)).sound 0 (s:=s) (t:=a) rfl).1
  have keep : Frame s a := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  have fa := fr.trans keep
  obtain ⟨u,go,f,entry⟩ := walk_runs (s:=a) (arc:=arc) (right:=[]) (b:=b) st fa.heap dis
    (by simpa using cut) (one b (by simp)) (fun _ h => one _ (List.mem_append_left _ h))
    ((fa.preserved 0 (by decide)).trans nil_) start_ ((fa.preserved 4 (by decide)).trans base) rfl
  let v := u.put 2 (u.reg 4)
  have swap := ((assign (.copy 4 2)).sound 0 (s:=u) (t:=v) rfl).1
  have fv : Frame ⟨w.regs,w.heap⟩ v := (fa.trans f).trans (by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl)
  have before (q) (hq : q∈left.getLast?) : q∈J.visible := cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hq)
  have after (q) (hq : q∈(arc++[b]).head?) : q∈J.visible := cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hq)
  have inc : Membership v.heap J loc := by rw [fv.heap];exact Mark.members st
  obtain ⟨t,run,wrote⟩ := Mark.write_runs (s:=v) inc before after
    ((fv.preserved 0 (by decide)).trans nil_) entry ((fv.preserved 4 (by decide)).trans base)
  refine ⟨⟨t.reg,t.heap⟩,(Routine.seq_runs 0 initial (Routine.seq_runs 0 go (Routine.seq_runs 0 swap run))).mono le_rfl ?_,
    wrote.size.trans (congrArg _ fv.heap),?_,?_,wrote.hit,by simp⟩
  · change max s.size (max a.size (max u.size u.size))≤s.size
    rw [f.size,keep.size];simp
  · intro j hj
    have ne : j≠3 := by rintro rfl; simp at hj
    exact (wrote.regs _ ne).trans (fv.preserved _ hj)
  · intro i f safe
    exact (wrote.frame _ _ (safe.imp_right And.left)).trans
      (congrArg (fun h => FingerTree.Code.read h i f) fv.heap)

theorem rim_runs (st : Staged w J dir l r A B loc L) (dis : exclusive J)
    (cut : J.visible=left++arc) (one : ∀q∈arc,q∈J.side g)
    (nil_ : w.regs 0=.nil) (base : w.regs 4=Publish.encode loc left.getLast?) :
    ∃t,rim.Runs ⟨w.regs,w.heap⟩ ⟨t.regs,t.heap⟩ (rimCost arc.length) w.heap.keys.card ∧
      Mark.Linked w t J loc left arc [] := by
  let s : Local := ⟨w.regs,w.heap⟩
  obtain ⟨u,ev,end_,kept⟩ := open_exec (s:=s) st rfl st.roots.current nil_
  have first := (openEnd.sound 0 ev).1
  have fr : Frame s u := by
    refine ⟨kept.heap,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact kept.blank
    · exact kept.lo
    · exact kept.hi
    · obtain ⟨_,_,trace⟩ := first
      exact trace_reg (M:=(openEnd.code 0).machine) 9 trace (by decide +kernel)
  have lo : u.reg 4=Publish.encode loc left.getLast? := kept.lo.trans base
  rw [cut] at end_
  cases arc using List.reverseRecOn with
  | nil =>
    have eq : (Comparison.equal 1 4).target u=some true := by simp [Comparison.target,end_,lo]
    have tiny : halt.Runs u u 0 u.size := ((.skip : Small).sound 0 (s:=u) (t:=u) rfl).1
    have go := Routine.branch_runs (P:=halt) (Q:=finish) eq tiny
    rw [fr.size] at go
    refine ⟨⟨u.reg,u.heap⟩,(Routine.seq_runs 0 first go).mono (by unfold rimCost;omega)
      (by change max s.size (max s.size s.size)≤s.size;simp),congrArg _ fr.heap,fr.preserved,?_,by simp,by simp⟩
    intro i f _
    change FingerTree.Code.read u.heap _ _=_
    rw [fr.heap]
  | append_singleton arc b =>
    have hit : b∈J.visible := cut ▸ List.mem_append_right _ (by simp)
    have cur : u.reg 1=.ptr (loc b) := by simpa [Publish.encode] using end_
    have ne : u.reg 1≠u.reg 4 := by
      rw [cur,lo]
      cases key : left.getLast? with
      | none => simp [Publish.encode]
      | some q =>
        have hq : q∈J.visible := cut ▸ List.mem_append_left _ (List.mem_of_getLast? key)
        have nd : J.visible.Nodup := (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
        rw [cut] at nd
        intro eq
        have id := st.unique _ (st.mem_visible hit) _ (st.mem_visible hq) (Word.ptr.inj eq)
        exact (List.nodup_append'.mp nd).2.2 (List.mem_of_getLast? key) (id ▸ List.mem_append_right _ List.mem_cons_self)
    have eq : (Comparison.equal 1 4).target u=some false := by simp [Comparison.target,ne]
    obtain ⟨t,run,out⟩ := finish_runs st fr dis cut one nil_ base cur
    have go := Routine.branch_runs (P:=halt) (Q:=finish) eq run
    rw [fr.size] at go
    refine ⟨t,(Routine.seq_runs 0 first go).mono ?_ (by change max s.size (max s.size s.size)≤s.size;simp),out⟩
    simp only [rimCost,finishCost,walkCost,List.length_append,List.length_singleton,add_mul,one_mul]
    omega

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
