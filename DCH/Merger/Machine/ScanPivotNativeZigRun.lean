module

public import DCH.Merger.Machine.ScanPivotNativeZigOpposite
import Mathlib.Tactic

/-! Enter the search from a visible endpoint, save the public guards in live registers and recover the directory address by one backlink read on return. -/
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

def setup : Small := .seq outer (ops [.assignment (.copy 5 9),.assignment (.copy 4 5),
  .assignment (.copy 7 4),.assignment (.clear 2)])
def restore : Small := .seq (ops [.assignment (.copy 5 4),.assignment (.copy 9 5)]) (load 1 8 9)
def run : Routine 10 9 := .seq 0 (setup.code 0) (.seq 0 sweep (restore.code 0))

structure Done (s t : Local) (h : Storage) (J : Inputs) (loc : Point → ℕ)
    (R : List Point) : Prop where
  wired : Wired h t.heap J loc R
  guards : ∀j : Fin 10,j∈[0,4,5,9] → t.reg j=s.reg j

theorem run_search (walk : Trail J left arc right d (J.side d) Q y skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (nil_ : s.reg 0=.nil) (cur : s.reg 1=.ptr (loc y))
    (base : s.reg 4=Publish.encode loc left.getLast?) (root : s.reg 9=.ptr dir) :
    ∃t,run.Runs s t (240+300*(arc.length+skipped.length)) s.size ∧
      Done s t w.heap J loc (arc++[y]) := by
  let m := s.put 7 (Publish.encode loc (J.side d).getLast?)
  have first : outer.exec s=some m := outer_exec st heap walk.site cur nil_ root
  let b := (((m.put 9 (m.reg 5)).put 5 (m.reg 4)).put 4 (m.reg 7)).put 2 .nil
  have ev : setup.exec s=some b := by rw [setup,Script.exec,first];rfl
  have start := setup.sound 0 ev
  obtain ⟨u,go,wired,f,head_⟩ := sweep_runs (s:=b) walk st heap blank ⟨nil_,cur,rfl,base⟩ rfl
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp
    (show (arc++[y]).head?≠none by simp)
  have vis : q∈J.visible := by
    have pos : J.visible=left++(arc++[y])++right := by simpa using walk.site.cut
    exact pos ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_head? hq))
  have code : u.reg 1=.ptr (loc q) := by rw [head_,hq];rfl
  have read := (wired.frame _ _ (.inl (by decide : (8 : Fin 9)≠5))).trans (st.refs _ (st.mem_visible vis)).2.2.1
  let v := (u.put 4 (u.reg 5)).put 5 (u.reg 9)
  let t := v.put 9 (.ptr dir)
  have last : restore.exec u=some t := by
    have a : (ops [.assignment (.copy 5 4),.assignment (.copy 9 5)] : Small).exec u=some v := rfl
    have b : (load 1 8 9).exec v=some t := load_exec code read
    simp only [restore,Script.exec,a,Option.bind_some,b]
  have act := Routine.seq_runs 0 start.1 (Routine.seq_runs 0 go (restore.sound 0 last).1)
  have size : u.size=s.size := congrArg Finset.card (wired.keys.trans (congrArg _ heap.symm))
  rw [start.2,size] at act
  refine ⟨t,act.mono ?_ (by simp),wired,?_⟩
  · have bound : setup.cost+1+(200+1+restore.cost)≤240 := by decide +kernel
    unfold work
    omega
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact f.nil_
    · exact f.base
    · exact f.far_
    · exact root.symm

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
