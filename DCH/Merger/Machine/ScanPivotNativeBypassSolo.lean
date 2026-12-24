module

public import DCH.Merger.Machine.ScanPivotNativeBypassCheck
import Mathlib.Tactic

/-! Visit only the exposed single-source interval. The contact row of its mixed predecessor remains intact. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def setup : Small := ops [.assignment (.copy 5 1),.assignment (.copy 5 9),
  .assignment (.copy 4 5),.assignment (.clear 4)]
def repair : Routine 10 9 :=
  .seq 0 (setup.code 0) (.seq 0 Zig.close (Zig.restore.code 0))

theorem install (site : Slice J left arc right g [] Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (nil_ : s.reg 0=.nil) (cur : s.reg 5=.ptr (loc y))
    (base : s.reg 4=Publish.encode loc left.getLast?) (root : s.reg 9=.ptr dir) :
    ∃t,repair.Runs s t (175+76*arc.length) s.size ∧
      Done s t w.heap J loc (arc++[y]) := by
  let b := (((s.put 1 (s.reg 5)).put 9 (s.reg 5)).put 5 (s.reg 4)).put 4 .nil
  have ev : setup.exec s=some b := rfl
  have start := setup.sound 0 ev
  obtain ⟨u,go,wired,f,head_,_⟩ := close_runs (s:=b) st heap site (by simp [openLeft])
    blank ⟨nil_,cur,rfl,base⟩
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp
    (show (arc++[y]).head?≠none by simp)
  have vis : q∈J.visible := by
    have pos : J.visible=left++(arc++[y])++right := by simpa using site.cut
    exact pos ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_head? hq))
  have code : u.reg 1=.ptr (loc q) := by rw [head_,hq];rfl
  have read := (wired.frame _ _ (.inl (by decide : (8 : Fin 9)≠5))).trans (st.refs _ (st.mem_visible vis)).2.2.1
  let v := (u.put 4 (u.reg 5)).put 5 (u.reg 9)
  let t := v.put 9 (.ptr dir)
  have last : Zig.restore.exec u=some t := by
    have a : (ops [.assignment (.copy 5 4),.assignment (.copy 9 5)] : Small).exec u=some v := rfl
    have b : (load 1 8 9).exec v=some t := load_exec code read
    simp only [Zig.restore,Script.exec,a,Option.bind_some,b]
  have act := Routine.seq_runs 0 start.1 (Routine.seq_runs 0 go (Zig.restore.sound 0 last).1)
  have size : u.size=s.size := congrArg Finset.card (wired.keys.trans (congrArg _ heap.symm))
  rw [start.2,size] at act
  refine ⟨t,act.mono ?_ (by simp),wired,?_⟩
  · have bound : setup.cost+1+(140+1+Zig.restore.cost)≤175 := by decide +kernel
    omega
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact f.nil_
    · exact f.base
    · exact f.far_
    · exact root.symm

theorem repair_runs (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (hit : Chord I d p left right) (away : p∉I.side (!d)) (cut : I.visible=left++p::right) :
    ∃n : Memory,repair.Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (175+76*(fresh_).length) w.heap.keys.card ∧ Repaired w n target_ loc := by
  have blank : Blank w.heap loc fresh_ := by
    intro x hx
    obtain ⟨vis,hidden⟩ := List.mem_filter.mp hx
    exact snap.blank _ (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true hidden)
  obtain ⟨y,at_,own,full⟩ := hit.solo (was_exclusive away dis) legal.present cut legal snap.now
  obtain ⟨tail_,rfl⟩ := List.head?_eq_some_iff.mp at_
  obtain ⟨Q,R,part⟩ := List.append_of_mem own
  have site : Slice target_ left fresh_ tail_ (!d) [] Q y :=
    ⟨legal.result,dis,snap.now,⟨R,by simpa using part⟩,⟨_,rfl⟩,fun z hz m => (full z hz m).elim⟩
  obtain ⟨t,go,res⟩ := install (s:=⟨w.regs,w.heap⟩) site snap.staged rfl blank snap.nil_ snap.hi snap.lo
    snap.staged.roots.current
  exact ⟨⟨t.reg,t.heap⟩,go,Mark.final_wiring snap legal missing dis res.wired.keys res.guards
    res.wired.frame res.wired.hit⟩

end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
