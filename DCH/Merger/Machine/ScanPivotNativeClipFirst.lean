module

public import DCH.Merger.Machine.ScanPivotNativeClipPick
import Mathlib.Tactic

/-! Starting at the last visible insertion, recover the first visible insertion by scanning backward. The cursor stops exactly at the new incoming bridge, even if a long prefix of the replacement is hidden. -/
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
variable {b : Point} {mid seen : List Point} {g : Bool}

def toLast : Small := ops [.assignment (.copy 8 1),.assignment (.copy 8 9),.assignment (.clear 7)]
def toHead : Small := ops [.assignment (.copy 4 2),.assignment (.copy 9 8),.read 8 8 9]
def discover : Routine 10 9 := .seq 0 (toLast.code 0) (.seq 0 Tangent.walk (toHead.code 0))

theorem discover_runs (st : Staged w J dir l r A B loc seen) (dis : exclusive J)
    (cut : J.visible=left++mid++right) (one : ∀q∈mid,q∈J.side g)
    (picked : Picked ⟨w.regs,w.heap⟩ s loc left mid) (ne : mid≠[])
    (nil_ : w.regs 0=.nil) (base : w.regs 4=Publish.encode loc left.getLast?) :
    ∃t,discover.Runs s t (15+76*mid.length) s.size ∧ Picked ⟨w.regs,w.heap⟩ t loc left mid ∧
      t.reg 1=Publish.encode loc mid.head? ∧ t.reg 2=w.regs 4 := by
  obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize mid.getLast ne=q at eq
  subst mid
  let a := ((s.put 1 (s.reg 8)).put 9 (s.reg 8)).put 7 .nil
  have setup := (toLast.sound 0 (s:=s) (t:=a) rfl).1
  have last : s.reg 8=.ptr (loc q) := by simpa [Publish.encode] using picked.winner
  have split : J.visible=left++xs++q::right := by simpa using cut
  obtain ⟨u,run,frame,entry⟩ := Tangent.walk_runs (s:=a) st picked.heap dis split (one q (by simp))
    (fun _ h => one _ (List.mem_append_left _ h))
    ((picked.preserved 0 (by decide)).trans nil_) last ((picked.preserved 4 (by decide)).trans base) rfl
  have high : q∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_right _ (by simp))
  have parent := (st.refs _ (st.mem_visible high)).2.2.1
  let t := ((u.put 2 (u.reg 4)).put 8 (u.reg 9)).put 9 (w.regs 9)
  have top : u.reg 9=.ptr (loc q) := (frame.preserved 9 (by decide)).trans last
  have low : u.reg 4=w.regs 4 := (frame.preserved 4 (by decide)).trans (picked.preserved 4 (by decide))
  have same : u.heap=w.heap := frame.heap.trans picked.heap
  have back : toHead.exec u=some t := by
    obtain ⟨row,lk,field⟩ := fetch parent
    simp [toHead,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,top,same,lk,field,t,st.roots.current]
  refine ⟨t,(Routine.seq_runs 0 setup (Routine.seq_runs 0 run (toHead.sound 0 back).1)).mono ?_ ?_,
    ⟨⟨same,?_⟩,?_⟩,entry,?_⟩
  · rw [show toLast.cost=6 by decide,show toHead.cost=6 by decide]
    simp only [Tangent.walkCost,show Tangent.bodyCost=74 by decide,List.length_append,List.length_singleton]
    omega
  · rw [frame.size]
    change max s.size (max s.size s.size)≤s.size
    simp
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact (frame.preserved 0 (by decide)).trans (picked.preserved 0 (by decide))
    · exact low
    · exact (frame.preserved 5 (by decide)).trans (picked.preserved 5 (by decide))
    · simp [t,Store.put]
  · exact (show t.reg 8=u.reg 9 by simp [t,Store.put]).trans ((frame.preserved 9 (by decide)).trans picked.winner)
  · simpa [t,Store.put] using low

def mark : Routine 10 9 := .seq 0 discover Mark.write

theorem mark_runs (st : Staged w J dir l r A B loc seen) (dis : exclusive J)
    (cut : J.visible=left++mid++right) (one : ∀q∈mid,q∈J.side g)
    (picked : Picked ⟨w.regs,w.heap⟩ s loc left mid) (ne : mid≠[])
    (nil_ : w.regs 0=.nil) (base : w.regs 4=Publish.encode loc left.getLast?) :
    ∃m,mark.Runs s ⟨m.regs,m.heap⟩ (27+76*mid.length) s.size ∧ Crossing.Started w m J loc left mid := by
  obtain ⟨u,run,f,entry,prev⟩ := discover_runs st dis cut one picked ne nil_ base
  have before q (hq : q∈left.getLast?) : q∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hq))
  have after q (hq : q∈mid.head?) : q∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_head? hq))
  have inc : Membership u.heap J loc := by rw [f.heap];exact Mark.members st
  obtain ⟨t,act,wrote⟩ := Mark.write_runs inc before after ((f.preserved 0 (by decide)).trans nil_)
    entry (prev.trans base)
  refine ⟨⟨t.reg,t.heap⟩,(Routine.seq_runs 0 run act).mono ?_ (max_le le_rfl run.output_size),
    wrote.size.trans (congrArg _ f.heap),?_,(wrote.regs 8 (by decide)).trans f.winner,?_,wrote.hit⟩
  · rw [show Mark.edge.cost=11 by decide]
    omega
  · intro j hj
    have diff : j≠3 := by rintro rfl;simp at hj
    exact (wrote.regs _ diff).trans (f.preserved _ hj)
  · intro i f_ safe
    exact (wrote.frame i f_ safe).trans (congrArg (fun k => FingerTree.Code.read k i f_) f.heap)

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
