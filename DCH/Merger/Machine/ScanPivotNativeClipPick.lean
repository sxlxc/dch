module

public import DCH.Merger.Machine.ScanPivotNativeClipLoop
import Mathlib.Tactic

/-! Compute the last visible insertion with the physical sweep. Save the old guard in the directory register and reload the directory through the right handle. Equality with the old guard identifies an empty insertion window. -/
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
variable {b : Point} {mid : List Point}

def setup : Small := ops [.assignment (.copy 1 7),.assignment (.copy 5 1),.assignment (.copy 8 5),
  .assignment (.copy 4 9),.assignment (.clear 2)]
def back : Small := ops [.assignment (.copy 4 8),.assignment (.copy 9 4),.assignment (.copy 1 5),
  .read 1 8 9]
def pick (d : Bool) : Routine 10 9 :=
  .seq 0 ((Mark.ends d).code 0) (.seq 0 (setup.code 0) (.seq 0 (sweep d) (back.code 0)))

structure Picked (s t : Local) (loc : Point → ℕ) (left mid : List Point) : Prop extends Tangent.Frame s t where
  winner : t.reg 8=Publish.encode loc (left++mid).getLast?

theorem pick_runs (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left (b::right) loc)
    (nonempty : L≠[]) (report : fresh_=mid++arc) (shape : mid=L ∨ arc=[] ∧ mid⊆L) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,(pick d).Runs s t (40+82*L.length) s.size ∧ Picked s t loc left mid := by
  let s : Local := ⟨w.regs,w.heap⟩
  have ne : xs≠[] := fun eq => nonempty (by rw [←update.inserts,eq];rfl)
  obtain ⟨z,ev,heap,lo,hi,_,fixed⟩ := Mark.ends_exec update (List.head?_eq_some_head ne)
    (List.getLast?_eq_some_getLast ne)
  let f := (((((z.put 7 (z.reg 1)).put 1 (z.reg 5)).put 5 (z.reg 8)).put 9 (z.reg 4)).put 2 .nil)
  have first := ((Mark.ends d).sound 0 ev).1
  have second := (setup.sound 0 (s:=z) (t:=f) rfl).1
  have fs : f.size=s.size := by change z.size=s.size;exact congrArg (fun k => k.keys.card) heap
  have high : b∈(target_).visible := snap.now ▸ List.mem_append_right _ List.mem_cons_self
  have point := upperVertices_subset _ (mem_upperChain.mp high)
  have parent := (snap.staged.refs _ (snap.staged.mem_visible high)).2.2.1
  have old_ q (hq : q∈left.getLast?) : q∈(target_).points :=
    upperVertices_subset _ (mem_upperChain.mp (show q∈(target_).visible from snap.now ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hq))))
  have facts_ := facts update
  have cut : (target_).visible=left++mid++arc++b::right := by simp [snap.now,report]
  have win := last_visible cut shape facts_.members facts_.increasing
  have highR : f.reg 1=.ptr (loc b) := (fixed 5 (by decide)).trans snap.hi
  have pick_ : f.reg 7=Publish.encode loc L.head? := by
    rw [←update.inserts,List.head?_map,List.head?_eq_some_head ne]
    exact lo
  have last : f.reg 5=Publish.encode loc L.getLast? := by
    rw [←update.inserts,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    exact hi
  have scan : ∃u,(sweep d).Runs f u (sweepCost d L.length) f.size ∧ u.heap=f.heap ∧
      u.reg 0=f.reg 0 ∧ u.reg 1=f.reg 1 ∧ u.reg 9=f.reg 9 ∧
      u.reg 4=Publish.encode loc (L.foldl (selectPoint b) left.getLast?) := by
    obtain ⟨q,qs,eq⟩ := List.exists_cons_of_ne_nil nonempty
    subst L
    exact sweep_runs q snap.staged heap facts_.path facts_.members facts_.unique old_ point
      ((fixed 0 (by decide)).trans snap.nil_) highR rfl ((fixed 4 (by decide)).trans snap.lo) last pick_
  obtain ⟨u,go,same,nil_,top,before,out⟩ := scan
  let t := (((u.put 8 (u.reg 4)).put 4 (u.reg 9)).put 5 (u.reg 1)).put 9 (s.reg 9)
  have end_ : u.reg 1=.ptr (loc b) := top.trans highR
  have finish : back.exec u=some t := by
    obtain ⟨row,lk,field⟩ := fetch parent
    have uh : u.heap=w.heap := same.trans heap
    have header : s.reg 9=.ptr dir := snap.staged.roots.current
    simp [back,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,end_,uh,lk,field,t,header]
  have size : u.size=s.size := by rw [←fs];simp [Store.size,same]
  refine ⟨t,(Routine.seq_runs 0 first (Routine.seq_runs 0 second
    (Routine.seq_runs 0 go (back.sound 0 finish).1))).mono ?_ ?_,⟨same.trans heap,?_⟩,?_⟩
  · have base : (Mark.ends d).cost+1+(setup.cost+1+(1+1+back.cost))≤40 := by cases d <;> decide
    rw [sweepCost,show (step d).cost=80 by cases d <;> decide]
    omega
  · have zs : z.size=s.size := fs
    change max s.size (max z.size (max f.size u.size))≤s.size
    simp [zs,fs,size]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact nil_.trans (fixed 0 (by decide))
    · exact (show t.reg 4=u.reg 9 by simp [t,Store.put]).trans (before.trans (fixed 4 (by decide)))
    · exact (show t.reg 5=u.reg 1 by simp [t,Store.put]).trans (top.trans (fixed 5 (by decide)))
    · simp [t,s,Store.put]
  · rw [win] at out
    simp [t,Store.put,out]

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
