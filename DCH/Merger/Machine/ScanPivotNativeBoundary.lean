module

public import DCH.Merger.Machine.ScanPivotNativePop
import Mathlib.Tactic

/-! For a report beginning with the fresh packet, resolve its actual two endpoint handles and repair the first incoming bridge. The suffix search may use a different source. -/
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

namespace Crossing

structure Started (w m : Memory) (J : Inputs) (loc : Point → ℕ) (left packet : List Point) : Prop where
  size : m.heap.keys=w.heap.keys
  guards : ∀j : Fin 10,j∈[0,4,5,9] → m.regs j=w.regs j
  last : m.regs 8=Publish.encode loc (left++packet).getLast?
  frame : ∀i f,f≠5 ∨ i∉packet.head?.map loc → FingerTree.Code.read m.heap i f=FingerTree.Code.read w.heap i f
  first : ∀q∈packet.head?,FingerTree.Code.read m.heap (loc q) 5=some (Publish.encode loc (mixed J left.getLast? q))

theorem retarget (state : Staged w J dir l r A B loc L)
    (base : m.regs 9=w.regs 9)
    (frame : ∀i f,f≠5 → FingerTree.Code.read m.heap i f=FingerTree.Code.read w.heap i f) :
    Staged m J dir l r A B loc L := by
  have inside : PaperReplace.SourceFrame w.heap m.heap dir l r A B loc := by
    have ok (i : ℕ) (f : Fin 9) (safe : f≠5) (x : Word) (rd : FingerTree.Code.read w.heap i f=some x) :=
      (frame _ _ safe).trans rd
    constructor <;> intro i _ f hf <;> apply ok <;> fin_cases f <;> first | decide | simp at hf
  have sh := inside.staged state
  exact ⟨sh.legal,⟨base.trans sh.roots.current,sh.roots.leftHeader,
    sh.roots.rightHeader,sh.roots.leftSource,sh.roots.rightSource⟩,sh.directory,
    sh.left,sh.right,sh.shells,sh.reserved,sh.unique,sh.separate,sh.privateHeaders,
    sh.refs,sh.survivors⟩

def enter (d : Bool) : Routine 10 9 := .seq 0 ((Mark.ends d).code 0) Mark.write

theorem enter_runs (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (nonempty : L≠[]) (report : fresh_=L++arc) :
    ∃m,(enter d).Runs ⟨w.regs,w.heap⟩ ⟨m.regs,m.heap⟩ 27 w.heap.keys.card ∧
      Started w m target_ loc left L := by
  have ne : xs≠[] := fun eq => nonempty (by rw [←update.inserts,eq];rfl)
  have a : L.head?=some (xs.head ne).point := by
    rw [←update.inserts,List.head?_map,List.head?_eq_some_head ne];rfl
  have b : (left++L).getLast?=some (xs.getLast ne).point := by
    rw [List.getLast?_append_of_ne_nil _ nonempty,←update.inserts,List.getLast?_map,List.getLast?_eq_some_getLast ne];rfl
  obtain ⟨s,ev,heap,lo,hi,before,fixed⟩ := Mark.ends_exec update (List.head?_eq_some_head ne)
    (List.getLast?_eq_some_getLast ne)
  have low q (hq : q∈left.getLast?) : q∈(target_).visible :=
    snap.now ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hq))
  have front q (hq : q∈L.head?) : q∈(target_).visible :=
    snap.now ▸ List.mem_append_left _ (List.mem_append_right _ (report ▸ List.mem_append_left _ (List.mem_of_mem_head? hq)))
  have inc : Membership s.heap target_ loc := by rw [heap];exact Mark.members snap.staged
  obtain ⟨t,act,wrote⟩ := Mark.write_runs (s:=s) inc low front ((fixed 0 (by decide)).trans snap.nil_)
    (by rw [a];exact lo) (before.trans snap.lo)
  have start := ((Mark.ends d).sound 0 ev).1
  refine ⟨⟨t.reg,t.heap⟩,(Routine.seq_runs 0 start act).mono (by cases d <;> decide)
    (max_le le_rfl start.output_size),wrote.size.trans (congrArg _ heap),?_,?_,?_,wrote.hit⟩
  · intro j hj
    have ne : j≠3 := by rintro rfl;simp at hj
    exact (wrote.regs _ ne).trans (fixed _ hj)
  · rw [b];exact (wrote.regs 8 (by decide)).trans hi
  · intro i f safe
    exact (wrote.frame i f safe).trans (congrArg (fun k => FingerTree.Code.read k i f) heap)

end Crossing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
