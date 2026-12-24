module

public import DCH.Merger.Machine.ReplaceDeltaWire
import Mathlib.Tactic

/-! Install the two list heads and write both fields used by the bridge dispatcher. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

open Cslib.Algorithms.Lean
namespace Difference
variable {i j : ℕ} {f : Fin 9} {h k : Storage} {xs ys zs : List ℕ} {s t : Mem}

def install (s : Mem) (xs ys : List ℕ) : TimeM ℕ Mem := do
  TimeM.tick 6
  let h ← wire s.heap 4 xs
  let k ← wire h 4 ys
  let u ← wire k 1 ys
  return ⟨((s.put 42 (nextAt xs .nil)).put 20 (nextAt ys .nil)).reg,u⟩

structure Queued (s t : Mem) (xs ys : List ℕ) : Prop where
  low : t.reg 42=nextAt xs .nil
  high : t.reg 20=nextAt ys .nil
  ports : ∀i : Reg,i∉[20,42] → t.reg i=s.reg i
  left : SourceSplice.Links t.heap 4 xs .nil
  right : SourceSplice.Links t.heap 4 ys .nil
  stream : SourceSplice.Links t.heap 1 ys .nil
  keys : t.heap.keys=s.heap.keys
  frame : ∀i f,i∉xs++ys ∨ f≠1 ∧ f≠4 → read t.heap i f=read s.heap i f
  refs : RefsKept s.heap t.heap

theorem installed (s : Mem) (live : ∀i∈xs++ys,i∈s.heap.keys) (once : (xs++ys).Nodup) :
    Queued s (install s xs ys).ret xs ys ∧
      (install s xs ys).time=5*xs.length+10*ys.length+9 := by
  obtain ⟨x,y,sep⟩ := List.nodup_append.mp once
  obtain ⟨a,ca⟩ := wired s.heap 4 xs (fun _ m => live _ (List.mem_append_left _ m)) x
  obtain ⟨b,cb⟩ := wired (wire s.heap 4 xs).ret 4 ys
    (fun _ m => a.keys.symm ▸ live _ (List.mem_append_right _ m)) y
  obtain ⟨c,cc⟩ := wired (wire (wire s.heap 4 xs).ret 4 ys).ret 1 ys
    (fun _ m => (b.keys.trans a.keys).symm ▸ live _ (List.mem_append_right _ m)) y
  simp only [install,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,ca,cb,cc]
  refine ⟨⟨rfl,rfl,?_,a.path.copy ?_,b.path.copy ?_,c.path,c.keys.trans (b.keys.trans a.keys),
    ?_,fun i m => c.refs i (b.refs i (a.refs i m))⟩,by omega⟩
  · intro i m
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
    exact (Function.update_of_ne m.1 ..).trans (Function.update_of_ne m.2 ..)
  · intro i m
    exact (c.frame _ _ (.inr (by decide))).trans (b.frame _ _ (.inl (fun n => sep i m i n rfl)))
  · exact fun _ _ => c.frame _ _ (.inr (by decide))
  · intro i f away
    simp only [List.mem_append,not_or] at away
    exact (c.frame _ _ (away.imp And.right And.left)).trans
      ((b.frame _ _ (away.imp And.right And.right)).trans (a.frame _ _ (away.imp And.left And.right)))

theorem Queued.columns {rs : List Row} (done : Queued s t xs (addresses rs))
    (read_ : ∀r∈rs,Column s.heap r) : CertificateDifference.Stream t.heap rs := by
  have same (r) (m : r∈rs) : Column t.heap r := by
    obtain ⟨d,p,a,b⟩ := read_ r m
    exact ⟨d,p,(done.frame _ _ (.inr (by decide))).trans a,
      (done.frame _ _ (.inr (by decide))).trans b⟩
  have links := done.stream
  clear done read_
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    have eq : nextAt (addresses rs) .nil=Incidence.head rs := by cases rs <;> rfl
    exact ⟨same r List.mem_cons_self,links.1.trans (congrArg some eq),ih (fun _ m => same _ (.tail _ m)) links.2⟩

end Difference

end DCH.Merger.Physical.PaperReplace
