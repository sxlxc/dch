module

public import DCH.Unified.Merger.MergerReplace.Backlinks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Wire
open CertRefine.Release (Thread ids cache reachable)

def start : Step regs 10 := .seqList [
  .read 9 0 13,.read 13 0 10,.read 13 1 12,.clear 11,.clear 8]
def switch : Step regs 10 := .seq (.copy 12 10) (.clear 11)
def both : Code := .seq 8 (start.toRoutine 8) (.seq 8 loop (.seq 8 (switch.toRoutine 8) loop))

variable {d : Directory} {I : Inputs} {A B : List Cell} {a b f : Rows 10}
    {s : State} {band root : ℕ} {v r : Row}

theorem both_runs (load : Loaded d I A B a) (chg : Changed a b)
    (heap : s.heap = b ∪ f) (sep : b.Disjoint f)
    (ptr : s.reg 9 = .ptr band) (hdr : s.heap.lookup band = some v) (field : v 0 = .ptr root)
    (lk : s.heap.lookup root = some r) (left : r 0 = head A) (right : r 1 = head B) :
    ∃ t g, both.Runs s t (7*(I.left.length + I.right.length)+17) s.size ∧
      t.heap = g ∪ f ∧ Edit b g ∧ Prev g .nil A ∧ Prev g .nil B ∧
      t.reg 9 = .ptr band ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨x,y,_,nd⟩ := reachable load chg
  obtain ⟨na,nb,dis⟩ := List.nodup_append.mp nd
  let u := ((((s.put 13 (.ptr root)).put 10 (head A)).put 12 (head B)).put 11 .nil).put 8 .nil
  have ev : start.exec s = some u := by
    simp +decide [start,Step.seqList,Step.exec,ptr,hdr,field,lk,left,right,u,Store.put]
  have go : (start.toRoutine 8).Runs s u 9 s.size := (Step.sound _ _ ev).1
  obtain ⟨w,h,one,out,edit,pa,save,keep⟩ := loop_runs (s:=u) heap sep x na
    (by simp +decide [u,Store.put]) (by simp [u,Store.put])
    (by simp +decide [u,Store.put,ScanSafety.Ref])
  have zero : u.reg 11 = .nil := by simp +decide [u,Store.put]
  rw [zero] at pa
  have next : w.reg 12 = head B := (keep 12 (by decide) (by decide)).trans
    (by simp +decide [u,Store.put])
  let z := (w.put 10 (head B)).put 11 .nil
  have mid : (switch.toRoutine 8).Runs w z 3 w.size :=
    (Step.sound _ _ (by simp [switch,Step.exec,z,next])).1
  have other : Thread h (cache b) B := y.lift (fun i m =>
    save i (fun k => dis _ k _ m rfl))
  obtain ⟨t,g,two,ht,mod,pb,still,pres⟩ := loop_runs (s:=z) out (edit.sep sep) other nb
    (by simp +decide [z,Store.put])
    (by simp +decide [z,Store.put,keep 8 (by decide) (by decide),u])
    (by simp [z,Store.put,ScanSafety.Ref])
  rw [show z.reg 11 = .nil by simp [z,Store.put]] at pb
  have sa := go.output_size
  have sb := one.output_size
  have sc := mid.output_size
  have la := congrArg List.length load.info.1
  have lb := congrArg List.length load.info.2.1
  simp only [List.length_map] at la lb
  refine ⟨t,g,(Routine.seq_runs 8 go (Routine.seq_runs 8 one (Routine.seq_runs 8 mid two))).mono
    (by omega) (by omega),ht,edit.trans mod,pa.move (k:=cache b)
      (fun i m => still _ (fun k => dis _ m _ k rfl)),pb,?_,?_⟩
  all_goals
    rw [pres _ (by decide) (by decide)]
    simp +decide [z,Store.put,keep 9 (by decide) (by decide),keep 0 (by decide) (by decide),u,ptr]

end Wire

end DCH.Unified.Merger.MergerReplace
