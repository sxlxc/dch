module

public import DCH.Unified.Merger.MergerReplace.ReportSlice
public import DCH.Unified.Merger.MergerReplace.Pop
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


namespace Report

def save : Step regs 10 := .seqList [.read 16 5 17,.clear 18,.write 16 5 18]
def restore : Step regs 10 := .write 16 5 17

variable {s : State} {j : ℕ} {h f out : Rows 10} {v : Row}

theorem save_runs (heap : s.heap = h ∪ f) (lk : h.lookup j = some v)
    (ptr : s.reg 16 = .ptr j) :
    ∃ u, (save.toRoutine 8).Runs s u 5 s.size ∧ u.heap = h.insert j (cut v) ∪ f ∧
      u.reg 0 = s.reg 0 ∧ u.reg 9 = s.reg 9 ∧ u.reg 16 = .ptr j ∧ u.reg 17 = v 5 := by
  let u : State := ⟨((s.put 17 (v 5)).put 18 .nil).reg,s.heap.insert j (cut v)⟩
  have rd : s.heap.lookup j = some v := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  have ev : save.exec s = some u := by
    simp +decide [save,Step.seqList,Step.exec,Store.put,ptr,rd,u,cut]
  refine ⟨u,(Step.sound _ _ ev).1,?_,by simp +decide [u,Store.put,ptr]⟩
  change s.heap.insert j (cut v) = _
  rw [heap,Finmap.insert_union]

theorem restore_runs (heap : s.heap = h.insert j (cut v) ∪ out ∪ f)
    (lk : h.lookup j = some v) (ptr : s.reg 16 = .ptr j) (old : s.reg 17 = v 5) :
    ∃ t, (restore.toRoutine 8).Runs s t 1 s.size ∧ t.heap = h ∪ out ∪ f ∧
      t.reg = s.reg ∧ ∀ i ≠ j, t.heap.lookup i = s.heap.lookup i := by
  have rd : s.heap.lookup j = some (cut v) := by
    rw [heap,← Finmap.insert_union,← Finmap.insert_union,Finmap.lookup_insert]
  have back : Function.update (cut v) 5 (v 5) = v := by
    funext i
    by_cases e : i = 5 <;> simp [cut,e]
  let t := {s with heap := s.heap.insert j v}
  have ev : restore.exec s = some t := by simp [restore,Step.exec,ptr,rd,old,back,t]
  refine ⟨t,(Step.sound _ _ ev).1,?_,rfl,fun _ ne => Finmap.lookup_insert_of_ne _ ne⟩
  change s.heap.insert j v = _
  rw [heap,Finmap.insert_union,Finmap.insert_union]
  have eq : (h.insert j (cut v)).insert j v = h := by
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = j
    · subst i
      rw [Finmap.lookup_insert,lk]
    rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ e]
  rw [eq]

theorem movePacket {d : Directory} {loc : LocatorTable} {w : Word} {ps : List Point}
    {ads : List ℕ} (a : ReportPacket10 d h loc w ps ads)
    (same : ∀ i ∈ ads, f.lookup i = h.lookup i) : ReportPacket10 d f loc w ps ads := by
  induction ps generalizing w ads with
  | nil => cases ads <;> exact a
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨cur,r,lk,b,n,tl⟩ := a
      exact ⟨cur,r,(same i List.mem_cons_self).trans lk,b,n,ih tl (fun _ m => same _ (.tail _ m))⟩

end Report

end DCH.Unified.Merger.MergerReplace
