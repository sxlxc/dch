module

public import DCH.Unified.Merger.MergerReplace.Full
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

/-- A legal packet that contains the retiring point must be the singleton
packet for that same point. Comparing the first base addresses suffices.
Register two is nil on the completed call and one on the splice path. -/
def dispatch : Step regs 10 :=
  .seqList [.clear 2,.ifEq 1 2 (.const 1 2)
    (.seqList [.read 0 0 3,.read 1 0 4,.ifEq 3 4 (.clear 0) (.const 1 2)])]

def dispatchRoutine := dispatch.toRoutine 8

variable {s : State} {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned frame : Rows 10} {side : Bool} {p : Point} {L : List Point} {ads : List ℕ}

theorem dispatch_runs (rep : MergerRep d dir I loc phi owned)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (legal : LegalReplace I side p L)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (dirStored : DirStored10 d' frame (I.points ∪ L.toFinset))
    (root : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' frame (s.reg 1) L ads) :
    ∃ t, dispatchRoutine.Runs s t 9 s.size ∧ t.heap = s.heap ∧ t.reg 9 = .ptr dir ∧
      t.reg 1 = s.reg 1 ∧
      ((p ∈ L ∧ t.reg 2 = .nil ∧ t.reg 0 = .nil ∧ I.replace side p L = I) ∨
        (p ∉ L ∧ t.reg 2 = .scalar 1 ∧ t.reg 0 = s.reg 0)) := by
  obtain ⟨v,lk,b⟩ := (rep.rep_congr_dir same).locator_base p legal.exposed
  have read : s.heap.lookup (loc.locate p) = some v := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  cases L with
  | nil =>
    have nil : s.reg 1 = .nil := by cases ads with | nil => exact pkt | cons => contradiction
    let t := (s.put 2 .nil).put 2 (.scalar 1)
    have ev : dispatch.exec s = some t := by
      simp +decide [dispatch,Step.seqList,Step.exec,nil,t,Store.put]
    refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,.inr ⟨by simp,?_,?_⟩⟩ <;>
      simp +decide [t,Store.put,root]
  | cons q qs =>
    cases ads with
    | nil => contradiction
    | cons i is =>
      obtain ⟨ptr,r,l,pt,_⟩ := pkt
      have rd : s.heap.lookup i = some r := heap ▸ under sep l
      let u := ((s.put 2 .nil).put 3 (.ptr (d'.base p))).put 4 (.ptr (d'.base q))
      by_cases e : p = q
      · subst q
        let t := u.put 0 .nil
        have ev : dispatch.exec s = some t := by
          simp +decide [dispatch,Step.seqList,Step.exec,cur,ptr,rd,read,b,pt,u,t,Store.put]
        refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,.inl ⟨List.mem_cons_self,?_,?_,
          (LegalReplace.singleton_of_mem rep.legal legal List.mem_cons_self).2⟩⟩ <;>
          simp +decide [t,u,Store.put,root]
      have diff : d'.base p ≠ d'.base q := fun eq => e (dirStored.2
        (Finset.mem_union_left _ (Tie.visible_point legal.exposed))
        (Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)) eq)
      have absent : p ∉ q::qs := fun m => e (List.cons.inj
        (LegalReplace.singleton_of_mem rep.legal legal m).1).1.symm
      let t := u.put 2 (.scalar 1)
      have ev : dispatch.exec s = some t := by
        simp +decide [dispatch,Step.seqList,Step.exec,cur,ptr,rd,read,b,pt,u,t,Store.put,diff]
      refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,.inr ⟨absent,?_,?_⟩⟩ <;>
        simp +decide [t,u,Store.put,root]

end DCH.Unified.Merger.MergerReplace
