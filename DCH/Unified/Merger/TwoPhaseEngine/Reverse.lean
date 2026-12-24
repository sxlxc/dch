module
public import DCH.Unified.Merger.TwoPhaseEngine.Input
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Fusion Cleanup

/-- Save the input successor, detach the site, and tag its header as a
cut fragment. No endpoint is dereferenced through the deleted pivot. -/
def mark : Step R_tp 10 := .seqList [
  .read (port 0) 9 (slot (arg 8)),.clear (port 1),
  .write (port 0) 9 (port 1),.write (port 0) 7 (port 0),
  .write (port 0) 1 (slot (arg 3)),.copy (port 0) (slot (arg 3))]

def markRoutine := mark.toRoutine (port 27)
def releaseReverse : Machine := .seq (port 27) markRoutine packBody

variable {u : State} {z : SiteData} {p q w : Word}

theorem mark_runs (cur : u.reg (port 0) = .ptr z.addr)
    (head : u.heap.lookup z.addr = some (siteRow z p q .nil .nil w)) :
    ∃ t, markRoutine.Runs u t 11 u.size ∧
      t.heap = u.heap.insert z.addr (siteRow z p (saved u (arg 3)) (.ptr z.addr)) ∧
      saved t (arg 3) = .ptr z.addr ∧ saved t (arg 8) = w ∧
      ∀ i, i ≠ arg 3 → i ≠ arg 8 → saved t i = saved u i := by
  let r := siteRow z p q .nil .nil w
  let v := (u.put (slot (arg 8)) w).put (port 1) .nil
  let t : State := ⟨(v.put (slot (arg 3)) (.ptr z.addr)).reg,
    u.heap.insert z.addr (siteRow z p (saved u (arg 3)) (.ptr z.addr))⟩
  have row : Function.update (Function.update (Function.update r 9 .nil) 7 (.ptr z.addr))
      1 (saved u (arg 3)) = siteRow z p (saved u (arg 3)) (.ptr z.addr) := by
    funext i;fin_cases i <;> rfl
  have work : siteRow z p q .nil .nil w 9 = w := rfl
  have ev : mark.exec u = some t := by
    simp +decide [mark,Step.seqList,Step.exec,Store.put,cur,head,work,t,v,reg_saved]
    rw [Function.update_of_ne (show slot (arg 3) ≠ slot (arg 8) from slots_ne (by decide))]
    exact congrArg (fun y => u.heap.insert z.addr y) row
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,?_⟩
  · exact Function.update_self ..
  · simp (disch := first | apply slots_ne; decide | exact apart _ _) only
      [reg_saved,t,v,Store.put,Function.update_of_ne,Function.update_self]
  intro i a b
  have ne {i j : Fin R_core} (d : i ≠ j) : slot i ≠ slot j :=
    fun eq => d (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  simp only [reg_saved,t,v,Store.put,Function.update_of_ne (ne a),Function.update_of_ne (ne b),
    Function.update_of_ne (apart _ _)]

theorem releaseReverse_runs (cur : u.reg (port 0) = .ptr z.addr)
    (head : u.heap.lookup z.addr = some (siteRow z p q .nil .nil w))
    (nil : saved u (arg 9) = .nil) (plain : z.owner = none) (empty : z.storage = ∅)
    (nd : z.ids.Nodup) (lo : u.heap.lookup z.lo.addr = some (boundRow z.lo))
    (hi : u.heap.lookup z.hi.addr = some (boundRow z.hi))
    (lines : ∀ a, a ∈ z.lo.line ∨ a ∈ z.hi.line → u.heap.lookup a.addr = some (lineRow a)) :
    ∃ t, releaseReverse.Runs u t 390 u.size ∧ Hardware.Audited releaseReverse u t 390 u.size ∧
      saved t (arg 8) = w ∧ saved t (arg 3) = saved u (arg 3) ∧
      (∀ i ∈ z.ids, i ∉ t.heap) ∧ ∀ i ∉ z.ids, t.heap.lookup i = u.heap.lookup i := by
  obtain ⟨v,go,hp,ptr,tail,bank⟩ := mark_runs cur head
  have off : z.addr ∉ RetireQueue.bodyIds z :=
    (List.nodup_cons.mp ((RetireQueue.reorder plain).nodup_iff.mp nd)).1
  have keep (i) (m : i ∈ RetireQueue.bodyIds z) : v.heap.lookup i = u.heap.lookup i := by
    rw [hp,Finmap.lookup_insert_of_ne _ (fun eq : i = z.addr => off (eq ▸ m))]
  obtain ⟨cuts,f,sp⟩ := cutHeap_split (p:=p) (w:=saved u (arg 3)) plain empty nd
    (h:=v.heap) (by rw [hp];exact Finmap.lookup_insert _)
    ((keep _ (by simp [RetireQueue.bodyIds,RetireQueue.boundIds])).trans lo)
    ((keep _ (by simp [RetireQueue.bodyIds,RetireQueue.boundIds])).trans hi)
    (fun l m => (keep _ (by rcases m with m|m <;>
      simp [RetireQueue.bodyIds,RetireQueue.boundIds,show _ = some l from m])).trans (lines l m))
  obtain ⟨t,free,out,_,top,kept⟩ := discard_runs ptr ((bank _ (by decide) (by decide)).trans nil) sp cuts
  have run := (Routine.seq_runs (port 27) go free).mono (le_refl 390) (max_le le_rfl go.output_size)
  have ids (i) : i ∈ z.ids ↔ i ∈ cutHeap z p (saved u (arg 3)) := by
    cases a : z.lo.line <;> cases b : z.hi.line <;>
      simp [SiteData.ids,plain,empty,a,b,cutHeap,descriptor,lineHeap,DisjointCore.single,Finmap.notMem_empty] <;> tauto
  refine ⟨t,run,Hardware.audited run,(kept _ (by decide)).trans tail,top,?_,?_⟩
  · intro i m;rw [out];exact sp.sep _ ((ids _).mp m)
  intro i m
  have ne : i ≠ z.addr := by rintro rfl;exact m (by simp [SiteData.ids])
  rw [out,←Finmap.lookup_union_right (mt (ids i).mpr m) (s₂:=f),←sp.eq,hp,
    Finmap.lookup_insert_of_ne _ ne]

end DCH.Unified.Merger.TwoPhaseEngine
