module

public import DCH.Unified.Merger.TaggedBridgeSearch.Source
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

namespace Build
open FingerTree24Mut (Step)
open MergerReplace.Search (front)

/-- There is exactly one reserved output cell if the input is nonempty. -/
def Reserved (h : Rows 10) (ls : List ℕ) (w : Word) (g : Rows 10) : Prop :=
  match ls with
  | [] => w = .nil ∧ g = h
  | _::_ => ∃ i, w = .ptr i ∧ i ∉ h ∧ g = h.insert i blank

/-- Load the next locator and the cache before allocating its successor. -/
def prepare : Step 16 10 := .seqList [
  .read 0 1 3, .read 0 2 5, .read 5 0 6, .read 5 1 7, .read 5 2 9,
  .ifEq 3 8 (.clear 4) (.alloc 4)]

def place : Step 16 10 := .seqList [
  .write 1 0 6, .write 1 1 7, .write 1 2 9, .write 1 3 2, .write 1 4 4, .write 1 7 0,
  .copy 1 2, .copy 4 1, .copy 3 0]

def populate : Step 16 10 := .seq prepare place

variable {s : Machine} {h : Rows 10} {i l : ℕ} {ls : List ℕ} {p : TaggedPoint}

theorem place_exec (lk : s.heap.lookup i = some blank) (src : s.reg 0 = .ptr l)
    (dst : s.reg 1 = .ptr i) (x : s.reg 6 = .scalar p.pt.1)
    (y : s.reg 7 = .scalar p.pt.2) (z : s.reg 9 = .scalar p.tag.code) :
    ∃ t, place.exec s = some t ∧ t.heap = s.heap.insert i (row p l (s.reg 2) (s.reg 4)) ∧
      t.reg 0 = s.reg 3 ∧ t.reg 1 = s.reg 4 ∧ t.reg 2 = .ptr i ∧
      t.reg 8 = s.reg 8 ∧ t.reg 10 = s.reg 10 := by
  let t : Machine := ⟨(((s.put 2 (.ptr i)).put 1 (s.reg 4)).put 0 (s.reg 3)).reg,
    s.heap.insert i (row p l (s.reg 2) (s.reg 4))⟩
  refine ⟨t,?_,rfl,?_⟩
  · simp +decide [place,Step.seqList,Step.exec,t,row,Store.put,lk,src,dst,x,y,z]
  simp +decide [t,Store.put]

theorem populate_runs (heap : s.heap = h.insert i blank) (free : i ∉ h)
    (src : s.reg 0 = .ptr l) (dst : s.reg 1 = .ptr i) (nil : s.reg 8 = .nil)
    {r c} (lk : h.lookup l = some r) (nxt : r 1 = front ls) (cache : r 2 = .ptr c)
    (pt : TaggedPointRow h c p) :
    ∃ t, (populate.toRoutine 8).Runs s t 30 (s.size+1) ∧
      Reserved (h.insert i (row p l (s.reg 2) (t.reg 1))) ls (t.reg 1) t.heap ∧
      t.reg 0 = front ls ∧ t.reg 2 = .ptr i ∧ t.reg 8 = .nil ∧ t.reg 10 = s.reg 10 := by
  obtain ⟨v,rd,x,y,z⟩ := pt
  have keep {j w} (read : h.lookup j = some w) : s.heap.lookup j = some w := by
    rw [heap,Finmap.lookup_insert_of_ne _ (show j ≠ i from fun e =>
      free (e ▸ Finmap.mem_of_lookup_eq_some read)),read]
  let a := s.heap.keys.sup Nat.succ
  have fresh : a ∉ s.heap := fresh_notMem_heap _
  rw [heap,Finmap.mem_insert,not_or] at fresh
  let next : Word := if front ls = .nil then .nil else .ptr a
  let g := if front ls = .nil then s.heap else s.heap.insert a blank
  let u : Machine := ⟨((((((s.put 3 (front ls)).put 5 (.ptr c)).put 6 (.scalar p.pt.1)).put
    7 (.scalar p.pt.2)).put 9 (.scalar p.tag.code)).put 4 next).reg,g⟩
  have ev : prepare.exec s = some u := by
    simp +decide [prepare,Step.seqList,Step.exec,Store.put,src,keep lk,nxt,cache,keep rd,x,y,z,
      nil,u,next,g,a]
    split <;> rfl
  have pending : u.heap.lookup i = some blank := by
    change g.lookup i = _
    unfold g
    split
    · rw [heap,Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ (Ne.symm fresh.1),heap,Finmap.lookup_insert]
  obtain ⟨t,exec,out,cur,head,prev,null,save⟩ := place_exec (s:=u) (l:=l) (p:=p) pending
    (by simp +decide [u,Store.put,src]) (by simp +decide [u,Store.put,dst])
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  have done : populate.exec s = some t := by simp [populate,Step.exec,ev,exec]
  refine ⟨t,(Step.sound _ 8 done).1,?_,by simp +decide [cur,u,Store.put],prev,
    by simp +decide [null,u,Store.put,nil],by simp +decide [save,u,Store.put]⟩
  rw [out,head,show u.reg 2 = s.reg 2 by simp +decide [u,Store.put]]
  change Reserved (h.insert i (row p l (s.reg 2) next)) ls next (g.insert i (row p l (s.reg 2) next))
  cases ls with
  | nil => exact ⟨rfl,by rw [show g = s.heap from rfl,heap,Finmap.insert_insert]⟩
  | cons b bs =>
    refine ⟨a,rfl,fun m => (Finmap.mem_insert.mp m).elim fresh.1 fresh.2,?_⟩
    change (s.heap.insert a blank).insert i _ = _
    rw [Finmap.insert_insert_of_ne _ fresh.1,heap,Finmap.insert_insert]

end Build

end DCH.Unified.Merger.TaggedBridgeSearch
