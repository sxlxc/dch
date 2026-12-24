module

public import DCH.Unified.Merger.PosState.Journal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Marks
def put (link : Fin 10) (on : Bool) : Step 16 10 :=
  .seqList [.read 0 0 1,.read 1 2 2,.write 1 2 (if on then 0 else 8),.alloc 3,
    .write 3 0 1,.write 3 1 2,.write 3 2 4,.copy 3 4,.read 0 link 0]

def walk (link : Fin 10) (on : Bool) : CertRefine.Program :=
  repeatWhileNeq 0 8 8 ((put link on).toRoutine 8)

variable {h f g : Rows 10} {w : Word} {n : ℕ} {s : Mem} {d : Directory} {S : Finset Point}

structure Live (d : Directory) (S : Finset Point) (f h : Rows 10) (n : ℕ) (s : Mem)
    (g : Rows 10) : Prop where
  log : Log f g (s.reg 4) n
  ds : DirStored10 d g S
  heap : s.heap = g ∪ h
  sep : g.Disjoint h
  nil : s.reg 8 = .nil

def Bit (d : Directory) (g : Rows 10) (p : Point) (on : Bool) :=
  ∃ r, g.lookup (d.base p) = some r ∧ (r 2 = .nil ↔ on = false)

theorem put_runs (a : Live d S f h n s g) {c : Cell} {r : Row} (link : Fin 10) (on : Bool)
    (cur : s.reg 0 = .ptr c.addr) (lk : h.lookup c.addr = some r)
    (base : r 0 = .ptr c.base) (eq : c.base = d.base c.point) (m : c.point ∈ S) :
    ∃ t y, ((put link on).toRoutine 8).Runs s t 17 (s.size+1) ∧
      Live d S f h (n+1) t y ∧ t.reg 0 = r link ∧ t.reg 9 = s.reg 9 ∧
      Bit d y c.point on ∧ ∀ q ∈ S, q ≠ c.point → y.lookup (d.base q) = g.lookup (d.base q) := by
  obtain ⟨v,l,x,z⟩ := a.ds.1 c.point m
  rw [← eq] at l
  have mb : c.base ∈ g := Finmap.mem_of_lookup_eq_some l
  have mc : c.addr ∈ h := Finmap.mem_of_lookup_eq_some lk
  have rd : s.heap.lookup c.addr = some r := a.heap ▸ under a.sep lk
  have rb : s.heap.lookup c.base = some v := by rw [a.heap,Finmap.lookup_union_left mb,l]
  let val : Word := if on then .ptr c.addr else .nil
  let b := Function.update v 2 val
  let y := g.insert c.base b
  let i := (s.heap.insert c.base b).keys.sup Nat.succ
  let j := directoryRow (.ptr c.base) (v 2) (s.reg 4)
  have ins : s.heap.insert c.base b = y ∪ h := by rw [a.heap,rows_insert_union (a.sep _ mb)]
  have free : i ∉ s.heap.insert c.base b := fresh_notMem_heap _
  rw [ins,Finmap.mem_union,not_or] at free
  have no : i ∉ g := fun hit => free.1 (Finmap.mem_insert.mpr (.inr hit))
  have ne : c.addr ≠ c.base := fun e => a.sep _ mb (e ▸ mc)
  have neq : c.addr ≠ i := fun e => free.2 (e ▸ mc)
  let t : Mem := ⟨(((((s.put 1 (.ptr c.base)).put 2 (v 2)).put 3 (.ptr i)).put 4
    (.ptr i)).put 0 (r link)).reg,(y.insert i j) ∪ h⟩
  have ev : (put link on).exec s = some t := by
    rw [show t = ⟨t.reg,(s.heap.insert c.base b).insert i j⟩ by
      exact congrArg (Store.mk t.reg) (by rw [ins,rows_insert_union free.2])]
    have last : ((s.heap.insert c.base b).insert i j).lookup c.addr = some r := by
      rw [Finmap.lookup_insert_of_ne _ neq,Finmap.lookup_insert_of_ne _ ne,rd]
    cases on <;> simp +decide [put,Step.seqList,Step.exec,Store.put,cur,rd,base,rb,a.nil,
      t,j,directoryRow,i,b,val] at last ⊢ <;> rw [last] <;> rfl
  have sy := rows_disjoint_insert_left (row:=b) a.sep (a.sep _ mb)
  have other (q) (mq : q ∈ S) (diff : q ≠ c.point) :
      (y.insert i j).lookup (d.base q) = g.lookup (d.base q) := by
    obtain ⟨_,hq,_⟩ := a.ds.1 q mq
    have di : d.base q ≠ i := fun e => no (e ▸ Finmap.mem_of_lookup_eq_some hq)
    have db : d.base q ≠ c.base := fun e => diff (a.ds.2 mq m (e.trans eq))
    rw [Finmap.lookup_insert_of_ne _ di,Finmap.lookup_insert_of_ne _ db]
  have here : (y.insert i j).lookup (d.base c.point) = some b := by
    rw [← eq,Finmap.lookup_insert_of_ne _ (show c.base ≠ i from fun e => no (e ▸ mb)),Finmap.lookup_insert]
  refine ⟨t,_,(Step.sound _ _ ev).1,⟨?_,⟨?_,a.ds.2⟩,rfl,rows_disjoint_insert_left sy free.2,
    by simp +decide [t,Store.put,a.nil]⟩,by simp [t,Store.put],by simp +decide [t,Store.put],
    ⟨b,here,by cases on <;> simp [b,val]⟩,other⟩
  · exact .push a.log l no val
  intro q mq
  by_cases e : q = c.point
  · subst q;exact ⟨_,here,by simp +decide [b,x,z]⟩
  rw [other _ mq e];exact a.ds.1 q mq

end Marks

end DCH.Unified.Merger.PosState
