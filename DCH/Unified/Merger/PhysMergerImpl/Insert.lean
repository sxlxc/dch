module

public import DCH.Unified.Merger.PhysMergerImpl.Segment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

/-- Register zero holds the victim until the final release. The loop
advances the packet and the left cursor together, keeping the right cursor. -/
def insertCell (tag : Tag) : Step 16 10 := .seqList [
  .read 1 0 4, .read 1 1 1, .read 4 0 5, .read 4 1 6, .const tag.code 7,
  .alloc 10, .write 10 0 5, .write 10 1 6, .write 10 2 7, .write 10 3 2,
  .write 2 4 10, .copy 10 2]

variable {h f : Rows 10} {l r v : ℕ} {u w : Row} {s : Mem}

structure At (s : Mem) (h f : Rows 10) (l r v : ℕ) (u w : Row) : Prop where
  heap : s.heap = h ∪ f
  sep : h.Disjoint f
  victim : v ∈ h
  left : h.lookup l = some u
  right : h.lookup r = some w
  lr : l ≠ r
  lv : l ≠ v
  rv : r ≠ v
  ptr : s.reg 0 = .ptr v
  prev : s.reg 2 = .ptr l
  next : s.reg 3 = .ptr r
  zero : s.reg 8 = .nil

theorem insertCell_runs (tag : Tag) (atp : At s h f l r v u w)
    {d : Directory} {x : Point} {xs : List Point} {ads : List ℕ}
    (base : ∃ row, f.lookup (d.base x) = some row ∧
      row 0 = .scalar x.1 ∧ row 1 = .scalar x.2)
    (packet : Packet10 d f (s.reg 1) (x::xs) ads) :
    ∃ t a tail, (insertCell tag |>.toRoutine 8).Runs s t 23 (s.size+1) ∧
      a ∉ h ∧ s.reg 1 ≠ s.reg 8 ∧ t.reg 9 = s.reg 9 ∧
      At t (push h l a u (blank tag x l)) f a r v (blank tag x l) w ∧
      Packet10 d f (t.reg 1) xs tail := by
  cases ads with
  | nil => contradiction
  | cons i is =>
    obtain ⟨cur,p,read,addr,tail⟩ := packet
    obtain ⟨q,bd,bx,by'⟩ := base
    let a := s.heap.keys.sup Nat.succ
    have fresh : a ∉ h ∪ f := atp.heap ▸ fresh_notMem_heap s.heap
    obtain ⟨ah,af⟩ := not_or.mp (Finmap.mem_union.not.mp fresh)
    have ml : l ∈ h := Finmap.mem_of_lookup_eq_some atp.left
    have la : l ≠ a := fun eq => ah (eq ▸ ml)
    have ra : r ≠ a := fun eq => ah (eq ▸ Finmap.mem_of_lookup_eq_some atp.right)
    have rd : s.heap.lookup i = some p := atp.heap ▸ under atp.sep read
    have coord : s.heap.lookup (d.base x) = some q := atp.heap ▸ under atp.sep bd
    have prev : s.heap.lookup l = some u := by rw [atp.heap,Finmap.lookup_union_left ml,atp.left]
    let t : Mem := ⟨(((((((s.put 4 (.ptr (d.base x))).put 1 (p 1)).put 5
      (.scalar x.1)).put 6 (.scalar x.2)).put 7 (.scalar tag.code)).put 10
      (.ptr a)).put 2 (.ptr a)).reg,push s.heap l a u (blank tag x l)⟩
    have ev : (insertCell tag).exec s = some t := by
      simp +decide [insertCell,Step.seqList,Step.exec,cur,rd,addr,coord,bx,by',atp.prev,
        t,push,forward,blank,pointRow,Store.put,Finmap.lookup_insert_of_ne _ la,prev,a]
    refine ⟨t,a,is,(Step.sound _ 8 ev).1,ah,by simp [cur,atp.zero],
      by simp +decide [t,Store.put],⟨?_,?_,?_,?_,?_,ra.symm,?_,atp.rv,?_,?_,?_,?_⟩,?_⟩
    · change push s.heap _ _ _ _ = _
      rw [push,atp.heap,Finmap.insert_union,Finmap.insert_union]
      rfl
    · exact rows_disjoint_insert_left (rows_disjoint_insert_left atp.sep af) (atp.sep _ ml)
    · rw [← Finmap.mem_keys,pushed_keys ml]
      exact Finset.mem_insert_of_mem (Finmap.mem_keys.mpr atp.victim)
    · rw [push,Finmap.lookup_insert_of_ne _ la.symm,Finmap.lookup_insert]
    · rw [push,Finmap.lookup_insert_of_ne _ atp.lr.symm,Finmap.lookup_insert_of_ne _ ra,atp.right]
    · exact fun e => ah (e.symm ▸ atp.victim)
    all_goals simp +decide [t,Store.put,atp.ptr,atp.next,atp.zero]
    exact tail

end Link

end DCH.Unified.Merger.PhysMergerImpl
