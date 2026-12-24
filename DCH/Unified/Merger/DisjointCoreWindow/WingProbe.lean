module
public import DCH.Unified.Merger.DisjointCoreWindow.Wing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open FingerTree24Mut (Step)

def matchTip : Step 18 10 := .seqList [
  .read 14 0 4,.read 15 0 5,.read 14 1 6,.read 15 1 7,.read 14 2 8,.read 15 2 9,
  .ifEq 4 5 (.ifEq 6 7 (.ifEq 8 9 .skip (.clear 2)) (.clear 2)) (.clear 2)]

def guardProbe (east : Bool) : Step 18 10 :=
  .ifEq 2 3 (.seq (.read 0 (if east then 1 else 3) 2) (.ifEq 2 3 .skip
    (.seq (.read 2 7 2) (.ifEq 2 3 .skip
      (.seqList [.read 0 2 14,.read 2 (if east then 0 else 1) 15,
        matchTip]))))) .skip

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable}
  {d : Bool} {v : Loc} {s : SlotBank}

theorem wing_mem (graph : Graph x r h) (mv : v ∈ x.lane d) (east : Bool)
    {c : Cut} (m : c ∈ wingCut x east v) : c ∈ x.cuts d := by
  unfold wingCut at m
  cases e : linkedCut x v with
  | some a =>
    rw [e] at m
    obtain rfl : a = c := Option.some.inj m
    exact linked_mem graph mv e
  | none =>
    rw [e] at m
    have hit := (Option.filter_eq_some_iff.mp (show boundaryCut x east v = some c from m)).1
    obtain ⟨w,mw,eq⟩ := Option.bind_eq_some_iff.mp hit
    exact linked_mem graph (adjacent_mem graph mv mw) eq

theorem guardProbe_exec (live : LiveGraph x r h g tab) (sp : Split s.heap g f)
    (mv : v ∈ x.lane d) (east : Bool) (cur : s.reg 0 = .ptr v.addr)
    (ptr : s.reg 2 = optPtr v.shortcut) (nil : s.reg 3 = .nil) :
    ∃ t, (guardProbe east).exec s = some t ∧ t.heap = s.heap ∧ t.reg 0 = s.reg 0 ∧
      t.reg 1 = s.reg 1 ∧ t.reg 2 = optPtr ((wingCut x east v).map Cut.addr) ∧ t.reg 3 = .nil := by
  obtain ⟨q,lk,key,_,next⟩ := adjacent_row live sp mv east
  rw [← linked_addr live.graph (inAll mv)] at ptr
  unfold wingCut boundaryCut
  cases e : linkedCut x v with
  | some c =>
    rw [e] at ptr
    exact ⟨s,by simp [guardProbe,Step.exec,ptr,nil,optPtr],rfl,rfl,rfl,ptr,nil⟩
  | none =>
    rw [e] at ptr
    change s.reg 2 = .nil at ptr
    cases a : adjacentLoc x east v with
    | none =>
      rw [a] at next
      refine ⟨s.put 2 .nil,?_,rfl,rfl,rfl,rfl,nil⟩
      simp +decide [guardProbe,Step.exec,ptr,nil,cur,lk,next,Store.put,optPtr]
    | some w =>
      rw [a] at next
      have mw := adjacent_mem live.graph mv (east:=east) (w:=w) a
      obtain ⟨u,rd,_,ref,_⟩ := adjacent_row live sp mw east
      cases b : linkedCut x w with
      | none =>
        rw [b] at ref
        refine ⟨(s.put 2 (.ptr w.addr)).put 2 .nil,?_,rfl,rfl,rfl,?_,nil⟩
        · simp +decide [guardProbe,Step.exec,ptr,nil,cur,lk,next,Store.put,optPtr,rd,ref]
        simp [b,Store.put,optPtr]
      | some c =>
        rw [b] at ref
        obtain ⟨before,tail,cut⟩ := live_cut_row live sp (linked_mem live.graph mw (c:=c) b)
        have tipKey : cutRow c before tail (if east then 0 else 1) = .ptr (tip east c).cache := by
          cases east <;> rfl
        let y := (((s.put 2 (.ptr w.addr)).put 2 (.ptr c.addr)).put 14 (.ptr v.cache)).put 15
          (.ptr (tip east c).cache)
        let z := (((((y.put 4 (.scalar v.point.pt.1)).put 5 (.scalar (tip east c).point.pt.1)).put
          6 (.scalar v.point.pt.2)).put 7 (.scalar (tip east c).point.pt.2)).put
          8 (.scalar v.point.tag.code)).put 9 (.scalar (tip east c).point.tag.code)
        have lane := sp.read (live.placed.cache v (List.mem_toFinset.mpr (inAll mv)))
        have row : s.heap.lookup (tip east c).cache = some (cutPointRow (tip east c).point) := by
          obtain ⟨l,r⟩ := live_ends live sp (linked_mem live.graph mw (c:=c) b)
          cases east
          · exact r
          exact l
        have run : (guardProbe east).exec s =
            if v.point = (tip east c).point then some z else some (z.put 2 .nil) := by
          by_cases same : v.point = (tip east c).point
          · simp +decide [guardProbe,matchTip,Step.exec,Step.seqList,ptr,nil,cur,lk,next,Store.put,
              optPtr,rd,ref,key,cut,tipKey,y,z,lane,row,cached,cacheRow,cutPointRow,same]
          rw [ite_eq_right same]
          simp +decide [guardProbe,matchTip,Step.exec,Step.seqList,ptr,nil,cur,lk,next,Store.put,
            optPtr,rd,ref,key,cut,tipKey,y,z,lane,row,cached,cacheRow,cutPointRow]
          intro l r tag
          have pt := Prod.ext l r
          have e := Tag.code_injective tag
          exact (same (by generalize v.point = p, (tip east c).point = q at pt e ⊢
                          cases p;cases q;simp_all only)).elim
        by_cases same : v.point = (tip east c).point
        · refine ⟨z,by rw [run,ite_eq_left same],rfl,rfl,rfl,?_,nil⟩
          simp [b,Option.filter,same,y,z,Store.put,optPtr]
        refine ⟨z.put 2 .nil,by rw [run,ite_eq_right same],rfl,rfl,rfl,?_,nil⟩
        simp [b,Option.filter,Ne.symm same,Store.put,optPtr]

end DCH.Unified.Merger.DisjointCoreWindow
