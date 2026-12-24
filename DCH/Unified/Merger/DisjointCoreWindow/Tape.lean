module
public import DCH.Unified.Merger.DisjointCoreWindow.Retarget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open DCH.Merger.Physical

abbrev Arc := Cell × Cell

def cells (e : BridgeCode.Saved) : Arc := (e.origin,e.dest)

structure SavedTape (g : Heap) (head : Word) (es : List BridgeCode.Saved) : Prop where
  rows : GuardWindow.Saved.Listing g head es
  keys : g.keys = (es.map BridgeCode.Saved.row).toFinset
  unique : (es.map BridgeCode.Saved.row).Nodup
  cap : es.length ≤ 12

def TapeState (base : Heap) (s : Wide) (cs : List Arc) :=
  ∃ g es, Split s.heap g base ∧ GuardWindow.Saved.Listing g (s.reg 19) es ∧
    g.keys = (es.map BridgeCode.Saved.row).toFinset ∧ (es.map BridgeCode.Saved.row).Nodup ∧
    es.map cells = cs

def TapeKeep (s t : Wide) :=
  ∀ i : Fin 35, i.val < 12 ∨ (16 ≤ i.val ∧ i ≠ 19) → t.reg i = s.reg i

def nontrivialArc (a : Arc) := if a.1.addr = a.2.addr then [] else [a]
def direction (d : Bool) : Word := if d then .scalar 1 else .nil

def pushArc : Step 35 10 := .ifEq 12 13 .skip
  (.seqList [.alloc 15,.write 15 0 12,.write 15 1 13,.write 15 2 14,.write 15 3 19,.copy 15 19])

variable {s t u : Wide} {base : Heap} {cs : List Arc}

theorem TapeKeep.trans (a : TapeKeep s t) (b : TapeKeep t u) : TapeKeep s u :=
  fun i m => (b i m).trans (a i m)

theorem TapeState.contains (st : TapeState base s cs) {i} {q : Row}
    (lk : base.lookup i = some q) : s.heap.lookup i = some q := by
  obtain ⟨_,_,sp,_⟩ := st
  rw [sp.eq];exact TieBookWrapper.rightRead sp.sep lk

theorem TapeState.empty (s : Wide) (nil : s.reg 19 = .nil) : TapeState s.heap s [] :=
  ⟨∅,[],⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩,nil,by simp,by simp,rfl⟩

theorem TapeState.move (st : TapeState base s cs) (hp : t.heap = s.heap)
    (hd : t.reg 19 = s.reg 19) : TapeState base t cs := by
  unfold TapeState;rw [hp,hd];exact st

theorem pushArc_exec (st : TapeState base s cs) {a : Arc} {d : Bool}
    (src : s.reg 12 = .ptr a.1.addr) (dst : s.reg 13 = .ptr a.2.addr)
    (flag : s.reg 14 = direction d)
    (order : a.1.addr ≠ a.2.addr →
      if d then a.1.point.1 < a.2.point.1 else a.2.point.1 < a.1.point.1) :
    ∃ t, pushArc.exec s = some t ∧ TapeKeep s t ∧
      TapeState base t (nontrivialArc a ++ cs) := by
  by_cases eq : a.1.addr = a.2.addr
  · exact ⟨s,by simp [pushArc,Step.exec,src,dst,eq],fun _ _ => rfl,by simpa [nontrivialArc,eq] using st⟩
  obtain ⟨g,es,sp,ls,keys,nd,rfl⟩ := st
  let i := s.heap.keys.sup Nat.succ
  have fresh : i ∉ s.heap := fresh_notMem_heap _
  obtain ⟨new,free⟩ := sp.fresh fresh
  let row : Row := Function.update (Function.update (Function.update (Function.update
    (fun _ => .nil) 0 (.ptr a.1.addr)) 1 (.ptr a.2.addr)) 2 (direction d)) 3 (s.reg 19)
  let t : Wide := ⟨((s.put 15 (.ptr i)).put 19 (.ptr i)).reg,s.heap.insert i row⟩
  let e : BridgeCode.Saved := ⟨i,a.1,a.2⟩
  have apart : i ∉ es.map BridgeCode.Saved.row := by
    rw [← List.mem_toFinset,← keys,Finmap.mem_keys];exact new
  have tail : GuardWindow.Saved.Listing (g.insert i row) (row 3) es := by
    rw [show row 3 = s.reg 19 from Function.update_self ..]
    apply ls.change
    intro q m
    exact Finmap.lookup_insert_of_ne _ (fun h => apart (List.mem_map.mpr ⟨q,m,h⟩))
  refine ⟨t,?_,?_,_,e::es,sp.insert free row,⟨rfl,row,d,Finmap.lookup_insert _,rfl,rfl,?_,
    order eq,tail⟩,?_,List.nodup_cons.mpr ⟨apart,nd⟩,?_⟩
  · simp +decide [pushArc,Step.seqList,Step.exec,Store.put,src,dst,flag,eq,t,i,row]
  · intro k m
    simp [t,Store.put,show k ≠ 15 by omega,show k ≠ 19 by omega]
  · change direction d = .nil ↔ d = false
    cases d <;> simp [direction]
  · rw [keys_insert_eq,keys,List.map_cons,List.toFinset_cons]
  rw [nontrivialArc,ite_eq_right eq];rfl

end DCH.Unified.Merger.DisjointCoreWindow
