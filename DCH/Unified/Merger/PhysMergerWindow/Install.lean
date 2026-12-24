module

public import DCH.Unified.Merger.PhysMergerWindow.Bypass
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Arc
open PointerBridgeSearch SymbolicBridgeSearch
open PhysMergerImpl.Link (Reciprocal disconnect unhook unhook_runs)

def clearSwap (d : Bool) : Step 16 10 :=
  .seqList [.clear 8,.write 0 (bypassField d) 8,.copy 0 2,.copy 1 0,.copy 2 1]

def detach (d : Bool) : CertRefine.Program :=
  .seq 8 ((unhook d).toRoutine 8) ((clearSwap d).toRoutine 8)

def connect : Step 16 10 := .seq (.write 1 5 0) (.write 0 6 1)

def routine : CertRefine.Program :=
  .seq 8 (detach true) (.seq 8 (detach false) (connect.toRoutine 8))

variable {h f : Rows 10} {s : Mem} {a : ℕ → ℕ} {A : SymSearchChain}
    {j : Links} {i k : ℕ}

theorem detach_runs (d : Bool) (stored : PtrChainStored h a A j) (hi : i < A.length)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (ptr : s.reg 0 = .ptr (a i)) :
    ∃ t g, (detach d).Runs s t 16 s.size ∧ t.reg 0 = s.reg 1 ∧ t.reg 1 = s.reg 0 ∧
      t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys = h.keys ∧
      PtrChainStored g a A (erase j i d) := by
  obtain ⟨u,b,go,src,dst,top,hu,db,kb,hb⟩ := unhook_runs d stored hi heap sep ptr
  let v := ptrRow a A (disconnect i d j) i
  let g := b.insert (a i) (Function.update v (bypassField d) Word.nil)
  let t : Mem := ⟨((((u.put 8 .nil).put 2 (s.reg 0)).put 0 (s.reg 1)).put 1 (s.reg 0)).reg,g ∪ f⟩
  have mem := Finmap.mem_of_lookup_eq_some (hb.nodeRow i hi)
  have lk : u.heap.lookup (a i) = some v := by
    rw [hu,Finmap.lookup_union_left mem,hb.nodeRow i hi]
  have ev : (clearSwap d).exec u = some t := by
    simp +decide [clearSwap,Step.seqList,Step.exec,src,dst,ptr,lk,t,g,Store.put]
    rw [hu,Finmap.insert_union]
  obtain ⟨out,keys,_⟩ := ptrChain_set_bypass hb hi d none (by simp)
  refine ⟨t,g,(Routine.seq_runs 8 go (Step.sound _ 8 ev).1).mono le_rfl
    (max_le le_rfl go.output_size),?_,?_,?_,rfl,
    rows_disjoint_insert_left db (db _ mem),keys.trans kb,out⟩ <;>
    simp +decide [t,Store.put,top]

theorem connect_runs (stored : PtrChainStored h a A j) (lt : i < k) (hk : k < A.length)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (l : s.reg 0 = .ptr (a i)) (r : s.reg 1 = .ptr (a k)) :
    ∃ t g, (connect.toRoutine 8).Runs s t 3 s.size ∧ t.reg = s.reg ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys = h.keys ∧
      PtrChainStored g a A (insert j i k) := by
  have hi := lt.trans hk
  obtain ⟨x,kx,_⟩ := ptrChain_set_bypass stored hk false (some i) (by
    intro z e; obtain rfl := Option.some.inj e;exact ⟨hi,lt⟩)
  obtain ⟨y,ky,_⟩ := ptrChain_set_bypass x hi true (some k) (by
    intro z e; obtain rfl := Option.some.inj e;exact ⟨hk,lt⟩)
  let b := h.insert (a k) (Function.update (ptrRow a A j k) 5 (.ptr (a i)))
  let g := b.insert (a i)
    (Function.update (ptrRow a A (setBypass j k false (some i)) i) 6 (.ptr (a k)))
  let t : Mem := ⟨s.reg,g ∪ f⟩
  have rd : s.heap.lookup (a k) = some (ptrRow a A j k) := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (stored.nodeRow _ hk)),
      stored.nodeRow _ hk]
  have next : (b ∪ f).lookup (a i) = some (ptrRow a A (setBypass j k false (some i)) i) :=
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (x.nodeRow i hi))).trans (x.nodeRow i hi)
  have ev : connect.exec s = some t := by
    unfold b at next
    simp [connect,Step.exec,l,r,rd]
    rw [heap,Finmap.insert_union,next]
    simp [Finmap.insert_union,t,g,b]
  have keys : g.keys = h.keys := ky.trans kx
  exact ⟨t,g,(Step.sound _ _ ev).1,rfl,rfl,fun z m => sep z
    (Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr m)),keys,y⟩

/-- Overwrite a reciprocal arc, clearing both old partners even when the
two endpoints were previously linked to one another. -/
theorem routine_runs (stored : PtrChainStored h a A j) (pair : Reciprocal A.length j)
    (lt : i < k) (hk : k < A.length) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (l : s.reg 0 = .ptr (a i)) (r : s.reg 1 = .ptr (a k)) :
    ∃ t g, routine.Runs s t 37 s.size ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧
      t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys = h.keys ∧
      PtrChainStored g a A (replace j i k) ∧ Reciprocal A.length (replace j i k) := by
  have hi := lt.trans hk
  obtain ⟨u,_,one,x,y,z,hu,du,ku,b⟩ := detach_runs true stored hi heap sep l
  obtain ⟨v,_,two,x',y',z',hv,dv,kv,c⟩ := detach_runs false b hk hu du (x.trans r)
  obtain ⟨t,g,go,reg,out,dis,keys,res⟩ :=
    connect_runs c lt hk hv dv (x'.trans (y.trans l)) (y'.trans (x.trans r))
  refine ⟨t,g,(Routine.seq_runs 8 one (Routine.seq_runs 8 two go)).mono le_rfl
    (max_le le_rfl (max_le one.output_size (two.output_size.trans one.output_size))),
    ?_,?_,?_,out,dis,keys.trans (kv.trans ku),res,replace_pair pair hi hk⟩ <;>
    rw [reg] <;> first | exact x'.trans y | exact y'.trans x | exact z'.trans z

end Arc

end DCH.Unified.Merger.PhysMergerWindow
