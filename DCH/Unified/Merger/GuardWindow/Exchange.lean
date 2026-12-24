module

public import DCH.Unified.Merger.GuardWindow.Drain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Saved
open PointerBridgeSearch
abbrev Row10 := CertRefine.Row

/-- Each command is also its own undo record. The same program runs
backwards over the stack, including when several writes share a source. -/
def exchange (d : Bool) : Step 16 10 := .seqList [
  .read 1 (bypassField d) 4,.write 1 (bypassField d) 2,.write 0 1 4]

def push : Step 16 10 := .seqList [
  .read 0 0 1,.read 0 1 2,.read 0 2 3,.read 0 3 5,
  .ifEq 3 8 (exchange false) (exchange true),.write 0 3 6,.copy 0 6,.copy 5 0]

def loop : CertRefine.Program := repeatWhileNeq 0 8 8 (push.toRoutine 8)

structure Cmd where
  cell : ℕ
  src : ℕ
  d : Bool
  row : Row10
  node : Row10
  ptr : row 0 = .ptr src
  sign : (row 2 = .nil ↔ d = false)
  ne : cell ≠ src

def Cmd.saved (a : Cmd) (back : Word) :=
  Function.update (Function.update a.row 1 (a.node (bypassField a.d))) 3 back
def Cmd.changed (a : Cmd) := Function.update a.node (bypassField a.d) (a.row 1)
def Cmd.edit (a : Cmd) (h : Rows 10) (back : Word) :=
  (h.insert a.src a.changed).insert a.cell (a.saved back)

def Cmd.Valid (a : Cmd) (h : Rows 10) :=
  h.lookup a.cell = some a.row ∧ h.lookup a.src = some a.node

def Cmd.undo (a : Cmd) (back : Word) : Cmd :=
  ⟨a.cell,a.src,a.d,a.saved back,a.changed,by simp +decide [saved,a.ptr],
    by simp +decide [saved,a.sign],a.ne⟩

variable {a : Cmd} {h g : Rows 10} {s : Mem} {b : Word}

theorem Cmd.inverse (ok : a.Valid h) (b : Word) :
    (a.undo b).Valid (a.edit h b) ∧ (a.undo b).row 3 = b ∧
      (a.undo b).edit (a.edit h b) (a.row 3) = h := by
  refine ⟨⟨Finmap.lookup_insert _,by
    simp only [undo,edit,Finmap.lookup_insert_of_ne _ a.ne.symm,Finmap.lookup_insert]⟩,
    by simp [undo,saved],?_⟩
  have n : (a.undo b).changed = a.node := by simp +decide [undo,changed,saved]
  have r : (a.undo b).saved (a.row 3) = a.row := by funext i;fin_cases i <;> simp +decide [undo,saved,changed]
  rw [edit,n,r]
  apply Finmap.ext_lookup
  intro i
  by_cases c : i = a.cell
  · subst i; exact (Finmap.lookup_insert _).trans ok.1.symm
  by_cases k : i = a.src
  · subst i; simp only [undo,Finmap.lookup_insert_of_ne _ c,Finmap.lookup_insert,ok.2]
  simp only [undo,edit,Finmap.lookup_insert_of_ne _ c,Finmap.lookup_insert_of_ne _ k]

theorem Cmd.keys (ok : a.Valid h) (b : Word) : (a.edit h b).keys = h.keys := by
  rw [edit,keys_insert_eq,keys_insert_eq,
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ok.2)),
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ok.1))]

theorem Cmd.stored (ok : a.Valid h) {addr : ℕ → ℕ} {C : SymbolicBridgeSearch.SymSearchChain}
    {j : Links} (chain : PtrChainStored h addr C j) {i : ℕ} (hi : i < C.length)
    (src : a.src = addr i) {target : Option ℕ} (dst : a.row 1 = linkWord addr target)
    (legal : ∀ k, target = some k → k < C.length ∧ (if a.d then i < k else k < i))
    (away : ∀ k < C.length, addr k ≠ a.cell) (b : Word) :
    PtrChainStored (a.edit h b) addr C (setBypass j i a.d target) := by
  have eq := ok.2
  rw [src,chain.nodeRow i hi] at eq
  have next := (ptrChain_set_bypass chain hi a.d target legal).1
  refine ⟨next.toLayout,fun k hk => ?_⟩
  rw [edit,Finmap.lookup_insert_of_ne _ (away k hk),changed,src,dst,← Option.some.inj eq]
  exact next.nodeRow k hk

theorem push_runs (ok : a.Valid s.heap) (cur : s.reg 0 = .ptr a.cell)
    (back : s.reg 6 = b) (nil : s.reg 8 = .nil) :
    ∃ t, (push.toRoutine 8).Runs s t 20 s.size ∧ t.heap = a.edit s.heap b ∧
      t.reg 0 = a.row 3 ∧ t.reg 6 = .ptr a.cell ∧ t.reg 8 = .nil := by
  let t : Mem := ⟨(((((((s.put 1 (.ptr a.src)).put 2 (a.row 1)).put 3 (a.row 2)).put
    5 (a.row 3)).put 4 (a.node (bypassField a.d))).put 6 (.ptr a.cell)).put 0 (a.row 3)).reg,
    a.edit s.heap b⟩
  have ev : push.exec s = some t := by
    cases e : a.d <;> simp +decide [push,exchange,Step.seqList,Step.exec,Store.put,cur,nil,
      ok.1,ok.2,a.ptr,a.sign,e,Finmap.lookup_insert_of_ne _ a.ne,back,t,Cmd.edit,Cmd.saved,Cmd.changed]
  exact ⟨t,(Step.sound _ 8 ev).1,rfl,by simp [t,Store.put],by simp +decide [t,Store.put],
    by simp +decide [t,Store.put,nil]⟩

end Saved

end DCH.Unified.Merger.GuardWindow
