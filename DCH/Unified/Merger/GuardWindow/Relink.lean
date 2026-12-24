module

public import DCH.Unified.Merger.PhysMergerWindow.Install
public import DCH.Unified.Merger.PhysMergerWindow.Retire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Relink
open PhysMergerWindow PointerBridgeSearch SymbolicBridgeSearch

def readEnds : Step 16 10 := .seq (.read 9 0 0) (.read 9 1 1)
def advance : Step 16 10 := .seq (.read 9 2 9) (.clear 8)
def body : CertRefine.Program :=
  .seq 8 (readEnds.toRoutine 8) (.seq 8 Arc.routine (advance.toRoutine 8))
def loop : CertRefine.Program := repeatWhileNeq 9 8 8 body

abbrev Pair := ℕ × ℕ
def update (j : Links) (ps : List Pair) := ps.foldl (fun f p => Arc.replace f p.1 p.2) j

inductive Path (f : Rows 10) (a : ℕ → ℕ) (n : ℕ) : Word → List Pair → Prop
  | nil : Path f a n .nil []
  | step {addr row i k ps} (lk : f.lookup addr = some row)
      (l : row 0 = .ptr (a i)) (r : row 1 = .ptr (a k)) (lt : i < k) (hk : k < n)
      (tail : Path f a n (row 2) ps) : Path f a n (.ptr addr) ((i,k)::ps)

variable {h f : Rows 10} {s : Mem} {a : ℕ → ℕ} {A : SymSearchChain}
    {j : Links} {ps : List Pair} {w : Word}

theorem loop_runs (path : Path f a A.length w ps)
    (stored : PtrChainStored h a A j) (pair : Link.Reciprocal A.length j)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (cur : s.reg 9 = w) (nil : s.reg 8 = .nil) :
    ∃ t g, loop.Runs s t (47*ps.length+1) s.size ∧ t.heap = g ∪ f ∧
      g.Disjoint f ∧ g.keys = h.keys ∧ PtrChainStored g a A (update j ps) ∧
      Link.Reciprocal A.length (update j ps) := by
  induction path generalizing s h j with
  | nil => exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,sep,rfl,stored,pair⟩
  | @step addr row i k ps lk l r lt hk tail ih =>
    let u := (s.put 0 (.ptr (a i))).put 1 (.ptr (a k))
    have rd : s.heap.lookup addr = some row := by rw [heap];exact under sep lk
    have ev : readEnds.exec s = some u := by
      simp +decide [readEnds,Step.exec,cur,rd,l,r,u,Store.put]
    obtain ⟨v,b,go,_,_,root,out,db,keys,next,both⟩ :=
      Arc.routine_runs (s:=u) stored pair lt hk heap sep (by simp +decide [u,Store.put])
        (by simp [u,Store.put])
    have ptr : v.reg 9 = .ptr addr := by rw [root];simp +decide [u,Store.put,cur]
    have cell : v.heap.lookup addr = some row := by rw [out];exact under db lk
    let y := (v.put 9 (row 2)).put 8 .nil
    have endp : advance.exec v = some y := by simp [advance,Step.exec,ptr,cell,y]
    have one : body.Runs s y 45 s.size :=
      (Routine.seq_runs 8 (Step.sound _ 8 ev).1 (Routine.seq_runs 8 go
        (Step.sound _ 8 endp).1)).mono le_rfl (max_le le_rfl (max_le le_rfl go.output_size))
    obtain ⟨t,g,run,ht,dg,kg,final,recip⟩ :=
      ih (s:=y) next both out db (by simp +decide [y,Store.put]) (by simp [y,Store.put])
    have ne : s.reg 9 ≠ s.reg 8 := by simp [cur,nil]
    have le := one.output_size
    exact ⟨t,g,(whileNeq_step ne one run).mono (by rw [List.length_cons];omega)
      (by omega),ht,dg,kg.trans keys,final,recip⟩

open SymbolicCreate

def Aligned (base : Rows 10) (a : ℕ → ℕ) (n : ℕ) (cuts : List SymShortcut) :=
  ∀ c ∈ cuts, ∀ l r, SymbolicCreate.TaggedPointRow base l c.left →
    SymbolicCreate.TaggedPointRow base r c.right → ∃ i k, i < k ∧ k < n ∧ l = a i ∧ r = a k

theorem path_of_cells {base cuts : Rows 10} {ads : List ℕ} {cs : List SymShortcut} {n : ℕ}
    (rows : ShortcutCells base cuts cs ads) (aligned : Aligned base a n cs)
    (inc : Seed.Contains cuts f) :
    ∃ ps, Path f a n (Arena.front ads .nil) ps ∧ ps.length = ads.length := by
  induction cs generalizing ads with
  | nil =>
    cases ads with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons => contradiction
  | cons c cs ih =>
    cases ads with
    | nil => contradiction
    | cons addr ads =>
      obtain ⟨⟨row,l,r,lk,x,y,z,u,v⟩,tail⟩ := rows
      obtain ⟨i,k,lt,hk,rfl,rfl⟩ := aligned c List.mem_cons_self l r u v
      obtain ⟨ps,path,len⟩ := ih tail (fun d m => aligned d (.tail _ m))
      exact ⟨_,.step (inc _ _ lk) x y lt hk (z.symm ▸ path),by simp [len]⟩

end Relink

end DCH.Unified.Merger.GuardWindow
