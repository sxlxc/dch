module
public import DCH.Unified.Merger.ColumnRay.Compare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp
def adjust : Splitter.Micro := .seqList [
  .copy 29 0, .copy 24 29, .copy 25 30, .copy 28 24,
  .ifEq 14 23 (.copy 27 1) (.read 27 nextField 1), .read 1 prevField 31, .copy 1 28]

structure Positioned (s : Splitter.Mem) (d : Block) (p : ℕ) (w : Loc) : Prop where
  root : s.reg 0 = .ptr p
  pivot : s.reg 1 = .ptr d.b.addr
  l : s.reg 29 = endWord false d.left
  r : s.reg 30 = endWord true d.right
  a : s.reg 31 = .ptr d.a.addr
  b : s.reg 28 = .ptr d.b.addr
  cache : s.reg 24 = .ptr w.cache

variable {τ : Params} {v : Window} {d : Block} {w : Loc} {s : Splitter.Mem}
  {o f : Rows} {p phi : ℕ}

theorem links (m : Tree24Model p d.all phi o) (eq : s.heap = o ∪ f) :
    ∃ a b, s.heap.lookup d.a.addr = some a ∧ s.heap.lookup d.b.addr = some b ∧
      a nextField = .ptr d.b.addr ∧ b prevField = .ptr d.a.addr ∧
      a payloadField = d.a.payload ∧ b payloadField = d.b.payload := by
  obtain ⟨_,t,_,e,_,_,_,ns,dll,_⟩ := m
  rw [e,Block.all,List.map_append] at dll
  obtain ⟨⟨a,ha,na⟩,b,hb,pb⟩ := flank_links (x:=d.a.addr) (y:=d.b.addr) dll
    (by simp [Block.left]) rfl
  obtain ⟨_,_,ea,_,_,_,_,_,_,_,pa⟩ :=
    t.item_stored_of_mem_inOrder ns d.a (by simp [e,Block.all,Block.left])
  obtain ⟨_,_,eb,_,_,_,_,_,_,_,qb⟩ :=
    t.item_stored_of_mem_inOrder ns d.b (by simp [e,Block.all,Block.right])
  obtain rfl := Option.some.inj (ea.symm.trans ha)
  obtain rfl := Option.some.inj (eb.symm.trans hb)
  rw [eq]
  exact ⟨_,_,lookup_union_owned ha,lookup_union_owned hb,na,pb,pa,qb⟩

def correct : Splitter.Code := .seq 23 compareX (adjust.toRoutine 23)

theorem correct_runs (m : Tree24Model p d.all phi o) (eq : s.heap = o ∪ f)
    (e : Layout d v) (h : Brackets τ v w)
    (loc : Locator s.heap (v.candidate w)) (cache : Shadow.Cache s.heap w)
    (reg : s.reg 1 = .ptr (d.raw v w).addr) (root : s.reg 29 = .ptr p)
    (l : s.reg 24 = endWord false d.left) (r : s.reg 25 = endWord true d.right)
    (wc : s.reg 28 = .ptr w.cache) :
    ∃ t, correct.Runs s t (cmp.cost+25) s.size ∧ t.heap = s.heap ∧ Positioned t d p w := by
  obtain ⟨a,b,ha,hb,na,pb,pa,qb⟩ := links m eq
  have item : ∃ row, s.heap.lookup (d.raw v w).addr = some row ∧
      row payloadField = .ptr (v.candidate w).addr := by
    unfold Block.raw Window.candidate
    by_cases tie : v.tie w
    · refine ⟨b,?_,?_⟩
      · rw [ite_eq_left tie];exact hb
      rw [ite_eq_left tie];exact qb.trans e.rightPay
    refine ⟨a,?_,?_⟩
    · rw [ite_eq_right tie];exact ha
    rw [ite_eq_right tie];exact pa.trans e.leftPay
  obtain ⟨_,lk,pay⟩ := item
  obtain ⟨u,go,hu,bit,nil,cur,k⟩ := compareX_runs h reg lk pay loc wc cache
  have g0 := (k 29 (by decide) (by decide)).trans root
  have g1 := (k 24 (by decide) (by decide)).trans l
  have g2 := (k 25 (by decide) (by decide)).trans r
  have g3 := (k 28 (by decide) (by decide)).trans wc
  let y := (((u.put 0 (.ptr p)).put 29 (endWord false d.left)).put 30 (endWord true d.right)).put 24 (.ptr w.cache)
  let t := ((y.put 1 (.ptr d.b.addr)).put 31 (.ptr d.a.addr)).put 28 (.ptr d.b.addr)
  have ex : adjust.exec u = some t := by
    by_cases tie : v.tie w <;>
      simp +decide [adjust,Step.seqList,Step.exec,Store.put,y,t,g0,g1,g2,g3,cur,bit,nil,
        Shadow.bit,Block.raw,tie,hu,ha,hb,na,pb]
  have run : (adjust.toRoutine 23).Runs u t 14 u.size := (Step.sound _ _ ex).1
  have size : u.size = s.size := by simp [Store.size,hu]
  exact ⟨_,(Routine.seq_runs 23 go run).mono (by omega) (by omega),hu,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end DCH.Unified.Merger.ColumnRay
