module
public import DCH.Unified.Merger.ColumnRay.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp DCH.Merger.Physical.BridgeCode

def checkCode (p : Shadow.Code) : Splitter.Code := (p.code 8).bank 16
abbrev base16 (s : Splitter.Mem) := s.base (R:=16) (K:=16)
theorem check_runs {p : Shadow.Code} {s : Splitter.Mem} {b : Bool}
    (a : Shadow.Returns p (base16 s) b) :
    ∃ t, (checkCode p).Runs s t p.cost s.size ∧ t.heap = s.heap ∧ t.reg 14 = Shadow.bit b ∧
      ∀ i : Fin 32, 16 ≤ i.val → t.reg i = s.reg i := by
  obtain ⟨u,ex,k,out⟩ := a
  have go := (p.code 8).bank_runs (s.extra (R:=16) (K:=16)) (Script.sound _ 8 ex).1
  rw [show (base16 s).extend (s.extra (R:=16) (K:=16)) = s from Store.extend_base _] at go
  refine ⟨_,go,k.heap,out,?_⟩
  intro i hi
  let j : Fin 16 := ⟨i.val-16,by omega⟩
  have e : i = Fin.natAdd 16 j := Fin.ext (by simp [j];omega)
  rw [e]
  exact Fin.addCases_right (motive:=fun _ => Word) (left:=u.reg) (right:=s.extra (R:=16) (K:=16)) j

def cmp := Shadow.check polyCmpX ![0,1] true
def loadX : Splitter.Micro := .seqList [
  .copy 1 27,.read 1 payloadField 0,.read 0 2 0,.copy 28 1,.clear 23]
def compareX : Splitter.Code := .seq 23 (loadX.toRoutine 23) (checkCode cmp)
def Locator (f : Rows) (v : Loc) :=
  (∃ row, f.lookup v.addr = some row ∧ row 2 = .ptr v.cache) ∧ Shadow.Cache f v

variable {τ : Params} {v : Window} {w : Loc} {s : Splitter.Mem}
theorem accepts_iff (h : Brackets τ v w) :
    Shadow.accepts true (decidePred polyCmpX ![(v.candidate w).point,w.point]) =
      decide (¬ v.tie w) := by
  have sign := h.sign
  cases e : decidePred polyCmpX ![(v.candidate w).point,w.point] <;> rw [e] at sign <;>
    by_cases tie : v.tie w <;> simp [Shadow.accepts,tie] <;>
    simp [Perturb.HasSign,Window.candidate,tie] at sign <;>
    have := h.left <;> have := h.right <;> linarith

theorem compareX_runs {j : ℕ} {row : Record} (h : Brackets τ v w)
    (ptr : s.reg 1 = .ptr j) (rd : s.heap.lookup j = some row)
    (pay : row payloadField = .ptr (v.candidate w).addr)
    (loc : Locator s.heap (v.candidate w)) (wc : s.reg 28 = .ptr w.cache)
    (cache : Shadow.Cache s.heap w) :
    ∃ t, compareX.Runs s t (cmp.cost+10) s.size ∧ t.heap = s.heap ∧
      t.reg 14 = Shadow.bit (decide (¬ v.tie w)) ∧ t.reg 23 = .nil ∧ t.reg 27 = .ptr j ∧
      ∀ i : Fin 32, 24 ≤ i.val → i ≠ 27 → t.reg i = s.reg i := by
  obtain ⟨⟨r,lk,c⟩,ca⟩ := loc
  let u := (((((s.put 27 (.ptr j)).put 0 (.ptr (v.candidate w).addr)).put 0
    (.ptr (v.candidate w).cache)).put 1 (.ptr w.cache)).put 23 .nil)
  have run : (loadX.toRoutine 23).Runs s u 9 s.size :=
    (Step.sound _ _ (by simp +decide [loadX,Step.seqList,Step.exec,u,Store.put,ptr,rd,pay,lk,c,wc])).1
  have args : Shadow.Loaded ![0,1] (base16 u) ![(v.candidate w).point,w.point] := by
    intro i;fin_cases i
    · exact Shadow.has_cache (v:=v.candidate w) (i:=0) rfl ca
    exact Shadow.has_cache (v:=w) (i:=1) rfl cache
  obtain ⟨t,go,ht,out,keep⟩ := check_runs (s:=u) (Shadow.check_exec polyCmpX args true)
  rw [accepts_iff h] at out
  refine ⟨_,(Routine.seq_runs 23 run go).mono (by unfold cmp;omega)
    (by change max s.size s.size ≤ _;omega),ht,out,keep 23 (by decide),keep 27 (by decide),?_⟩
  intro i hi e
  rw [keep i (by omega)]
  simp [u,Store.put,e,show i ≠ 23 by omega,show i ≠ 1 by omega,show i ≠ 0 by omega]

end DCH.Unified.Merger.ColumnRay
