module

public import DCH.Unified.Merger.FingerTree24Mut.Core
public import DCH.Unified.Merger.PerturbCmp
public import DCH.Unified.JoinDelete.Ops
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger.Physical PerturbCmp
open DCH.Unified.JoinDelete
open FingerTree24Mut (Step)
open scoped Classical

abbrev Mem := Store 16 10
abbrev Program := Routine 16 10
abbrev Row := Fin 10 → Word

/-- A shell is a stable locator. Its point cache is a separate record since
a symbolic operand must start with two scalars. -/
def locatorRow (base cache : ℕ) (next : Word) : Row :=
  Function.update (Function.update (Function.update (fun _ => .nil)
    0 (.ptr base)) 1 next) 2 (.ptr cache)

def pointRow (p : Point) (tag : Tag) : Row :=
  Function.update (Function.update (Function.update (fun _ => .nil)
    0 (.scalar p.1)) 1 (.scalar p.2)) 2 (.scalar tag.code)

def reportRow (base loc : ℕ) (next : Word) : Row :=
  Function.update (Function.update (Function.update (fun _ => .nil)
    0 (.ptr base)) 1 next) 3 (.ptr loc)

namespace Copy
inductive Mode
  | vertex (tag : Tag)
  | report (link : Fin 10)

def link : Mode → Fin 10
  | .vertex _ => 1
  | .report f => f

def Needs (h : Rows 10) (m : Mode) (c : Cell) : Prop :=
  match m with
  | .vertex _ => ∃ r, h.lookup c.base = some r ∧
      r 0 = .scalar c.point.1 ∧ r 1 = .scalar c.point.2
  | .report _ => True

def Source (h : Rows 10) (m : Mode) : List Cell → Prop
  | [] => True
  | c :: cs => (∃ r, h.lookup c.addr = some r ∧ r 0 = .ptr c.base ∧
      r (link m) = head cs) ∧ Needs h m c ∧ Source h m cs

structure Entry where
  src : Cell
  addr : ℕ
  cache : ℕ

def Entry.cell (e : Entry) : Cell := ⟨e.addr,e.src.base,e.src.point⟩

def shell (m : Mode) (e : Entry) (next : Word) : Row :=
  match m with
  | .vertex _ => locatorRow e.src.base e.cache next
  | .report _ => reportRow e.src.base e.src.addr next

def extra (m : Mode) (e : Entry) (h : Rows 10) : Rows 10 :=
  match m with
  | .vertex tag => h.insert e.cache (pointRow e.src.point tag)
  | .report _ => h

def hasCache (m : Mode) (e : Entry) (h : Rows 10) : Prop :=
  match m with
  | .vertex tag => h.lookup e.cache = some (pointRow e.src.point tag)
  | .report _ => True

def count : Mode → ℕ
  | .vertex _ => 1
  | .report _ => 0

def step : Mode → Step 16 10
  | .vertex tag => .seqList [
    .read 0 0 2, .read 0 1 0, .read 2 0 3, .read 2 1 4, .const tag.code 5,
    .alloc 6, .write 6 0 3, .write 6 1 4, .write 6 2 5,
    .alloc 7, .write 7 0 2, .write 7 1 1, .write 7 2 6, .copy 7 1]
  | .report f => .seqList [
    .read 0 0 2, .alloc 7, .write 7 0 2, .write 7 1 1, .write 7 3 0,
    .read 0 f 0, .copy 7 1]

theorem step_runs (s : Mem) (m : Mode) (c : Cell) (w : Word)
    (cur : s.reg 0 = .ptr c.addr)
    (row : Row) (rd : s.heap.lookup c.addr = some row)
    (b : row 0 = .ptr c.base) (n : row (link m) = w) (needs : Needs s.heap m c) :
    ∃ (t : Mem) (e : Entry),
      ((step m).toRoutine 8).Runs s t 27 (s.size + 2) ∧
      t.heap = (extra m e s.heap).insert e.addr (shell m e (s.reg 1)) ∧
      e.src = c ∧ e.addr ∉ extra m e s.heap ∧
      (∀ tag, m = .vertex tag → e.cache ∉ s.heap) ∧
      t.reg 0 = w ∧ t.reg 1 = .ptr e.addr ∧
      ∀ i : Fin 16, 8 ≤ i.val → t.reg i = s.reg i := by
  cases m with
  | vertex tag =>
    obtain ⟨r,hb,rx,ry⟩ := needs
    let p := s.heap.keys.sup Nat.succ
    let h := s.heap.insert p (pointRow c.point tag)
    let a := h.keys.sup Nat.succ
    let e : Entry := ⟨c,a,p⟩
    let reg := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s.reg 2
        (.ptr c.base)) 0 w) 3 (.scalar c.point.1)) 4 (.scalar c.point.2))
        5 (.scalar tag.code)) 6 (.ptr p)) 7 (.ptr a)) 1 (.ptr a)
    let t : Mem := ⟨reg,h.insert a (locatorRow c.base p (s.reg 1))⟩
    change row 1 = w at n
    have ev : (step (.vertex tag)).exec s = some t := by
      simp [step,Step.seqList,Step.exec,Store.put,cur,rd,b,n,hb,rx,ry,
        t,reg,locatorRow,a,h,pointRow,p]
    refine ⟨t,e,((Step.sound _ 8 ev).1.mono (by exact le_rfl) (by exact le_rfl)),rfl,rfl,
      fresh_notMem_heap h,fun _ _ => fresh_notMem_heap _,by simp [t,reg],by simp [t,reg,e],?_⟩
    intro i hi
    simp [t,reg,show i ≠ 0 by omega,show i ≠ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,
      show i ≠ 5 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega]
  | report f =>
    let a := s.heap.keys.sup Nat.succ
    let e : Entry := ⟨c,a,0⟩
    let reg := Function.update (Function.update (Function.update (Function.update s.reg 2
      (.ptr c.base)) 7 (.ptr a)) 0 w) 1 (.ptr a)
    let t : Mem := ⟨reg,s.heap.insert a (reportRow c.base c.addr (s.reg 1))⟩
    have ne : c.addr ≠ a := fun he => fresh_notMem _ (he ▸ Finmap.mem_of_lookup_eq_some rd)
    change row f = w at n
    have ev : (step (.report f)).exec s = some t := by
      simp [step,Step.seqList,Step.exec,Store.put,cur,rd,b,
        t,reg,reportRow,← show a = s.heap.keys.sup Nat.succ from rfl,
        Finmap.lookup_insert_of_ne _ ne,n]
    refine ⟨t,e,((Step.sound _ 8 ev).1.mono (by change 13 ≤ 27; decide) (by
      change s.size + 1 ≤ _; omega)),rfl,rfl,fresh_notMem_heap _,by simp,
      by simp [t,reg],by simp [t,reg,e],?_⟩
    intro i hi
    simp [t,reg,show i ≠ 0 by omega,show i ≠ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 7 by omega]

end Copy
end DCH.Unified.Merger.CertRefine
