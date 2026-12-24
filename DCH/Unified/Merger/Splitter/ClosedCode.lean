module
public import DCH.Unified.Merger.Splitter.ProbeMachine
public import DCH.Unified.Merger.CertRefine.Color
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

abbrev Program := Routine Color.R 10
abbrev Extra := Fin SymbolicApply.MarkRegs → Word
abbrev base (s : Color.State) : Mem := s.base (K:=SymbolicApply.MarkRegs)

def seq (a b : Program) := Routine.seq (Color.port 27) a b
def branch (x y : Fin 32) (a b : Program) :=
  Routine.branch (.equal (Color.port x) (Color.port y)) a b
def liftCode (p : Code) : Program := p.bank SymbolicApply.MarkRegs

/-- Hide the oracle's private scratch bank between calls. -/
def Run (p : Program) (s t : Mem) (w peak : ℕ) :=
  ∀ e : Extra, ∃ f : Extra, p.Runs (s.extend e) (t.extend f) w peak

variable {p q : Program} {s t u : Mem} {w k a b : ℕ}
theorem Run.mono (r : Run p s t w a) (l : w ≤ k) (h : a ≤ b) : Run p s t k b := by
  intro e
  obtain ⟨f,go⟩ := r e
  exact ⟨f,go.mono l h⟩

theorem Run.seq (r : Run p s t w a) (d : Run q t u k b) :
    Run (seq p q) s u (w+1+k) (max a b) := by
  intro e
  obtain ⟨f,go⟩ := r e
  obtain ⟨g,done_⟩ := d f
  exact ⟨g,Routine.seq_runs _ go done_⟩

@[simp] theorem low (s : Mem) (e : Extra) (i : Fin 32) :
    (s.extend e).reg (Color.port i) = s.reg i := by simp [Color.port,Store.extend]

theorem Run.yes {i j : Fin 32} (eq : s.reg i = s.reg j) (r : Run p s t w a) :
    Run (branch i j p q) s t (w+1) (max s.size a) := by
  intro e
  obtain ⟨f,go⟩ := r e
  exact ⟨f,Routine.branch_runs (c:=.equal (Color.port i) (Color.port j)) (b:=true) (by simp [Comparison.target,eq]) go⟩

theorem Run.no {i j : Fin 32} (eq : s.reg i ≠ s.reg j) (r : Run q s t w a) :
    Run (branch i j p q) s t (w+1) (max s.size a) := by
  intro e
  obtain ⟨f,go⟩ := r e
  exact ⟨f,Routine.branch_runs (c:=.equal (Color.port i) (Color.port j)) (b:=false) (by simp [Comparison.target,eq]) go⟩

theorem lifted {code : Code} (r : code.Runs s t w a) : Run (liftCode code) s t w a :=
  fun e => ⟨e,code.bank_runs e r⟩

/-- Straight-line arithmetic mixed with field reads. -/
inductive Op
  | micro (m : Micro)
  | ar (op : Arithmetic) (x y z : Fin 32)
  | thenDo (first second : Op)

def Op.code : Op → Code
  | .micro m => m.toRoutine 27
  | .ar o x y z => Assignment.routine (.arithmetic o x y z) 10
  | .thenDo a b => Routine.seq 27 a.code b.code

def Op.cost : Op → ℕ
  | .micro m => m.cost
  | .ar .. => 1
  | .thenDo a b => a.cost+1+b.cost

def Op.space : Op → ℕ
  | .micro m => m.allocs
  | .ar .. => 0
  | .thenDo a b => a.space+b.space

def Op.eval : Op → Mem → Option Mem
  | .micro m,s => m.exec s
  | .ar o x y z,s => Assignment.eval (.arithmetic o x y z) s
  | .thenDo a b,s => (a.eval s).bind b.eval

theorem Op.sound (o : Op) (ev : o.eval s = some t) :
    o.code.Runs s t o.cost (s.size+o.space) := by
  induction o generalizing s t with
  | micro m => exact (Step.sound _ _ ev).1
  | ar => exact Assignment.runs ev
  | thenDo x y ix iy =>
    rw [eval,Option.bind_eq_some_iff] at ev
    obtain ⟨v,h,g⟩ := ev
    have r := ix h
    have := r.output_size
    exact (Routine.seq_runs 27 r (iy g)).mono le_rfl (by rw [space];omega)

def ops : List Op → Op
  | [] => .micro .skip
  | [x] => x
  | x::xs => .thenDo x (ops xs)

def num (n : ℕ) := Word.scalar n
def ptr (xs : List Item) (i : ℕ) : Word :=
  if i = 0 then .nil else optPtr ((xs[i-1]?).map Item.addr)

theorem ptr_zero (xs : List Item) : ptr xs 0 = .nil := rfl
theorem ptr_succ (xs : List Item) (i : ℕ) :
    ptr xs (i+1) = optPtr ((xs[i]?).map Item.addr) := by simp [ptr]

theorem ptr_last (xs : List Item) : ptr xs xs.length = lastPtr xs := by
  cases xs with
  | nil => rfl
  | cons i xs => simp [ptr,lastPtr,List.getLast?_eq_getElem?]

theorem ptr_first (xs : List Item) : ptr xs 1 = firstPtr xs := by
  cases xs <;> rfl

theorem ptr_item {xs : List Item} {i : ℕ} (lo : 0 < i) (hi : i ≤ xs.length) :
    ptr xs i = .ptr (xs[i-1]'(by omega)).addr := by
  simp [ptr,lo.ne',List.getElem?_eq_getElem (by omega : i-1 < xs.length),optPtr]

theorem ptr_past (xs : List Item) : ptr xs (xs.length+1) = .nil := by
  simp [ptr,optPtr]

variable {xs : List Item} {i : ℕ} {h : Rows}
theorem links (d : DLLAt h (xs.map Item.addr)) (lo : 0 < i) (hi : i ≤ xs.length) :
    ∃ a r, ptr xs i = .ptr a ∧ h.lookup a = some r ∧
      r nextField = ptr xs (i+1) ∧ (1 < i → r prevField = ptr xs (i-1)) := by
  obtain ⟨r,l,p,n⟩ := d (i-1) (by simp;omega)
  rw [List.getElem_map] at l
  refine ⟨_,_,ptr_item lo hi,l,?_,?_⟩
  · rw [n,List.getElem?_map,ptr_succ,Nat.sub_add_cancel lo]
  · intro lt
    rw [p,List.getElem?_map,ptr,ite_eq_right (by omega)]

def forward (x y : Fin 32) : Micro := .ifEq x 27 (.copy 24 y) (.read x nextField y)

theorem forward_runs {x y : Fin 32} (d : DLLAt s.heap (xs.map Item.addr))
    (hi : i ≤ xs.length) (px : s.reg x = ptr xs i)
    (left : s.reg 24 = firstPtr xs) (nil : s.reg 27 = .nil) :
    (forward x y).exec s = some (s.put y (ptr xs (i+1))) := by
  by_cases z : i = 0
  · subst i
    simp [forward,Step.exec,px,ptr_zero,nil,left,ptr_first]
  obtain ⟨_,_,e,l,n,_⟩ := links d (by omega : 0 < i) hi
  simp [forward,Step.exec,px,e,nil,l,n]

end DCH.Unified.Merger.Splitter.ClosedTree
