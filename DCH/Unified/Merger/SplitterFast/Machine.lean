module
public import DCH.Unified.Merger.SplitterFast.Climb
public import DCH.Unified.Merger.SplitterFast.Split
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def haltStep : Micro := .seq (.clear 29) (.clear 21)
def foundStep : Micro := .seq (.clear 29) (.copy 1 21)
def commit (b : Bool) : Micro := .seqList [.const (if b then 1 else 0) 6,
  .copy 12 7,.copy 13 8,.copy 14 9,.copy 15 10,.const 1 29]
def stage (e : Expr) (i : Fin 32) : Micro := .seq e.code (.copy 1 i)
def move (b : Bool) (x y u z : Expr) : Micro :=
  .seqList [stage x 12,stage y 13,stage u 14,stage z 15,.ifEq 12 27 haltStep (commit b)]

def micro (q : Micro) := liftCode (q.toRoutine 27)
def choose (p q : Program) := branch 2 27 (branch 3 27 (micro foundStep) q)
  (branch 3 27 p (micro haltStep))

def Plan.code (o : Program) : Plan → Program
  | .ask side e p q => seq (micro e.code) (seq (inspectCode o side) (choose (p.code o) (q.code o)))
  | .jump b x y u z => micro (move b x y u z)

def Plan.fee : Plan → ℕ
  | .ask _ e p q => e.code.cost + 20 + max p.fee q.fee
  | .jump b x y u z => (move b x y u z).cost

def roundCode (o : Program) := branch 6 28 ((barriers downPlan).code o) ((barriers climbPlan).code o)

structure World (s : Mem) (xs : List Item) (a f : Rows) (p : ℕ)
    (c : ProtectedColoring xs.length) (o : Program) (cost : ℕ) : Prop where
  tree : Ready s xs p a f
  oracle : Oracle o cost f (s.reg 4) (s.reg 5) xs c

def Live (xs : List Item) (a : Rows) (v : Regs) (c : ProtectedColoring xs.length) (m : ℕ) :=
  ∃ l r, Active xs a v c m l r

def Terminal (xs : List Item) (a : Rows) (v : Regs) (c : ProtectedColoring xs.length) (m : ℕ) :=
  (v 21 = .nil ∧ (∀ i, ¬c.Uncolored i) ∧ Live xs a v c m) ∨
  (∃ i, c.Uncolored i ∧ v 21 = ptr xs i ∧ Near xs.length m i)

def Result (xs : List Item) (a : Rows) (v : Regs) (c : ProtectedColoring xs.length) (m : ℕ) :=
  (v 29 = .nil ∧ Terminal xs a v c m) ∨ (v 29 ≠ .nil ∧ Live xs a v c (m+1))

variable {s t : Mem} {xs : List Item} {a f : Rows} {p m cost : ℕ}
  {c : ProtectedColoring xs.length} {o : Program} {v : Regs}

theorem Live.same (g : Live xs a v c m) (k : Same s.reg v) : Live xs a s.reg c m := by
  obtain ⟨l,r,z⟩ := g
  exact ⟨l,r,by rw [k 6 (by decide),k 7 (by decide),k 8 (by decide)];exact z.loc,
    (k 9 (by decide)).trans z.left,(k 10 (by decide)).trans z.right,z.guard⟩

theorem World.keep (g : World s xs a f p c o cost)
    (heap : t.heap = s.heap)
    (k : ∀ i : Fin 32, i ∈ [0,4,5,24,25,27,28] → t.reg i = s.reg i) :
    World t xs a f p c o cost := by
  have b := g.tree
  refine ⟨⟨?_,heap.trans b.heap,b.disj,?_,?_,?_,?_⟩,?_⟩
  all_goals simp +decide [k 0 (by decide),k 4 (by decide),k 5 (by decide),k 24 (by decide),
    k 25 (by decide),k 27 (by decide),k 28 (by decide),b.shape,b.left,b.right,b.null,b.unit,g.oracle]

theorem World.inspect (g : World s xs a f p c o cost) {i : ℕ} {side : Bool}
    (valid : (0 < i ∧ i ≤ xs.length) ∨ (i = 0 ∧ side = false) ∨
        (i = xs.length+1 ∧ side = true)) :
    Inspect o cost s.heap (s.reg 4) (s.reg 5) side (ptr xs i) (c.inspect i) := by
  rcases valid with ⟨lo,hi⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [ptr_item lo hi]
    obtain ⟨row,lk,_,pay⟩ := g.tree.lookup (List.getElem_mem (by omega : i-1 < xs.length))
    exact .inr ⟨by simp,g.oracle.read (by rw [g.tree.heap];exact frameExt g.tree.disj) lo hi ⟨row,lk,pay⟩⟩
  · exact .inl ⟨rfl,by simp [ProtectedColoring.inspect,sentinel]⟩
  · have := c.redEnd.isLt
    have := c.beforeBlue.isLt
    exact .inl ⟨ptr_past _,by simp [ProtectedColoring.inspect,sentinel];omega⟩

theorem runMicro {q : Micro} (ev : q.exec s = some t) (z : q.allocs = 0) :
    Run (micro q) s t q.cost s.size := by
  have h := (Step.sound _ 27 ev).1
  rw [z,Nat.add_zero] at h;exact lifted h

theorem plan_bound (b : Bool) :
    (barriers (if b then downPlan else climbPlan)).fee + 5 ≤ K_step := by
  cases b <;> decide
