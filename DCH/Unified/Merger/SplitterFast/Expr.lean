module
public import DCH.Unified.Merger.SplitterFast.Path
public import DCH.Unified.Merger.SplitterFast.Header
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


inductive Expr
  | nil
  | reg (i : Fin 32)
  | get (e : Expr) (f : Fields)
  | orElse (x y : Expr)

def Expr.code : Expr → Micro
  | .nil => .clear 1
  | .reg i => .copy i 1
  | .get e f => .seq e.code (.ifEq 1 27 .skip (.read 1 f 1))
  | .orElse x y => .seq x.code (.ifEq 1 27 y.code .skip)

inductive Eval (a : Rows) (v : Regs) : Expr → Word → Prop
  | nil : Eval a v .nil .nil
  | reg {i} (ok : i ∈ ([6,7,8,9,10] : List (Fin 32))) : Eval a v (.reg i) (v i)
  | get {e f x y} (go : Eval a v e x) (read : Link a x f y) : Eval a v (.get e f) y
  | fallback {e f x y} (l : Eval a v e x) (r : Eval a v f y) :
      Eval a v (.orElse e f) (alt x y)

variable {a f : Rows} {v : Regs} {s : Mem} {e : Expr} {w : Word}

theorem Eval.exec (g : Eval a v e w) (k : Same s.reg v) (heap : s.heap = a ∪ f)
    (nil : s.reg 27 = .nil) : e.code.exec s = some (s.put 1 w) := by
  induction g generalizing s with
  | nil => rfl
  | @reg i ok =>
    have m : s.reg i = v i := k i (by simp at ok ⊢;tauto)
    simp [Expr.code,Step.exec,m]
  | get _ read ih =>
    rw [Expr.code,Step.exec,ih k heap nil]
    rcases read with ⟨rfl,rfl⟩|⟨b,r,rfl,lk,rfl⟩
    · simp +decide [Step.exec,Store.put,nil]
    simp +decide [Step.exec,Store.put,nil,heap,lookup_union_owned (frame:=f) lk]
  | @fallback x y u t _ _ ih jh =>
    have keep : Same (s.put 1 u).reg v := by
      intro i m
      simp only [Store.put,Function.update_of_ne (show i ≠ 1 by intro h;subst i;revert m;decide)]
      exact k i m
    have aux := jh keep heap (by simp +decide [Store.put,nil])
    rw [Expr.code,Step.exec,ih k heap nil]
    by_cases z : u = .nil
    · subst u
      simp +decide [Step.exec,alt,Store.put,nil] at aux ⊢
      exact aux
    simp +decide [Step.exec,alt,Store.put,nil,z]

theorem Expr.zero (e : Expr) : e.code.allocs = 0 := by
  induction e <;> simp_all [Expr.code,Step.allocs]

def Expr.mid (e : Expr) := orElse (e.get item1Field) (e.get item0Field)
def Expr.last (e : Expr) := orElse (e.get item2Field) e.mid
def Expr.back (e : Expr) := orElse (e.get child3Field)
  (orElse (e.get child2Field) (e.get child1Field))

variable {xs : List Item} {d : Node}
theorem Eval.field (g : Eval a v e d.w) (b : Face xs a d) (i : Fields) :
    Eval a v (e.get i) (d.row i) := .get g (.inr ⟨_,_,rfl,b.lk,rfl⟩)
theorem Eval.first (g : Eval a v e d.w) (b : Face xs a d) :
    Eval a v (e.get item0Field) (ptr xs d.i) := b.first ▸ g.field b item0Field
theorem Eval.mid (g : Eval a v e d.w) (b : Face xs a d) :
    Eval a v e.mid (ptr xs d.j) := by
  rw [←b.mid];exact .fallback (g.field b _) (g.field b _)
theorem Eval.last (g : Eval a v e d.w) (b : Face xs a d) :
    Eval a v e.last (ptr xs d.k) := by
  rw [←b.last];exact .fallback (g.field b _) (.fallback (g.field b _) (g.field b _))
theorem Eval.back (g : Eval a v e d.w) (b : Face xs a d) :
    Eval a v e.back (lastChild d.row) :=
  .fallback (g.field b _) (.fallback (g.field b _) (g.field b _))

theorem Eval.backNil (g : Eval a v e .nil) : Eval a v e.back .nil := by
  have n (i : Fields) : Eval a v (e.get i) .nil := .get g (.inl ⟨rfl,rfl⟩)
  exact .fallback (n _) (.fallback (n _) (n _))
