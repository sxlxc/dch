module

public import DCH.Incremental.BoundaryMachine
public import DCH.Incremental.Contact
public import DCH.Incremental.Seek
import Mathlib.Tactic

/-! Four-field upper-chain payloads. Coordinates occupy the first
two fields and the remaining fields are nullable adjacency handles.
The resident neighbor coordinates can be read in constant time. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Merger Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine BoundaryMachine
open FingerTree.ReadCode.Block (Heap)
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open scoped Classical

def AtPoint (h : Heap 4) (w : Word) (p : Point) := ∃ a xs, w=.ptr a ∧ h.lookup a=some xs ∧
  xs 0=.scalar p.1 ∧ xs 1=.scalar p.2

def AtOption (h : Heap 4) (w : Word) : Option Point → Prop
  | none => w=.nil
  | some p => AtPoint h w p

def Resident (h : Heap 4) (w : Word) (N : Neighbors) := ∃ a l r, w=.ptr a ∧
  h.lookup a=some (row (.scalar N.point.1) (.scalar N.point.2) l r) ∧
  AtOption h l N.prev ∧ AtOption h r N.next

theorem Resident.point {h w N} (rep : Resident h w N) : AtPoint h w N.point := by
  obtain ⟨a,l,r,ptr,rd,_,_⟩ := rep
  exact ⟨a,_,ptr,rd,rfl,rfl⟩

def Scratch (i : Fin 16) : Prop := i = 2 ∨ (4 ≤ i.val ∧ i.val < 12)
def ReadAtom : Atom 16 4 → Prop
  | .write .. => False
  | .read _ _ i | .assignment (.clear i) | .assignment (.copy _ i)
    | .assignment (.constant _ i) | .assignment (.arithmetic _ _ _ i) => Scratch i

def ReadTest : Code → Prop
  | .skip => True
  | .atom a => ReadAtom a
  | .branch _ a b | .seq a b => ReadTest a ∧ ReadTest b

def Safe (s u : Mem) := u.heap=s.heap ∧ ∀ i,¬Scratch i → u.reg i=s.reg i

theorem safe_put (s : Mem) {i : Fin 16} (scratch : Scratch i) (w : Word) : Safe s (s.put i w) :=
  ⟨rfl,fun j hj => Function.update_of_ne (fun (e : j=i) => hj (e ▸ scratch)) ..⟩

theorem ReadAtom.safe {a : Atom 16 4} {s u : Mem} (ok : ReadAtom a) (ev : a.exec s=some u) : Safe s u := by
  cases a with
  | write => contradiction
  | read b f d =>
    cases e : s.reg b <;> simp [Atom.exec,e] at ev
    obtain ⟨row,_,eq⟩ := Option.bind_eq_some_iff.mp ev
    cases eq;exact safe_put s ok _
  | assignment a =>
    cases a with
    | clear | copy | constant => simp [Atom.exec,Assignment.eval] at ev;subst u; exact safe_put s ok _
    | arithmetic op x y d =>
      cases ex : s.reg x <;> cases ey : s.reg y <;> simp [Atom.exec,Assignment.eval,ex,ey] at ev
      subst u;exact safe_put s ok _

theorem ReadTest.safe {C : Code} (ok : ReadTest C) {s u : Mem} (ev : C.exec s=some u) : Safe s u := by
  induction C generalizing s u with
  | skip => cases ev;exact ⟨rfl,fun _ _ => rfl⟩
  | atom a => exact ReadAtom.safe ok ev
  | seq a b ia ib =>
    obtain ⟨m,ea,eb⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨ha,ra⟩ := ia ok.1 ea
    obtain ⟨hb,rb⟩ := ib ok.2 eb
    exact ⟨hb.trans ha,fun j hj => (rb j hj).trans (ra j hj)⟩
  | branch test a b ia ib =>
    cases et : test.target s with
    | none => simp [Script.exec,et] at ev
    | some v =>
      cases v <;> simp [Script.exec,et] at ev
      · exact ib ok.2 ev
      · exact ia ok.1 ev

theorem makeTest {cmd : Code} {h env valid pred} (ok : ReadTest cmd)
    (apply_ : ∀ s w, s.heap=h → Args s env → s.reg 1=w → valid w →
      ∃ u,cmd.exec s=some u ∧ u.reg 2=flag (pred w)) : Test cmd h env valid pred := by
  constructor
  intro s w heap args word valid_
  obtain ⟨u,ev,val⟩ := apply_ s w heap args word valid_
  obtain ⟨mem,regs⟩ := ok.safe ev
  refine ⟨u,ev,mem.trans heap,regs 0 (by unfold Scratch;decide),(regs 1 (by unfold Scratch;decide)).trans word,val,regs 3 (by unfold Scratch;decide),?_⟩
  intro j hj
  exact (regs j (by unfold Scratch;omega)).trans (args j hj)

def result (b : Bool) : Code := if b then set 2 1 else assign (.clear 2)
theorem result_exec (s : Mem) (b : Bool) : (result b).exec s=some (s.put 2 (flag b)) := by cases b <;> rfl

def decideLess (x y : Fin 16) (positive : Bool) : Code :=
  .branch (.less x y) (result positive) (result (!positive))

theorem decideLess_exec (s : Mem) {x y : Fin 16} {a b : ℝ} (ex : s.reg x=.scalar a) (ey : s.reg y=.scalar b)
    (pol : Bool) : (decideLess x y pol).exec s=some (s.put 2 (flag (if a<b then pol else !pol))) := by
  by_cases lt : a<b <;> simp [decideLess,Script.exec,Comparison.target,ex,ey,lt,result_exec]

def columnTest (left : Bool) : Code :=
  .seq (load 1 0 4) (if left then decideLess 12 4 false else decideLess 4 12 false)

theorem column_test (h : Heap 4) (env : Fin 16 → Word) (x : ℝ) (arg : env 12=.scalar x)
    (read : Word → Neighbors) (left : Bool) :
    Test (columnTest left) h env (fun w => Resident h w (read w))
      (fun w => if left then decide (key (read w)≤x) else decide (x≤key (read w))) := by
  apply makeTest (by cases left <;> simp [columnTest,load,ReadTest,ReadAtom,decideLess,result,Merger.Physical.BridgeCode.set,assign,Scratch])
  intro s w heap args ptr rep
  obtain ⟨a,xs,word,rd,first,_⟩ := rep.point
  let m := s.put 4 (.scalar (read w).point.1)
  have load_ : (load 1 0 4 : Code).exec s=some m := by simp [load,Script.exec,Atom.exec,ptr,word,heap,rd,first,m]
  have col : m.reg 4=.scalar (key (read w)) := by simp [m,Store.put,key]
  have query : m.reg 12=.scalar x := (args 12 (by decide)).trans arg
  rw [columnTest,Script.exec,load_,Option.bind_some]
  cases left
  · obtain ev := decideLess_exec m col query false
    refine ⟨_,ev,?_⟩
    by_cases lt : key (read w)<x <;> simp [Store.put,lt,show (x≤key (read w)) ↔ ¬key (read w)<x from not_lt.symm]
  · obtain ev := decideLess_exec m query col false
    refine ⟨_,ev,?_⟩
    by_cases lt : x<key (read w) <;> simp [Store.put,lt,show (key (read w)≤x) ↔ ¬x<key (read w) from not_lt.symm]

end DCH.Incremental.NeighborPayload
