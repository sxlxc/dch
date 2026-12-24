module

public import DCH.Columns.TreeProbe
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! A key-directed search for an insertion or replacement slot. Each
visited ancestor becomes its own stack cell. The search allocates no
records, and stops at equality or at a missing child. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

def Table (h : Heap 4) (ids : Finset ℕ) (key : Word → ℝ) :=
  ∀ a ∈ ids, ∃ words, h.lookup a=some words ∧ words 0=.scalar (key (.ptr a))

def finishSearch : Code := set 12 1
def loadKey : Code := ops [.read 0 1 1,.read 1 0 2]
def descentBody : Code :=
  .branch (.equal 0 15) finishSearch (.seq loadKey (.branch (.equal 6 2) finishSearch
    (.branch (.less 6 2) (suspend false) (suspend true))))

def descent : Routine 16 4 := .repeatWhile descentTest 0 (descentBody.code 0)

private theorem finish_leaf (s : Mem) (root_ : s.reg 0=.nil) (nilreg : s.reg 15=.nil) :
    descentBody.exec s=some (s.put 12 (.scalar 1)) := by
  simp [descentBody,Script.exec,Comparison.target,root_,nilreg,finishSearch,Merger.Physical.BridgeCode.set,
    assign,Atom.exec,Assignment.eval]

private def keyed (s : Mem) (a : ℕ) (x : ℝ) := (s.put 1 (.ptr a)).put 2 (.scalar x)

private theorem key_exec {s : Mem} {v : Entry} {a dir c l r} {rec : Fin 4 → Word} {x : ℝ}
    (ptr : s.reg 0=.ptr v.addr) (rd : s.heap.lookup v.addr=some (orientedRow dir c l v r))
    (data : v.data=.ptr a) (words : s.heap.lookup a=some rec) (first : rec 0=.scalar x) :
    loadKey.exec s=some (keyed s a x) := by
  simp [loadKey,ops,Script.exec,Atom.exec,ptr,rd,data,words,first,keyed,Store.put]

/-- One iteration follows the chosen child and suspends the parent. The
payload table and every caller record outside the parent survive the step. -/
private theorem follow (s : Mem) (f : Crumb) (t : Tree) (a : ℕ) (rec : Fin 4 → Word) (k x : ℝ)
    (ptr : s.reg 0=.ptr f.parent.addr) (rd : s.heap.lookup f.parent.addr=some (orientedRow f.dir f.color t f.parent f.sibling))
    (data : f.parent.data=.ptr a) (words : s.heap.lookup a=some rec) (first : rec 0=.scalar x)
    (arg : s.reg 6=.scalar k) (null : s.reg 15=.nil) (diff : k≠x)
    (chosen : f.dir=decide (¬k<x)) :
    ∃ u, descentBody.exec s=some u ∧ u.reg 0=root t ∧ u.reg 4=.ptr f.parent.addr ∧
      u.heap=s.heap.insert f.parent.addr (f.record (s.reg 4)) ∧
      (∀ j : Fin 16, 5≤j.val → j≠9 → u.reg j=s.reg j) := by
  let z := keyed s a x
  obtain ⟨u,ev,rt,head,heap,save⟩ := suspend_exec z f t (s.reg 4) rd ptr rfl
  refine ⟨u,?_,rt,head,heap,fun j hj n9 => (save _ hj n9).trans ?_⟩
  · have load_ := key_exec ptr rd data words first
    have test : (Comparison.equal 0 15).target s=some false := by simp [Comparison.target,ptr,null]
    rw [descentBody,Script.exec,test];change (Script.seq loadKey _).exec s=_
    rw [Script.exec,load_,Option.bind_some]
    by_cases lt : k<x <;> simp [lt] at chosen <;> rw [chosen] at ev <;>
      simpa [Script.exec,Comparison.target,keyed,Store.put,arg,diff,lt,z] using ev
  · have n1 : j≠1 := by intro e;subst j;contradiction
    have n2 : j≠2 := by intro e;subst j;contradiction
    simp [z,keyed,Store.put,n1,n2]


def scalarProbe : Probe ℝ where
  field row x := row 0=.scalar x
  arg w _ x := w=.scalar x
  body := descentBody
  missing := by exact finish_leaf
  follow := by exact follow
  hit := by
    intro s c l v r a rec k ptr atV data words first arg null
    let z := (keyed s a k).put 12 (.scalar 1)
    have ev : descentBody.exec s=some z := by
      have load_ := key_exec (l:=l) (r:=r) ptr atV data words first
      have test : (Comparison.equal 0 15).target s=some false := by simp [Comparison.target,ptr,null]
      rw [descentBody,Script.exec,test];change (Script.seq loadKey _).exec s=_
      rw [Script.exec,load_,Option.bind_some]
      simp [Script.exec,Comparison.target,finishSearch,Merger.Physical.BridgeCode.set,assign,
        Atom.exec,Assignment.eval,keyed,Store.put,arg,z]
    refine ⟨z,ev,rfl,rfl,rfl,rfl,?_⟩
    intro j hj _ n12
    have n1 : j≠1 := by intro e;subst j;contradiction
    have n2 : j≠2 := by intro e;subst j;contradiction
    simp [z,keyed,Store.put,n1,n2,n12]

theorem descent_runs (s : Mem) (t : Tree) (fs : List Crumb) (k : ℝ) (key : Word → ℝ) (ids : Finset ℕ)
    (tab : Table s.heap ids key) (refs : References ids t) (apartKeys : Disjoint ids (names t))
    (old : Stored s.heap t) (sep : Separate t) (outside : Disjoint (names t) (stackNames fs))
    (stack : Stack s.heap (s.reg 4) fs) (ptr : s.reg 0=root t) (arg : s.reg 6=.scalar k)
    (flag : s.reg 12=.nil) (null : s.reg 15=.nil) :
    ∃ u, descent.Runs s u ((descentBody.cost+2)*(t.depth+1)+1) s.size ∧
      SearchPost s u t (locate key k t fs) :=
  scalarProbe.descent_runs s t fs k key ids tab refs apartKeys old sep outside stack ptr arg flag null

end DCH.Columns.TreeMachine
