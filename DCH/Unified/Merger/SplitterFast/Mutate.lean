module
public import DCH.Unified.Merger.SplitterFast.Delete
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

/-- Initialize the two local constants. No scratch register has an input convention. -/
def constants : Micro := .seq (.clear 27) (.const 1 28)
def initialized (s : Mem) := (s.put 27 .nil).put 28 (.scalar 1)
def withConstants (code : Code) := Routine.seq 27 (constants.toRoutine 27) code

variable {s : Mem} {h f : Rows} {p : ℕ} {es : Entries}

theorem initializeOpen (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h) :
    let u := initialized s
    (constants.toRoutine 27).Runs s u 3 s.size ∧
    Rep (u.reg 0) (u.reg 24) (u.reg 25) es p h ∧
    u.reg 27 = .nil ∧ u.reg 28 = .scalar 1 ∧ u.reg 2 = s.reg 2 ∧ u.reg 3 = s.reg 3 := by
  refine ⟨(Step.sound _ _ rfl).1,?_⟩
  simp +decide [initialized,Store.put,b]

def extendLeft := withConstants growLeft

theorem extendLeft_fast_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) {k : ℝ} {v : Word}
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ x ∈ es, k < x.1) :
    let us := (k,v)::es
    ∃ t q g w, extendLeft.Runs s t w (f.keys.card+2*(es.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      w + openPhi us q ≤ openPhi es p + (C_mut+4) := by
  obtain ⟨run,rep,z,one,x,y⟩ := initializeOpen b
  obtain ⟨t,q,g,w,go,out,dg,r,fee⟩ :=
    extendLeft_ready_runs (s:=initialized s) rep heap d z one (x.trans key) (y.trans pay) ord
  have sz : s.size ≤ _ := go.input_size
  exact ⟨t,q,g,_,(Routine.seq_runs 27 run go).mono le_rfl (max_le sz le_rfl),out,dg,r,by omega⟩

def extendRight := withConstants growRight

theorem extendRight_fast_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) {k : ℝ} {v : Word}
    (key : s.reg 2 = .scalar k) (pay : s.reg 3 = v) (ord : ∀ x ∈ es, x.1 < k) :
    let us := es ++ [(k,v)]
    ∃ t q g w, extendRight.Runs s t w (f.keys.card+2*(es.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      w + openPhi us q ≤ openPhi es p + (C_mut+4) := by
  obtain ⟨run,rep,z,one,x,y⟩ := initializeOpen b
  obtain ⟨t,q,g,w,go,out,dg,r,fee⟩ :=
    extendRight_ready_runs (s:=initialized s) rep heap d z one (x.trans key) (y.trans pay) ord
  have sz : s.size ≤ _ := go.input_size
  exact ⟨t,q,g,_,(Routine.seq_runs 27 run go).mono le_rfl (max_le sz le_rfl),out,dg,r,by omega⟩

def deleteMin := withConstants popMin

theorem deleteMin_fast_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) :
    let us := es.tail
    let x := es.head?
    ∃ t q g w, deleteMin.Runs s t w s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      t.reg 29 = (x.map fun e => Word.scalar e.1).getD .nil ∧
      t.reg 30 = (x.map Prod.snd).getD .nil ∧ w + openPhi us q ≤ openPhi es p + (C_mut+4) := by
  obtain ⟨run,rep,z,one,_⟩ := initializeOpen b
  obtain ⟨t,q,g,w,go,out,dg,r,k,v,fee⟩ :=
    deleteMin_ready_runs (s:=initialized s) rep heap d z one
  have sz : s.size ≤ _ := go.input_size
  exact ⟨t,q,g,_,(Routine.seq_runs 27 run go).mono le_rfl (max_le sz le_rfl),out,dg,r,k,v,by omega⟩

def deleteMax := withConstants popMax

theorem deleteMax_fast_runs (b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (heap : s.heap = h ∪ f) (d : h.Disjoint f) :
    let us := es.dropLast
    let x := es.getLast?
    ∃ t q g w, deleteMax.Runs s t w s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      t.reg 29 = (x.map fun e => Word.scalar e.1).getD .nil ∧
      t.reg 30 = (x.map Prod.snd).getD .nil ∧ w + openPhi us q ≤ openPhi es p + (C_mut+4) := by
  obtain ⟨run,rep,z,one,_⟩ := initializeOpen b
  obtain ⟨t,q,g,w,go,out,dg,r,k,v,fee⟩ :=
    deleteMax_ready_runs (s:=initialized s) rep heap d z one
  have sz : s.size ≤ _ := go.input_size
  exact ⟨t,q,g,_,(Routine.seq_runs 27 run go).mono le_rfl (max_le sz le_rfl),out,dg,r,k,v,by omega⟩
