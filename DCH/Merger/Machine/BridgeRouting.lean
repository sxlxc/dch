module

public import DCH.Merger.Machine.BridgeInstall
public import DCH.Merger.SourceTags

/-! The incoming bridge on a stable handle and the predecessor on its
original source shell determine the exact predecessor in the union.
The program works with shared coordinates, selecting the left source
when both source occurrences are present. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def ownShell : Code := .seq (load 0 3 32) (.branch (.equal 32 5) (load 0 4 32) .skip)

def ownPrevious : Code := .seq ownShell (.seq (load 32 8 32) (.branch (.equal 32 5) .skip (load 32 2 32)))

def backward : Code := .seq (load 0 5 32) (.branch (.equal 32 5) ownPrevious .skip)

@[simp] theorem put_twice (s : Mem) (i : Reg) (a b : Word) : (s.put i a).put i b=s.put i b := by
  cases s;simp [Store.put,Function.update_idem]

structure SourcePred (h : Storage) (I : Inputs) (loc : Point → ℕ) (p : Point) where
  cell : Cell
  prior : Option Cell
  owns : p∈I.side (chooseSide I p)
  selected : if chooseSide I p then read h (loc p) 3=some .nil ∧ read h (loc p) 4=some (.ptr cell.addr)
    else read h (loc p) 3=some (.ptr cell.addr)
  prev : read h cell.addr 8=some (word prior)
  ref : ∀ q∈prior,read h q.addr 2=some (.ptr (loc q.point))
  geom : Publish.Previous (upperVertices (I.side (chooseSide I p)).toFinset) p (prior.map Cell.point)

def Incoming (h : Storage) (I : Inputs) (loc : Point→ℕ) : Prop :=
  ∀ p∈I.visible,∃ bridge,read h (loc p) 5=some (Publish.encode loc bridge) ∧
    ∀ q,bridge=some q ↔ Adjacent (upperVertices I.points) q p ∧ q∉I.side (chooseSide I p)

theorem ownShell_exec {s : Mem} {I loc p} (src : SourcePred s.heap I loc p) (cur : s.reg 0=.ptr (loc p)) (nul : s.reg 5=.nil) :
    ownShell.exec s=some (s.put 32 (.ptr src.cell.addr)) := by
  have field := src.selected
  cases k : chooseSide I p with
  | false =>
    rw [k] at field
    have read := read_exec (d:=32) cur field
    simp only [ownShell,Script.exec,read,Option.bind_some]
    simp [Comparison.target,Store.put,nul]
  | true =>
    rw [k] at field
    have first := read_exec (d:=32) cur field.1
    have last := read_exec (s:=s.put 32 .nil) (b:=0) (d:=32) cur field.2
    simp only [ownShell,Script.exec,first,Option.bind_some]
    have branch_ : (Comparison.equal 32 5).target (s.put 32 .nil)=some true := by simp [Comparison.target,Store.put,nul]
    simp only [branch_,Option.bind_some,↓reduceIte,last,put_twice]

theorem ownPrevious_exec {s : Mem} {I loc p} (src : SourcePred s.heap I loc p) (cur : s.reg 0=.ptr (loc p)) (nul : s.reg 5=.nil) :
    ownPrevious.exec s=some (s.put 32 (Publish.encode loc (src.prior.map Cell.point))) := by
  have root := ownShell_exec src cur nul
  let t := s.put 32 (.ptr src.cell.addr)
  have raw := read_exec (s:=t) (b:=32) (d:=32) (by simp [t,Store.put]) src.prev
  simp only [ownPrevious,Script.exec,root,Option.bind_some,show s.put 32 (.ptr src.cell.addr)=t from rfl,raw]
  cases k : src.prior with
  | none => simp [word,Comparison.target,t,Store.put,nul,Publish.encode,Function.update_idem]
  | some q =>
    have val := src.ref q k
    have next := read_exec (s:=t.put 32 (.ptr q.addr)) (b:=32) (d:=32) (by simp [Store.put]) val
    have branch_ : (Comparison.equal 32 5).target (t.put 32 (.ptr q.addr))=some false := by simp [Comparison.target,Store.put,t,nul]
    simp only [word,Option.map_some,Option.getD_some,branch_,Option.bind_some,Bool.false_eq_true,↓reduceIte,next]
    simp [t,Publish.encode]

theorem backward_exec {s : Mem} {I loc p} (src : SourcePred s.heap I loc p) (links : Incoming s.heap I loc) (mem : p∈I.visible)
    (cur : s.reg 0=.ptr (loc p)) (nul : s.reg 5=.nil) (pred : Publish.Previous (upperVertices I.points) p before) :
    backward.exec s=some (s.put 32 (Publish.encode loc before)) := by
  obtain ⟨edge,bf,real⟩ := links p mem
  have geo := Publish.Routing.resolve src.owns src.geom real pred
  have first := read_exec (d:=32) cur bf
  simp only [backward,Script.exec,first,Option.bind_some]
  cases k : edge with
  | none =>
    rw [k] at geo
    have body := ownPrevious_exec (s:=s.put 32 .nil) src cur nul
    have branch_ : (Comparison.equal 32 5).target (s.put 32 .nil)=some true := by simp [Comparison.target,Store.put,nul]
    simpa only [Publish.encode,Option.map_none,Option.getD_none,branch_,Option.bind_some,↓reduceIte,←geo,Option.none_or,put_twice] using body
  | some q =>
    rw [k] at geo
    simp [Publish.encode,Comparison.target,Store.put,nul,←geo]

end DCH.Merger.Physical.BridgeCode
