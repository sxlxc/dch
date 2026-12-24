module

public import DCH.Parametric.HierarchyReplaceMachine
import Mathlib.Tactic

/-! A key-directed, root-to-root change through the addressed B-tree.
Both the descent and the unbounded return traversal run on the same
heap. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyKeyReplace
open PointerMachine BTree Merger.Physical.BridgeCode
open PageKeyMachine (Width CutAt)
open PageCollectMachine (Indexed)
open HierarchySeekMachine (Handles)
open HierarchyReplaceMachine (Path handle Alive Result)
open scoped Classical

def add {k} (t : RecordKeys.Tree (k+1)) (f : RecordKeys.Page.Focus (RecordKeys.Tree k))
    (outer : Option (Path (k+1))) : Path k :=
  match outer with | none => .last t f | some path => .more t f path

def crumbs {k} : Option (Path k) → List HierarchySeekMachine.Frame
  | none => []
  | some outer => outer.frames

theorem add_frames {k} (t : RecordKeys.Tree (k+1)) (f : RecordKeys.Page.Focus (RecordKeys.Tree k))
    (outer : Option (Path (k+1))) : (add t f outer).frames=⟨k,t,f⟩::crumbs outer := by cases outer <;> rfl

/-- The bottom-up typed continuation made by top-down historical-key search. -/
def route (x : Key) : (k : ℕ) → RecordKeys.Tree (k+1) → Option (Path (k+1)) → RecordKeys.Tree 0 × Path 0
  | 0,t,outer =>
    let f := (t.2.dir.seek x []).ret.1
    (f.entry.data,add t f outer)
  | k+1,t,outer =>
    let f := (t.2.dir.seek x []).ret.1
    route x k f.entry.data (some (add t f outer))

theorem route_descent (x : Key) (k : ℕ) (t : RecordKeys.Tree (k+1)) (outer : Option (Path (k+1))) :
    HierarchySeekMachine.descent x (k+1) t (crumbs outer)=
      ((route x k t outer).1,(route x k t outer).2.frames) := by
  induction k with
  | zero => simp only [HierarchySeekMachine.descent,route,add_frames]
  | succ k ih =>
    rw [HierarchySeekMachine.descent,route,← add_frames]
    exact ih (t.2.dir.seek x []).ret.1.entry.data (some (add t (t.2.dir.seek x []).ret.1 outer))

abbrev Mem := PointerMachine.Store ((Width+32)+4) 4
abbrev Code := Script 36 4
def reg (i : Fin 32) := Fin.castAdd 4 (PageKeyMachine.port i)
def narrow (s : Mem) : HierarchyReplaceMachine.Mem := RegisterMap.gather (Fin.natAddEmb Width) s
def args : Code := ops [.assignment (.copy 28 32),.assignment (.copy 23 0)]
def applyPath := Routine.seq 0 (args.code 0) HierarchyReplaceMachine.program
def program := Routine.seq (reg 0) (HierarchySeekMachine.program.bank 4) (RegisterMap.program applyPath (Fin.natAddEmb Width))

/-- Given an indexed replacement, search for the requested historical
key and rewrite the residents back to the physical root. All ancestor
addresses and sibling paths come from this run's search. -/
theorem replace_runs (names : ℕ→ℕ) (slots : Handles) (s : Mem) (x : Key) (k : ℕ) (t : RecordKeys.Tree (k+1))
    (e : RecordKeys.Item (RecordKeys.Tree 0)) {fb : Row} {tag : Point→ℕ} {arg next}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (key : CutAt s.heap fb arg (.key x))
    (tree : HierarchySeekMachine.Stored (handle names) slots fb tag s.heap (k+1) t next)
    (inRoot : s.reg (reg 20)=.ptr (handle names (k+1) t)) (slot : s.reg (reg 19)=.ptr (slots (k+1) t))
    (query : s.reg (reg 22)=.ptr arg) (ptr : s.reg (reg 23)=.ptr (handle names 0 e.data))
    (index : Indexed (handle names 0) s.heap (.tip e)) (live : Alive names s.heap (route x k t none).2.frames) :
    let path := (route x k t none).2
    let steps := HierarchySeekMachine.steps x (k+1) t
    let lookup := HierarchySeekMachine.begin_.cost+1+HierarchySeekMachine.walkTime PageKeyMachine.clock x (k+1) t
    ∃ u, program.Runs s u (lookup+1+(4+1+(path.work+6))) (s.size+steps+path.space) ∧
      Result names (narrow u) (path.result e) ∧ u.size=s.size+steps+path.space := by
  let path := (route x k t none).2
  let steps := HierarchySeekMachine.steps x (k+1) t
  obtain ⟨m,w,seek,state,stack,_,_,keep,size,candidate,_⟩ := HierarchySeekMachine.descent_runs (handle names) slots fb tag
    (s.base (K:=4)) x (k+1) t good valid key tree inRoot slot query
  let b := m.extend (s.extra (R:=Width+32) (K:=4))
  have start := HierarchySeekMachine.program.bank_runs (s.extra (R:=Width+32) (K:=4)) seek
  rw [Store.extend_base] at start
  have route_ := route_descent x k t none
  change HierarchySeekMachine.descent x (k+1) t []=_ at route_
  rw [route_] at stack
  have saved : (narrow b).reg 28=w := by change b.reg (reg 28)=_;simpa only [reg,b,Store.extend,Fin.addCases_left] using (show m.reg (PageKeyMachine.port 28)=w from state.2.2.2.1)
  have fresh : (narrow b).reg 23=.ptr (handle names 0 e.data) := by
    change b.reg (reg 23)=_;simpa only [reg,b,Store.extend,Fin.addCases_left] using candidate.trans ptr
  let a := ((narrow b).put 32 w).put 0 (.ptr (handle names 0 e.data))
  have ev : args.exec (narrow b)=some a := by
    simp [args,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,a,saved,fresh]
  obtain ⟨v,edit,out,vs,_⟩ := HierarchyReplaceMachine.replace_runs names a path e (index.mono keep) stack
    (fun f hf => (live f hf).mono keep) rfl rfl
  have run := Routine.seq_runs 0 (args.sound 0 ev).1 edit
  let u := RegisterMap.store (Fin.natAddEmb Width) b.reg v
  have call := RegisterMap.runs applyPath (Fin.natAddEmb Width) b.reg run
  rw [show RegisterMap.store (Fin.natAddEmb Width) b.reg (narrow b)=b from RegisterMap.store_gather ..] at call
  have tr := Routine.seq_runs (reg 0) start call
  have bs : b.size=s.size+steps := size
  have us : u.size=b.size+path.space := vs
  have eq : narrow u=v := RegisterMap.gather_store ..
  exact ⟨u,tr.mono le_rfl (by change max (s.size+steps) (max b.size (b.size+path.space))≤s.size+steps+path.space;omega),
    eq ▸ out,us.trans (congrArg (·+path.space) bs)⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyKeyReplace
