module

public import DCH.Parametric.HierarchyGrowMachine
import Mathlib.Tactic

/-! Key-directed insertion through a nonempty positive-height
hierarchy. The addressed machine compares the selected geometric leaf,
propagates all physical splits and publishes the resulting root. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyKeyInsert
open PointerMachine BTree Merger.Physical.BridgeCode
open PageKeyMachine (Width CutAt)
open PageCollectMachine (Indexed)
open HierarchySeekMachine (Handles Stack)
open HierarchyCarryMachine (addr)
open HierarchyKeyReplace (route narrow reg)
open HierarchyGrowMachine (Outcome Usable Separate)
open scoped Classical

abbrev Mem := HierarchyKeyReplace.Mem
abbrev Small := HierarchyReplaceMachine.Mem
abbrev Code := Script 36 4

def compareArgs : Script 32 4 := ops [.assignment (.copy 22 0),.assignment (.copy 19 1)]
def search := Routine.seq (PageKeyMachine.port 0) HierarchySeekMachine.program (.seq (PageKeyMachine.port 0)
  (PageSeekMachine.atPorts (compareArgs.code 0)) PageKeyMachine.program)
def searchTime (x : Key) (k : ℕ) (t : RecordKeys.Tree (k+1)) := HierarchySeekMachine.begin_.cost+1+
  HierarchySeekMachine.walkTime PageKeyMachine.clock x (k+1) t+1+(compareArgs.cost+1+(PageKeyMachine.clock+7))

private theorem search_runs (slots : Handles) (s : PageKeyMachine.Mem) (x : Key) (k : ℕ) (t : RecordKeys.Tree (k+1))
    {fb : Row} {tag : Point→ℕ} {arg next} (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (key : CutAt s.heap fb arg (.key x))
    (tree : HierarchySeekMachine.Stored addr slots fb tag s.heap (k+1) t next)
    (inRoot : s.reg (PageKeyMachine.port 20)=.ptr t.1) (slot : s.reg (PageKeyMachine.port 19)=.ptr (slots (k+1) t))
    (query : s.reg (PageKeyMachine.port 22)=.ptr arg) :
    let path := route x k t none
    let steps := HierarchySeekMachine.steps x (k+1) t
    ∃ u w,search.Runs s u (searchTime x k t) (s.size+steps) ∧ Stack addr u.heap w path.2.frames ∧
      u.reg (PageKeyMachine.port 2)=.scalar (Perturb.Sparse.Physical.encode (test (.key x) (.key path.1.2)).ret) ∧
      u.reg (PageKeyMachine.port 20)=.ptr path.1.1 ∧ u.reg (PageKeyMachine.port 28)=w ∧
      u.reg (PageKeyMachine.port 23)=s.reg (PageKeyMachine.port 23) ∧ u.reg (PageKeyMachine.port 26)=s.reg (PageKeyMachine.port 26) ∧
      PageEditMachine.Kept s.heap u.heap ∧ u.size=s.size+steps := by
  let steps := HierarchySeekMachine.steps x (k+1) t
  let leaf := (route x k t none).1
  obtain ⟨m,w,seek,state,stack,right,rv,keep,size,cand,degree⟩ := HierarchySeekMachine.descent_runs addr slots fb tag
    s x (k+1) t good valid key tree inRoot slot query
  have route_ := HierarchyKeyReplace.route_descent x k t none
  change HierarchySeekMachine.descent x (k+1) t []=_ at route_
  rw [route_] at state stack right rv
  let a := ((PageSeekMachine.small m).put 0 (.ptr arg)).put 1 (.ptr (slots 0 leaf))
  have ev : compareArgs.exec (PageSeekMachine.small m)=some a := by
    simp [compareArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,a,
      state.2.2.1,show (PageSeekMachine.small m).reg 19=.ptr (slots 0 leaf) from state.2.1]
  obtain ⟨b,prep,be⟩ := PageSeekMachine.ports_run m (compareArgs.sound 0 ev).1
  have bh : b.heap=m.heap := congrArg (fun z : PageSeekMachine.Small => z.heap) be
  have bs : b.size=m.size := congrArg (fun z : PageSeekMachine.Small => z.size) be
  have saved (i : Fin 32) : b.reg (PageKeyMachine.port i)=a.reg i := congrArg (fun z : PageSeekMachine.Small => z.reg i) be
  obtain ⟨u,cmp,uh,val,regs⟩ := PageKeyMachine.compare_runs b (.key x) (.key leaf.2) fb tag good valid rv
    (bh ▸ key.mono keep) (bh ▸ right) (saved 0) (saved 1)
  have run := Routine.seq_runs (PageKeyMachine.port 0) seek (Routine.seq_runs (PageKeyMachine.port 0) prep cmp)
  have sh : u.heap=m.heap := uh.trans bh
  have su : u.size=m.size := congrArg Finset.card (congrArg Finmap.keys sh)
  have sm : m.size=s.size+steps := size
  exact ⟨u,w,run.mono le_rfl (by change max (s.size+steps) (max m.size b.size)≤s.size+steps;omega),
    sh ▸ stack,val,(regs 20 (by decide)).trans ((saved 20).trans state.1),
    (regs 28 (by decide)).trans ((saved 28).trans state.2.2.2.1),(regs 23 (by decide)).trans ((saved 23).trans cand),
    (regs 26 (by decide)).trans ((saved 26).trans degree),sh ▸ keep,su.trans sm⟩

def sortArgs : Code := ops [.assignment (.copy 28 32),.assignment (.copy 26 33),.assignment (.constant 0 3)]
def pair (low high : Fin 36) : Code := ops [.assignment (.copy low 0),.assignment (.copy high 1)]
def single : Code := ops [.assignment (.copy 20 0),.assignment (.clear 1)]
def order : Code := .seq sortArgs (.branch (.equal 2 3) single (.branch (.less 2 3) (pair 23 20) (pair 20 23)))

def children (x : Key) (old : RecordKeys.Tree 0) (fresh : ℕ) (o : Ordering) :=
  (initial x old fresh o).batch.result.map (entry 0)

private theorem ordered (s : Small) (x : Key) (old : RecordKeys.Tree 0) (fresh : ℕ) (o : Ordering)
    (compare_ : s.reg 2=.scalar (Perturb.Sparse.Physical.encode o)) (l : s.reg 20=.ptr old.1)
    (r : s.reg 23=.ptr fresh)
    (existing : Indexed (addr 0) s.heap (.tip (entry 0 old)))
    (new_ : Indexed (addr 0) s.heap (.tip (entry 0 (fresh,x)))) :
    ∃ u,order.exec s=some u ∧ HierarchyRepairMachine.Inputs (addr 0) u (children x old fresh o) ∧
      u.heap=s.heap ∧ u.reg 32=s.reg 28 ∧ u.reg 33=s.reg 26 ∧ u.reg 34=s.reg 34 ∧ u.reg 35=s.reg 35 := by
  let a := ((s.put 32 (s.reg 28)).put 33 (s.reg 26)).put 3 (.scalar 0)
  have init : sortArgs.exec s=some a := rfl
  have code : a.reg 2=.scalar (Perturb.Sparse.Physical.encode o) := compare_
  have old_ : a.reg 20=.ptr old.1 := l
  have fresh_ : a.reg 23=.ptr fresh := r
  have zero : a.reg 3=.scalar 0 := rfl
  cases o with
  | eq =>
    let u := (a.put 0 (.ptr old.1)).put 1 .nil
    have ev : order.exec s=some u := by
      simp [order,Script.exec,init,Comparison.target,code,zero,Perturb.Sparse.Physical.encode,
        single,ops,Atom.exec,Assignment.eval,old_,u]
    exact ⟨u,ev,⟨rfl,rfl,existing⟩,rfl,rfl,rfl,rfl,rfl⟩
  | lt =>
    let u := (a.put 0 (.ptr fresh)).put 1 (.ptr old.1)
    have ev : order.exec s=some u := by
      norm_num [order,Script.exec,init,Comparison.target,code,zero,Perturb.Sparse.Physical.encode,
        pair,ops,Atom.exec,Assignment.eval,Store.put,Function.update,old_,fresh_,u]
    exact ⟨u,ev,⟨rfl,rfl,new_,existing⟩,rfl,rfl,rfl,rfl,rfl⟩
  | gt =>
    let u := (a.put 0 (.ptr old.1)).put 1 (.ptr fresh)
    have ev : order.exec s=some u := by
      norm_num [order,Script.exec,init,Comparison.target,code,zero,Perturb.Sparse.Physical.encode,
        pair,ops,Atom.exec,Assignment.eval,Store.put,Function.update,old_,fresh_,u]
    exact ⟨u,ev,⟨rfl,rfl,existing,new_⟩,rfl,rfl,rfl,rfl,rfl⟩

def ascend := Routine.seq 0 (order.code 0) HierarchyGrowMachine.program
def program := Routine.seq (reg 0) (search.bank 4) (RegisterMap.program ascend (Fin.natAddEmb Width))

/-- Insert at the location selected by the historical comparator, through
any positive number of resident levels. The caller supplies the new
leaf's initialized extent descriptor and the empty secondary-index
roots used when a split creates a resident. -/
theorem insert_runs (slots : Handles) (s : Mem) (x : Key) (g k : ℕ) (t : RecordKeys.Tree (k+1)) (fresh : ℕ)
    {fb : Row} {tag : Point→ℕ} {arg next vertical contact}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (key : CutAt s.heap fb arg (.key x))
    (tree : HierarchySeekMachine.Stored addr slots fb tag s.heap (k+1) t next)
    (inRoot : s.reg (reg 20)=.ptr t.1) (slot : s.reg (reg 19)=.ptr (slots (k+1) t))
    (query : s.reg (reg 22)=.ptr arg) (ptr : s.reg (reg 23)=.ptr fresh)
    (degree : s.reg (reg 26)=.scalar (g:ℝ)) (vp : (narrow s).reg 34=.ptr vertical) (cp : (narrow s).reg 35=.ptr contact)
    (old : Indexed (addr 0) s.heap (.tip (entry 0 (route x k t none).1)))
    (new_ : Indexed (addr 0) s.heap (.tip (entry 0 (fresh,x))))
    (live : Usable s.heap (route x k t none).2.frames) (unique : Separate (route x k t none).2) :
    let leaf := (route x k t none).1
    let path := (route x k t none).2
    let z := children x leaf fresh (test (.key x) (.key leaf.2)).ret
    let steps := HierarchySeekMachine.steps x (k+1) t
    ∃ u,program.Runs s u (searchTime x k t+1+(order.cost+1+(4+1+HierarchyGrowMachine.work path)))
        (s.size+steps+HierarchyGrowMachine.space path) ∧
      Outcome g path z s.heap (narrow u) ∧ u.size≤s.size+steps+HierarchyGrowMachine.space path := by
  let path := (route x k t none).2
  let leaf := (route x k t none).1
  let steps := HierarchySeekMachine.steps x (k+1) t
  obtain ⟨m,w,find_,stack,val,found,head,fresh_,g_,keep,sz⟩ := search_runs slots (s.base (K:=4)) x k t good valid key tree inRoot slot query
  let b := m.extend (s.extra (R:=Width+32) (K:=4))
  have descend := search.bank_runs (s.extra (R:=Width+32) (K:=4)) find_
  rw [Store.extend_base] at descend
  have lo (j : Fin 32) : (narrow b).reg (Fin.castAdd 4 j)=m.reg (PageKeyMachine.port j) := by
    change b.reg (reg j)=_;simp only [b,Store.extend,reg,Fin.addCases_left]
  have hi (j : Fin 4) : (narrow b).reg (Fin.natAdd 32 j)=(narrow s).reg (Fin.natAdd 32 j) := by
    have idx : (Fin.natAdd Width (Fin.natAdd 32 j) : Fin ((Width+32)+4))=Fin.natAdd (Width+32) j := by
      apply Fin.ext;exact (Nat.add_assoc Width 32 j.val).symm
    change b.reg (Fin.natAdd Width (Fin.natAdd 32 j))=s.reg (Fin.natAdd Width (Fin.natAdd 32 j))
    rw [idx];simp only [b,Store.extend,Fin.addCases_right,Store.extra]
  obtain ⟨a,ev,inputs,ah,a32,a33,a34,a35⟩ := ordered (narrow b) x leaf fresh (test (.key x) (.key leaf.2)).ret
    ((lo 2).trans val) ((lo 20).trans found) ((lo 23).trans (fresh_.trans ptr)) (old.mono keep) (new_.mono keep)
  have ke : PageEditMachine.Kept s.heap a.heap := ah ▸ keep
  have valid_ : Usable a.heap path.frames := by
    intro f hit
    obtain ⟨node,sibs⟩ := live f hit
    exact ⟨node.mono ke,fun j mem => (sibs j mem).mono ke⟩
  obtain ⟨v,edit,out,space⟩ := HierarchyGrowMachine.grow_runs a g path _ inputs (ah ▸ stack)
    (a32.trans ((lo 28).trans head)) (a33.trans ((lo 26).trans (g_.trans degree)))
    (a34.trans ((hi 2).trans vp)) (a35.trans ((hi 3).trans cp)) valid_ unique
  have run := Routine.seq_runs 0 (order.sound 0 ev).1 edit
  let u := RegisterMap.store (Fin.natAddEmb Width) b.reg v
  have call := RegisterMap.runs ascend (Fin.natAddEmb Width) b.reg run
  rw [show RegisterMap.store (Fin.natAddEmb Width) b.reg (narrow b)=b from RegisterMap.store_gather ..] at call
  have tr := Routine.seq_runs (reg 0) descend call
  have sb : b.size=s.size+steps := sz
  have sa : a.size=b.size := congrArg Finset.card (congrArg Finmap.keys ah)
  have eq : narrow u=v := RegisterMap.gather_store ..
  refine ⟨u,tr.mono le_rfl ?_,eq ▸ (out.before ke),?_⟩
  · change max (s.size+steps) (max b.size (a.size+HierarchyGrowMachine.space path))≤s.size+steps+HierarchyGrowMachine.space path
    omega
  · change v.size≤s.size+steps+HierarchyGrowMachine.space path
    rw [sa,sb] at space;exact space

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.HierarchyKeyInsert
