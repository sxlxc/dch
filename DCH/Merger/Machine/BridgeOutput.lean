module

public import DCH.Merger.Machine.BridgeRouting

/-! One native allocation for each returned stable handle. The output
cells are exactly the two-field list transferred by the public ABI. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def interface (P : Routine R F) : Program :=
  ⟨P.machine,P.first,P.first,P.first,⟨fun i => ⟨i.val,by change i.val<192;omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=192)) h)⟩,
    ⟨fun i => ⟨i.val,by change i.val<9;omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=9)) h)⟩⟩

def allocate (reg : Reg) : Routine R F := ⟨2,0,fun i => if i=0 then .alloc reg 1 else .halt⟩
def fresh (s : Mem) := s.heap.keys.sup Nat.succ

def allocation (s : Mem) (reg : Reg) : Mem := ⟨Function.update s.reg reg (.ptr (fresh s)),s.heap.insert (fresh s) (fun _ => .nil)⟩

theorem fresh_unused (s : Mem) : fresh s∉s.heap.keys := by intro h;exact Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) h)

theorem allocate_runs (s : Mem) (reg : Reg) : (allocate reg).Runs s (allocation s reg) 1 (s.size+1) := by
  let P := allocate reg
  have one : P.machine.step (P.state P.first s)=some (P.state (1 : Fin 2) (allocation s reg)) := rfl
  refine ⟨(1 : Fin 2),rfl,(Trace.step one (Trace.refl _)).weaken le_rfl ?_⟩
  simp [P,Routine.state,allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]

def resultRow (data tail : Word) : Fin 9→Word := Function.update (Function.update (fun _ => .nil) 0 data) 1 tail

def filled (s : Mem) : Mem :=
  ⟨Function.update (Function.update s.reg 34 (.ptr (fresh s))) 2 (.ptr (fresh s)),
   s.heap.insert (fresh s) (resultRow (s.reg 0) (s.reg 2))⟩

def fill : Code := .seq (putField 34 0 0) (.seq (putField 34 1 2) (assign (.copy 34 2)))

def push : Routine R F := .seq 5 (allocate 34) (fill.code 5)

theorem push_runs (s : Mem) : push.Runs s (filled s) (1+1+fill.cost) (s.size+1) := by
  have run : fill.exec (allocation s 34)=some (filled s) := by
    simp [fill,Script.exec,putField,Atom.exec,assign,Assignment.eval,allocation,filled,resultRow,Store.put,Function.update]
  have alloc := allocate_runs s 34
  have tmp : (allocation s 34).size=s.size+1 := by simp [allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]
  simpa [push,tmp] using Routine.seq_runs 5 alloc (fill.sound 5 run).1

theorem extend_nodes (P : Routine R F) {h : Storage} {i row w ns xs} (fresh : i∉h.keys) (v : Nodes (interface P) h w ns xs) :
    Nodes (interface P) (h.insert i row) w ns xs := by
  induction v with
  | nil => exact .nil
  | @cons a q r as qs old pt tail ih =>
    have ne : a≠i := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some old)
    exact .cons ((Finmap.lookup_insert_of_ne (β:=fun _ : ℕ => Fin 9 → Word) (b:=row) h ne).trans old) pt ih

theorem filled_nodes (P : Routine R F) {s : Mem} {p ns xs} (cur : s.reg 0=.ptr p) (stored : Nodes (interface P) s.heap (s.reg 2) ns xs) :
    Nodes (interface P) (filled s).heap ((filled s).reg 2) (fresh s::ns) (p::xs) := by
  change Nodes (interface P) _ (.ptr (fresh s)) _ _
  apply Nodes.cons (record:=resultRow (s.reg 0) (s.reg 2)) (by change (s.heap.insert (fresh s) _).lookup (fresh s)= _;rw [Finmap.lookup_insert];rfl)
    (by change resultRow _ _ 0=_;simp [resultRow,cur,Function.update])
  exact extend_nodes P (fresh_unused s) stored

def checkEnd : Code := .branch (.equal 0 1) (set 18 0) (set 18 1)

theorem checked (s : Mem) : checkEnd.exec s=some (s.put 18 (.scalar (if s.reg 0=s.reg 1 then 0 else 1))) := by
  by_cases eq : s.reg 0=s.reg 1 <;> simp [checkEnd,Script.exec,Comparison.target,eq,set,assign,Atom.exec,Assignment.eval]

def advance : Code := .seq (assign (.copy 32 0)) checkEnd

def emitOne : Routine R F := .seq 5 (backward.code 5) (.seq 5 push (advance.code 5))
def emitCost := backward.cost+1+((1+1+fill.cost)+1+advance.cost)
def collect : Routine R F := .repeatWhile (.less 19 18) 5 emitOne

theorem emit_one (s : Mem) {p : ℕ} {next : Word} (cur : s.reg 0=.ptr p)
    (step : backward.exec s=some (s.put 32 next)) (P : Routine R F) {base : Storage} {ids xs}
    (al : Publish.Allocated base s.heap ids) (ns : Nodes (interface P) s.heap (s.reg 2) ids xs) :
    ∃ u i,emitOne.Runs s u emitCost (s.size+1) ∧ Publish.Allocated base u.heap (i::ids) ∧
      Nodes (interface P) u.heap (u.reg 2) (i::ids) (p::xs) ∧ u.size=s.size+1 ∧
      u.reg 0=next ∧ u.reg 1=s.reg 1 ∧ u.reg 3=s.reg 3 ∧ u.reg 5=s.reg 5 ∧ u.reg 19=s.reg 19 ∧
      u.reg 18=.scalar (if next=s.reg 1 then 0 else 1) := by
  let t := s.put 32 next
  let m := filled t
  let a := m.put 0 next
  let u := a.put 18 (.scalar (if next=s.reg 1 then 0 else 1))
  have last : advance.exec m=some u := by
    simp only [advance,Script.exec,assign,Atom.exec,Assignment.eval,Option.bind_some]
    exact checked a
  have size : m.size=s.size+1 := by change (t.heap.insert (fresh t) _).keys.card=t.heap.keys.card+1;rw [insertKeys,Finset.card_insert_of_notMem (fresh_unused t)]
  have scan := Routine.seq_runs 5 (push_runs t) (advance.sound 5 last).1
  have all_ := Routine.seq_runs 5 (backward.sound 5 step).1 scan
  refine ⟨u,fresh t,all_.mono le_rfl (by rw [size];simp [t,Store.size,Store.put]),
    al.push _ _ (fresh_unused t),filled_nodes P (s:=t) cur ns,size,rfl,rfl,rfl,rfl,rfl,?_⟩
  simp [u,Store.put]

end DCH.Merger.Physical.BridgeCode
