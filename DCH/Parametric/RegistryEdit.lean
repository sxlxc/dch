module

public import DCH.Parametric.RegistryAgreement
import Mathlib.Tactic

/-! The native registry update changes the selected and settled lists
on one heap and returns both original operation arguments. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence Merger.Physical.BridgeCode
open scoped Classical

def enter : Code := ops [.assignment (.copy 0 10),.assignment (.copy 1 11),.assignment (.copy 1 12),.assignment (.clear 13)]
def leave : Code := ops [.assignment (.copy 10 0),.assignment (.copy 12 1)]
def edit (f : Field) : Routine 14 6 := .seq 13 (enter.code 13) (.seq 13 (call (selected f))
  (.seq 13 ((agreement (opposite f)).code 13) (.seq 13 (call .settled) (leave.code 13))))

private theorem moved (s : State) (w : Field) (i : ℕ) (dest : Option ℕ) :
    let b := (selected w).put s (retarget ((selected w).get s) i dest).ret
    Lane.settled.put b (retarget (Lane.settled.get b) i (agree dest (((opposite w).get b).owner i))).ret =
      (Registry.edit w s i dest).ret := by
  cases w with
  | actual => rfl
  | canonical =>
    have eq : agree dest (s.actual.owner i)=agree (s.actual.owner i) dest := by by_cases e : dest=s.actual.owner i <;> simp [agree,e,eq_comm]
    change State.mk _ _ (retarget s.settled i (agree dest (s.actual.owner i))).ret=_
    rw [eq];rfl

theorem edit_runs (w : Field) {s : Mem} {c e state i} (old : At c e s.heap state) (line : Ref.line i∈c.nodes.live)
    (dest : Option ℕ) (room : Room c dest) (ptr : s.reg 0=.ptr (c.nodes.address (.line i))) (target : s.reg 1=page c dest) :
    ∃ t,(edit w).Runs s t 135 s.size ∧ At c e t.heap (Registry.edit w state i dest).ret ∧
      t.heap.keys=s.heap.keys ∧ (∀j,j∉c.areaAll → t.heap.lookup j=s.heap.lookup j) ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 := by
  let b := (((s.put 10 (s.reg 0)).put 11 (s.reg 1)).put 12 (s.reg 1)).put 13 .nil
  have start : enter.exec s=some b := by simp [enter,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b]
  let state' := (selected w).put state (retarget ((selected w).get state) i dest).ret
  obtain ⟨u,first,updated,frame,high⟩ := call_runs (s:=b) old (selected w) line dest room ptr target rfl
  have lineU : u.reg 10=.ptr (c.nodes.address (.line i)) := (high 10 (by decide)).trans ptr
  have destU : u.reg 11=page c dest := (high 11 (by decide)).trans target
  have zeroU : u.reg 13=.nil := high 13 (by decide)
  let agreed := agree dest (((opposite w).get state').owner i)
  obtain ⟨z,agree_,mem,lineZ,destZ,zeroZ,settledZ⟩ := agreement_exec updated (opposite w) line dest room lineU destU zeroU
  have current : At c e z.heap state' := mem ▸ updated
  obtain ⟨v,second,settled,frame',more⟩ := call_runs current .settled line agreed (agree_room room) (lineZ.trans lineU) settledZ (zeroZ.trans zeroU)
  let t := (v.put 0 (v.reg 10)).put 1 (v.reg 12)
  have end_ : leave.exec v=some t := by simp [leave,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,t]
  have full := Routine.seq_runs 13 (enter.sound 13 start).1 (Routine.seq_runs 13 first
    (Routine.seq_runs 13 ((agreement (opposite w)).sound 13 agree_).1 (Routine.seq_runs 13 second (leave.sound 13 end_).1)))
  have zu : z.size=u.size := congrArg (fun h => h.keys.card) mem
  have us : u.size=s.size := congrArg Finset.card frame.1
  have vs : v.size=z.size := congrArg Finset.card frame'.1
  refine ⟨t,full.mono (by change 8+1+(53+1+(10+1+(53+1+4)))≤135;decide)
    (by change max s.size (max s.size (max u.size (max z.size v.size)))≤_;omega),
    moved state w i dest ▸ settled,frame'.1.trans ((congrArg Finmap.keys mem).trans frame.1),?_,
    (more 10 (by decide)).trans (lineZ.trans (high 10 (by decide))),
    (more 12 (by decide)).trans (destZ.trans (high 12 (by decide)))⟩
  intro j miss
  have outside (k : Lane) : j∉c.area k := fun hi => miss (c.inside k hi)
  exact (frame'.2 _ (outside .settled)).trans ((congrArg (fun h => h.lookup j) mem).trans (frame.2 _ (outside (selected w))))

end DCH.IntervalTree.Registry.Native
