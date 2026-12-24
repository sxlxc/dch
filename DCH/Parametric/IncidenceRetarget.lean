module

public import DCH.Parametric.IncidenceScope
import Mathlib.Tactic

/-! Native changes of membership at known handles. Costs include testing
both missing owners and updating the counts of the touched sentinels. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Incidence.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

def detach : Code := .branch (.equal 3 2) .skip cut
def attach : Code := .branch (.equal 1 2) .skip add
def prepare : Code := ops [.assignment (.clear 2),.read 0 2 3]
def move : Code := .seq prepare (.seq detach attach)
def program := move.code 2

theorem detach_exec {s : Mem} {d m book e i} (fields : Holds d s.heap (values d m e))
    (rep : Rep m book) (scope : Scoped d book) (line : Ref.line i∈d.live)
    (ptr : s.reg 0=.ptr (d.address (.line i))) (nil_ : s.reg 2=.nil) (old : s.reg 3=ownerWord d (m.owner i)) :
    ∃ t,Edited detach s t d (unlink m i).ret e := by
  cases own : m.owner i with
  | none =>
    refine ⟨s,⟨?_,by simpa [unlink,own] using fields,⟨rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩⟩
    simp [detach,Script.exec,Comparison.target,old,nil_,ownerWord,own]
  | some u =>
    obtain ⟨root,p,n,positive⟩ := scope.neighbors rep own
    have held : s.reg 3=.ptr (d.address (.head u)) := by simpa [ownerWord,own] using old
    obtain ⟨t,out⟩ := cut_exec fields line root p n own positive ptr nil_ held
    refine ⟨t,⟨?_,out.state,out.frame,out.saved⟩⟩
    simp [detach,Script.exec,Comparison.target,held,nil_,out.execution]

theorem attach_exec {s : Mem} {d m book e i} (fields : Holds d s.heap (values d m e))
    (rep : Rep m book) (scope : Scoped d book) (line : Ref.line i∈d.live) (dest : Option ℕ)
    (room : ∀u,dest=some u → Ref.head u∈d.live)
    (ptr : s.reg 0=.ptr (d.address (.line i))) (nil_ : s.reg 2=.nil) (target : s.reg 1=ownerWord d dest) :
    ∃ t,Edited attach s t d (dest.elim m (fun u => (prepend m u i).ret)) e := by
  cases dest with
  | none =>
    exact ⟨s,⟨by simp [attach,Script.exec,Comparison.target,target,nil_,ownerWord],fields,⟨rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩⟩
  | some u =>
    have head := room _ rfl
    obtain ⟨t,out⟩ := add_exec fields line head (scope.first rep head) ptr target
    exact ⟨t,⟨by simp [attach,Script.exec,Comparison.target,target,nil_,ownerWord,out.execution],out.state,out.frame,out.saved⟩⟩

theorem move_exec {s : Mem} {d m book e i} (fields : Holds d s.heap (values d m e))
    (rep : Rep m book) (scope : Scoped d book) (line : Ref.line i∈d.live) (dest : Option ℕ)
    (room : ∀u,dest=some u → Ref.head u∈d.live)
    (ptr : s.reg 0=.ptr (d.address (.line i))) (target : s.reg 1=ownerWord d dest) :
    ∃ t,move.exec s=some t ∧ Holds d t.heap (values d (retarget m i dest).ret e) ∧ Framed d s.heap t.heap ∧
      t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 := by
  let b := (s.put 2 .nil).put 3 (ownerWord d (m.owner i))
  have start : prepare.exec s=some b := by
    simp [prepare,b,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,fields _ line,values,aux]
  obtain ⟨u,cut_⟩ := detach_exec (s:=b) fields rep scope line ptr rfl rfl
  have removed : Rep (unlink m i).ret (removeBook book i (m.owner i)) := (retarget_ok rep i none).1
  obtain ⟨t,add_⟩ := attach_exec cut_.state removed (scope.remove i _) line dest room
    ((cut_.saved 0 (by decide)).trans ptr) (cut_.saved 2 (by decide)) ((cut_.saved 1 (by decide)).trans target)
  refine ⟨t,?_,?_,⟨add_.frame.1.trans cut_.frame.1,fun j hj => (add_.frame.2 _ hj).trans (cut_.frame.2 _ hj)⟩,
    (add_.saved 0 (by decide)).trans (cut_.saved 0 (by decide)),(add_.saved 1 (by decide)).trans (cut_.saved 1 (by decide))⟩
  · simp [move,Script.exec,start,cut_.execution,add_.execution]
  · cases dest <;> exact add_.state

theorem move_runs {s : Mem} {d m book e i} (fields : Holds d s.heap (values d m e))
    (rep : Rep m book) (scope : Scoped d book) (line : Ref.line i∈d.live) (dest : Option ℕ)
    (room : ∀u,dest=some u → Ref.head u∈d.live)
    (ptr : s.reg 0=.ptr (d.address (.line i))) (target : s.reg 1=ownerWord d dest) :
    ∃ t,program.Runs s t 48 s.size ∧ Holds d t.heap (values d (retarget m i dest).ret e) ∧ Framed d s.heap t.heap ∧
      t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 := by
  obtain ⟨t,walk,rest⟩ := move_exec fields rep scope line dest room ptr target
  exact ⟨t,(move.sound 2 walk).1.mono (by decide) le_rfl,rest⟩

end DCH.IntervalTree.Incidence.Native
