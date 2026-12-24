module

public import DCH.Merger.Machine.BridgeWalk

/-! Total, measured pointer execution of the FindBridge walk. The clock
uses the number of actual departures, including bypass moves. The loop
is a fixed program, independently of chain lengths and event counts. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code
open scoped Classical

def walkBudget (tests : ℕ) := tests*(iteration.cost+2)+1

theorem action_pos {m : BridgeMove} {p} (step : m.step=some p) : 0 < action m := by
  cases m <;> norm_num [BridgeMove.step,action] at *

theorem Layout.walk_runs {e : ExecutedSearch} (P : Layout e) (fuel : ℕ) {s : Mem} {w : SearchPosition}
    (rows : P.Rows s.heap) (at_ : P.At s w) (v : w.Valid e.A.length e.B.length e.gi e.gj)
    (go : (Comparison.less 19 18).target s=some true) {res : SearchResult}
    (result : bridgeLoop e.A e.B e.z e.jumps fuel w=some res) :
    ∃ u,walk.Runs s u (walkBudget res.tests) s.size ∧ u.heap=s.heap ∧ P.At u res.final ∧ u.reg 18=.scalar 0 ∧ res.final.Valid e.A.length e.B.length e.gi e.gj := by
  induction fuel generalizing s w res with
  | zero => simp [bridgeLoop] at result
  | succ fuel ih =>
    let m := direction (e.A.node w.left.atIndex) (e.B.node w.right.atIndex) e.z
    obtain ⟨t,ev,heap,ax,tag⟩ := P.single rows at_ v
    have native := (Script.sound iteration 5 ev).1
    have size : t.size=s.size := congrArg (fun h => h.keys.card) heap
    change t.reg 18=.scalar (action m) at tag
    change P.At t (match m.step with | none => w | some (b,f) => w.move b f e.jumps) at ax
    rw [bridgeLoop] at result
    change (match m.step with | none => some ⟨w,[],1⟩ | some (b,f) => _) = some res at result
    cases step : m.step with
    | none =>
      rw [step] at result ax
      obtain rfl := Option.some.inj result
      have found : m=.found := by cases k : m <;> simp_all [BridgeMove.step]
      have zero : t.reg 18=.scalar 0 := by simpa [found,action] using tag
      have stop : (Comparison.less 19 18).target t=some false := by simp [Comparison.target,ax.common.zero,zero]
      have last := Routine.while_done (reg:=5) (body:=iteration.code 5) stop
      have run := Routine.while_step go native last
      exact ⟨t,run.mono (by simp [walkBudget]) (by simp [size]),heap,ax,zero,v⟩
    | some pair =>
      obtain ⟨b,f⟩ := pair
      rw [step] at result ax
      let next := w.move b f e.jumps
      have toward := search_step_towards e.A e.B e.left e.right e.goal v step
      have vv := (w.move_spec v b f e.jumps toward).1
      cases tail : bridgeLoop e.A e.B e.z e.jumps fuel next with
      | none => simp [next] at tail; simp [tail] at result
      | some tailRes =>
        change (do
          let r ← bridgeLoop e.A e.B e.z e.jumps fuel next
          pure (SearchResult.mk r.final (w.source b :: r.departures) (r.tests+1))) = some res at result
        simp [tail] at result
        subst res
        have pos := action_pos step
        have more : (Comparison.less 19 18).target t=some true := by simp [Comparison.target,ax.common.zero,tag,pos]
        obtain ⟨u,back,uh,ready,zero,ok⟩ := ih (heap ▸ rows) ax vv more tail
        have run := Routine.while_step go native back
        refine ⟨u,run.mono ?_ (by simp [size]),uh.trans heap,ready,zero,ok⟩
        simp [walkBudget,Nat.add_mul]; omega

theorem Layout.search {e : ExecutedSearch} (P : Layout e) {s : Mem} (rows : P.Rows s.heap)
    (start : P.At s e.start) (go : (Comparison.less 19 18).target s=some true) :
    ∃ u,walk.Runs s u (walkBudget (e.departed.length+1)) s.size ∧
      u.heap=s.heap ∧ P.At u e.result.final ∧
      BridgeContacts e.U e.V (P.l.cell e.result.final.left.atIndex).point
        (P.r.cell e.result.final.right.atIndex).point
        (edgeSlope (P.l.cell e.result.final.left.atIndex).point (P.r.cell e.result.final.right.atIndex).point) := by
  obtain ⟨u,run,h,at_,_,inside⟩ := P.walk_runs _ rows start e.valid go e.result_spec.1
  have la := P.l.position (inside.1.2.trans_le inside.2.2.1)
  have ra := P.r.position (inside.2.2.2.1.2.trans_le inside.2.2.2.2.2)
  exact ⟨u,by simpa [ExecutedSearch.departed,e.result_spec.2.tests] using run,h,at_,by simpa only [la,ra] using e.result_spec.2.contact⟩

end DCH.Merger.Physical.BridgeCode
