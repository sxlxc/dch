module

public import DCH.Merger.Machine.TwoSourceRemoved
import Mathlib.Tactic

/-! A total bounded-record baseline for the full merger interface. Its
general replacement cost includes a scan of both sources. The local
certificate routines must account for that work to obtain Theorem 4. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem stored {s : program.machine.State} {I loc bs} (rep : Native.Rep s I loc bs) {d q} (mem : q∈I.side d) :
    program.pointAt s (bs d q)=some q := by
  let v : Creation.program.machine.State := ⟨createStart,s.reg,s.heap⟩
  exact Creation.Rep.stored (Native.Rep.creation.mp (Native.change_state (t:=v) rfl rfl rep)) mem

theorem deref {s : program.machine.State} {I loc bs} (rep : Native.Rep s I loc bs) {q} (mem : q∈I.visible) :
    ∃ i,bs.owns I q i ∧ program.baseOf s (loc.locate q)=some i := by
  let v : Creation.program.machine.State := ⟨createStart,s.reg,s.heap⟩
  exact Creation.Rep.deref (Native.Rep.creation.mp (Native.change_state (t:=v) rfl rfl rep)) mem

theorem valid {s : program.machine.State} {I loc bs} (rep : Native.Rep s I loc bs) : loc.Valid I := by
  let v : Creation.program.machine.State := ⟨createStart,s.reg,s.heap⟩
  exact Creation.Rep.valid (Native.Rep.creation.mp (Native.change_state (t:=v) rfl rfl rep))

theorem live {s : program.machine.State} {I loc bs} (rep : Native.Rep s I loc bs) :
    s.heap.keys.card≤3*(1+I.left.length+I.right.length) := by
  let v : Creation.program.machine.State := ⟨createStart,s.reg,s.heap⟩
  exact Creation.Rep.live (Native.Rep.creation.mp (Native.change_state (t:=v) rfl rfl rep))

theorem replace (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (reuse : Point → Option ℕ) :
    let pack := program.marshalUsing s reuse L
    let first := program.start pack.state (if d then right else left) (.ptr (loc.locate p)) pack.head
    let I' := I.replace d p L
    (∀ q∈L,∀ i,reuse q=some i → bs.owns I q i) →
    (∃ res,program.evaluates first res) ∧ ∀ res,program.evaluates first res →
      ∃ loc' bs',Native.Rep res.state I' loc' bs' ∧ bs.update bs' I d p pack.bases ∧
        (∀ q∈I.visible,q∈I'.visible → loc'.locate q=loc.locate q) ∧
        (∀ q∈I.visible,∀ i,program.baseOf s (loc.locate q)=some i → bs'.owns I' q i →
          program.baseOf res.state (loc'.locate q)=some i) ∧
        res.output=(I.report I').map loc'.locate ∧ res.time≤136*(1+I.left.length+I.right.length+L.length) ∧
        res.peak≤5*(1+I.left.length+I.right.length+L.length) := by
  dsimp only;intro policy
  by_cases taken : p∈L
  · obtain ⟨exists_,post⟩ := retained s I loc bs rep d p L legal taken reuse policy
    refine ⟨exists_,fun r ev => ?_⟩
    obtain ⟨loc',bs',ready,bases,holds,same,report,time,peak⟩ := post r ev
    exact ⟨loc',bs',ready,bases,holds,same,report,by omega,by omega⟩
  · obtain ⟨total,post⟩ := removed s I loc bs rep d p L legal taken reuse policy
    refine ⟨total, fun r ev => ?_⟩
    obtain ⟨loc',bs',ready,bases,holds,same,report,time,peak,_⟩ := post r ev
    exact ⟨loc',bs',ready,bases,holds,same,report,time,peak⟩

end DCH.Merger.Physical.TwoSource
