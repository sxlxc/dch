module

public import DCH.Parametric.SecondaryEpoch
import Mathlib.Tactic

/-! The directory descent allocates path cells. The fold only releases
them, and the adaptive contact query is allocation-free. These instruction
properties allow both programs to run on the six-field update heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.SecondaryEpoch
open PointerMachine RecordFields Parametric.SecondaryHeader Incremental Incremental.NeighborPayload
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open IntervalTree.Sentinels.Symbolic.RecordKeys
open scoped Classical

theorem directory_effect (g : Bool) : Effect g IntervalTree.BTree.Addressed.DirectoryMachine.program := by
  intro i;fin_cases i <;> trivial

theorem collector_grows : Growing VerticalQueryMachine.firstPhase := by
  have alloc : Growing VerticalPathMachine.allocate := by intro i;fin_cases i <;> trivial
  have push : Growing VerticalPathMachine.push := alloc.seq (script_effect true _ _) _
  have resume : Growing VerticalPathMachine.resume := (directory_effect true).bank 2 |>.seq (by intro i;fin_cases i <;> trivial) _
  have body : Growing VerticalPathMachine.body := push.seq ((show Growing (.skip 8 4) from fun _ => trivial).branch resume _) _
  have root : Growing VerticalPathMachine.rootProgram := (show Growing (.skip 8 4) from fun _ => trivial).branch (body.loop _ _) _
  exact (script_effect true _ _).seq ((root.bank 7).seq (script_effect true _ _) _) _

theorem call_stable (cmd : Columns.TreeMachine.Code) : Stable (lookup4 cmd) :=
  (script_stable _ _).seq (ResidentBase.lookup_stable cmd) _

theorem fold_stable : Stable (VerticalQueryMachine.lastPhase verticalQ) := by
  have pop : Stable VerticalFold.pop := (script_stable _ _).seq
    ((show Stable VerticalFold.freeHead from by intro i;fin_cases i <;> trivial).seq (script_stable _ _) _) _
  have combine : Stable VerticalFold.combine := ((script_stable _ _).bank 4).seq (script_stable _ _) _
  have b : Stable (VerticalFold.body verticalQ) := (pop.bank 13).seq (((call_stable timeTest).map _).seq (combine.bank 13) _) _
  exact (b.loop _ _).seq ((script_stable _ _).bank 13) _

theorem contact_stable : Stable contactProgram := by
  have route : Stable ContactMerge.route := (script_stable _ _).seq ((directory_effect false).bank 10) _
  have finish_ : Stable ContactQueryMachine.finishStep :=
    ((script_stable _ _).seq (script_stable _ _) _).branch (route.seq (script_stable _ _) _) _
  let Q := RegisterMap.program contactQ (ContactQueryMachine.secondaryLayout 13)
  have local_ : Stable Q := (call_stable _).map _
  have body : Stable (ContactQueryMachine.body Q) :=
    (((script_stable _ _).bank 13).seq local_ _).seq (finish_.bank 13) _
  have dispatch : Stable (ContactQueryMachine.dispatch Q) :=
    (show Stable (.skip _ _) from fun _ => trivial).branch (body.loop _ _) _
  exact ((script_stable _ _).bank 13).seq (dispatch.seq ((script_stable _ _).bank 13) _) _

def project (s : Store R 6) : Store R 4 := ⟨s.reg,Arena.project s.heap⟩

theorem supported (s : Store R 6) : Supported (Arena.metadata s.heap) (project s).heap := by
  intro i miss
  have absent : s.heap.lookup i=none := Finmap.lookup_eq_none.mpr (fun h => miss (by simpa [project] using (Finmap.mem_keys.mpr h)))
  simp [Arena.metadata,absent]

theorem restore (s : Store R 6) : store (Arena.metadata s.heap) (project s)=s := congrArg (PointerMachine.Store.mk _) (Arena.heap_project _)

def vertical6 : Routine 28 6 := .seq 0 (routine (VerticalQueryMachine.firstPhase.bank 13) 2)
  (routine (VerticalQueryMachine.lastPhase verticalQ) 2)

def contact6 := routine contactProgram 2

end DCH.Primal.Physical.SecondaryEpoch
