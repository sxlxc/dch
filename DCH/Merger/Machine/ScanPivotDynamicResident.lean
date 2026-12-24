module

public import DCH.Merger.Machine.ScanPivotDynamicAround
public import DCH.Merger.Machine.ScanPivotDynamicSuccessive
import Mathlib.Tactic

/-! The reverse invariant retains the complete queued partition of every sleeping split. Creation and each exchange populate that invariant automatically. A quiet call preserves it with no search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary Exchange ReversePatch
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp : ℕ}
  {X : Finset Point} {w : Active I} {v : Model I d X}
  {ans : CallResult (Active Y)} {f g : List Descriptor} {i j t : ℕ}

def Deep (v : Model I d X) (g : List Descriptor) (n : ℕ) :=
  Certified v.source.heap (layout v d) v.other (outside v.arc.rev) g n

structure Resident (w : Active I) (f g : List Descriptor) (i j : ℕ) : Prop where
  ready : ReadyBooks w f g i j
  deep : Deep w.model g j

private theorem inside_plain {S T : Finset Point} {G : Finset Shortcut}
    {table : CandidateTable S} {a b : SiteEnd S T G} (h : Sites table a b) :
    Plain ((inside h).map Key) := by
  induction h with
  | done => exact fun _ m => by cases m
  | step cell tail ih =>
    cases cell with
    | reverse => exact ih
    | forward =>
      intro t mem
      rcases List.mem_cons.mp mem with rfl|later
      · trivial
      · exact ih _ later

theorem resident {b : Builder I d} (made : Ordinary.Created b f g t i j) :
    Resident b.result.state f g i j := by
  have valid := made.checked.valid
  obtain ⟨front,back⟩ := made.anchored
  refine ⟨⟨valid,front,back⟩,certify back ?_⟩
  change Plain ((outside b.arc.view.back).map Key)
  rw [b.arc.view.held,←made.run.geometric.second.traces.original]
  intro t mem
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  trivial

theorem turned {z : Model I (!d) (I.side d).toFinset}
    (turn : Model.Turn I d v z t) (h : Rear z f i) : Deep z f i := by
  refine certify h ?_
  cases turn with
  | roots a l sw =>
    change Plain ((outside l.rev).map Key)
    rw [sw.reverse]
    exact inside_plain _

theorem resident_select (sel : Select w d v t) (src : Resident w f g i j) :
    Fore v (choose w d f g) (choose w d i j) ∧ Deep v (choose w d g f) (choose w d j i) := by
  obtain ⟨l,h⟩ := books sel src.ready.front src.ready.rear
  refine ⟨l,?_⟩
  cases sel with
  | same => simpa only [choose,↓reduceIte] using src.deep
  | swap turn => exact turned turn h

theorem Skip.deep {out : CallResult (Model Y d X)}
    (run : Skip I d p L reuse csp v out)
    (old : Deep v g j) (rear : Rear out.state g j) : Deep out.state g j := by
  cases run with
  | keep => exact old
  | quiet q _ _ _ steps =>
    refine ⟨rear,?_⟩
    have tag := old.tags
    rw [rear_rows,flat_keys] at tag ⊢
    change List.Forall₂ Stamp (flat q.next.arc.rev.blocks) g
    have eq : flat q.next.arc.rev.blocks=_ := ReversePatch.keep steps.renew.searches
    rw [eq]
    exact tag

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
