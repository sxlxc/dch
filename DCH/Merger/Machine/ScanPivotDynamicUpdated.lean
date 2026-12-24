module

public import DCH.Merger.Machine.ScanPivotDynamicContactClosed
import Mathlib.Tactic

/-! A costed update retaining both complete descriptor books. The sufficient condition is geometric, checked on the input neighbors. Non-contact splices and retained pivots need no condition on the zones. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open EqualityIndex Overlay Reestablish ReversePatch
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp handle : ℕ}
  {X : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
  {t : ContactTrace v p L} {book : List Ordinary.Descriptor} {before k u : ℕ}



open Ordinary
variable {f g : List Descriptor} {i j : ℕ}
def Guarded (w : Model I d X) (p : Point) (L : List Point) :=
  p∉L → ∃lo hi,w.Interior p lo hi ∧
    (w.Contact lo hi → lo.1∈forwardZone X (I.side d).toFinset w.G ∧ hi.1∈forwardZone X (I.side d).toFinset w.G)

inductive UpdatedBooks (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (f g : List Descriptor) (i j : ℕ) :
    {X : Finset Point} → Model I d X → {Y : Inputs} → CallResult (Model Y d X) →
    List Descriptor → List Descriptor → ℕ → ℕ → ℕ → Prop
  | short {X : Finset Point} {v : Model I d X} {Y : Inputs} {out : CallResult (Model Y d X)}
      (skip : Skip I d p L reuse csp v out) :
    UpdatedBooks I d p L reuse csp f g i j v out f g i j 0
  | contact {lo hi : Point} {v : Model I d (I.side (!d)).toFinset}
      (read_ : (v.read (v.loc p)).ret=some p)
      (diff : (v.test (v.loc p) L).ret=false)
      (t : ContactTrace v p L) (steps : t.Runs (v.loc p) lo hi reuse)
      (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
      (cuts : Direct.Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
        t.entry.guide.contacts v.fixed.ports)
      (closed : Closed t) {f' g' i' j' k} (paid : Repaired t reuse f g f' g' i' j' k) :
    UpdatedBooks I d p L reuse csp f g i j v (v.finish (v.loc p) L reuse (t.result lo hi)) f' g' i' j' k

theorem UpdatedBooks.step {Y : Inputs} {out : CallResult (Model Y d X)}
    {f' g' : List Descriptor} {i' j' : ℕ}
    (run : UpdatedBooks I d p L reuse csp f g i j w out f' g' i' j' k) : w.Step (w.loc p) L reuse csp out := by
  cases run with
  | short skip => exact skip.step
  | contact read_ diff t steps phase cuts =>
    exact .splice read_ diff (Metered.entry_spec _ _ _ _ _).1 (.inl (.run t steps phase cuts))

local notation "J" => I.replace d p L

theorem updated (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (left : Fore w f i) (right : Rear w g j)
    (range : Guarded w p L)
    (policy : ∀q∈L,∀a,reuse q=some a → (basesOf w.source.A w.source.B).owns I q a)
    (large : 125≤csp) :
    ∃(out : CallResult (Model (J) d X)),∃f' g' i' j' k,
      UpdatedBooks I d p L reuse csp f g i j w out f' g' i' j' k ∧
      Fore out.state f' i' ∧ Rear out.state g' j' ∧
      k+i'+j'≤ i+j+10*L.length+23+20068*out.time := by
  by_cases clear : Clear w p L
  · obtain ⟨out,short⟩ := skip ok legal gp gp' ex ex' clear policy csp
    have valid := (short.step.correct ok legal gp gp' ex ex').2.valid
    obtain ⟨front_,back_⟩ := short.both ok legal valid left right
    exact ⟨_,_,_,_,_,_,.short short,front_,back_,by omega⟩
  have id_ := ok.fixedSet
  subst X
  have gone : p∉L := fun keep => clear fun h => (h keep).elim
  obtain ⟨lo,hi,inside,zone⟩ := range gone
  have hit : w.Contact lo hi := by
    by_contra no
    exact clear fun _ => ⟨lo,hi,inside,no⟩
  obtain ⟨out,run,_⟩ := ok.replace_contact legal (absent_pivot ok.legal legal ex gone)
    gp gp' ex ex' inside hit large policy
  have read := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
  have diff : (w.test (w.loc p) L).ret=false := by simpa only [gone,decide_false] using ok.test legal
  cases run with
  | run t steps phase cuts =>
    have closed := closed_of_zone phase (zone hit).1 (zone hit).2
    have step : w.Step (w.loc p) L reuse csp (w.finish (w.loc p) L reuse (t.result lo hi)) :=
      .splice read diff (Metered.entry_spec _ _ _ _ _).1 (.inl (.run t steps phase cuts))
    have after := (step.correct ok legal gp gp' ex ex').2.valid
    obtain ⟨_,_,_,_,_,trace,first,last,bill⟩ :=
      closed_contact ok legal gone step after steps phase cuts closed left right
    refine ⟨_,_,_,_,_,_,.contact read diff t steps phase cuts closed trace,first,last,?_⟩
    rw [Model.finish];dsimp only;omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
