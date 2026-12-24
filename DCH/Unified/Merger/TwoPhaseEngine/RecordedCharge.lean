module
public import DCH.Unified.Merger.TwoPhaseEngine.SourceCharge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Second
variable {S T V : Finset Point} {H : Finset Shortcut} {w : EdgeWindows S V}
    {p q : SiteEnd S T H} {payload : PayloadState S} {events : List (PhaseEvent S T H)}
    {bands : List (StoredBand S T H)} {work : ℕ}

/-- Recover the splitter charge from the recorded output itself.
This preserves the particular event list chosen by the archive plan. -/
theorem recorded_charge {log : RecordedEvents w p q payload events}
    (production : log.Output bands work) :
    work + (bands.map StoredBand.credit).sum ≤ payload.credit + 21*events.length + 1 := by
  induction log generalizing bands work with
  | stop =>
    rcases production with ⟨_,rfl,rfl⟩ | ⟨_,a,_,_,rfl,rfl⟩
    · simp
    simpa [StoredBand.credit] using a.charge
  | selected a _ _ _ _ _ _ il ir =>
    obtain ⟨F,G,m,n,l,r,rfl,rfl⟩ := production
    have lc := il l
    have rc := ir r
    have charge := a.charge
    simp only [PayloadState.fresh_credit] at lc rc
    simp
    omega
  | inverted a e g _ _ _ il ir =>
    obtain ⟨F,G,m,n,l,r,rfl,rfl⟩ := production
    have lc := il l
    have rc := ir r
    have charge := a.charge
    have trimL := trim_credit .high e.point.1 a.left
    have trimR := trim_credit .low g.point.1 a.right
    simp only [PayloadState.fresh_credit] at lc rc
    simp [StoredBand.credit]
    omega

end Second

end DCH.Unified.Merger.TwoPhaseEngine
