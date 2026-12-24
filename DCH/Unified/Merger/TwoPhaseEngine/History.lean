module
public import DCH.Unified.Merger.TwoPhaseEngine.OpenStationary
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


open Opening SideQueue
variable {τ : Params} {S V : Finset Point} {H L : Finset Shortcut} {p q : SiteEnd S V H}
  {src : CandidateTable S} {view : SpliceView} {h : Heap} {table : ℕ → Cursor.Ends}
  {n m : ℕ} {gone : Finset ℕ} {rs : List (Bool × SiteData)} {ys : List SiteData}

/-- Transfer the forward opening results back to historical band order.
Reversed bands use the opposite archive and have no forward coloring. -/
theorem opened_rows (sites : Sites src p q)
    (al : List.Forall₂ (HistoricalRow τ view L) sites.bands rs)
    (batch : Batch h table n ((stream false rs).map reset) ys m gone) :
    ∃ rows, List.Forall₂ (HistoricalRow τ view L) sites.bands rows ∧
      stream false rows = ys ∧ stream true rows = (stream true rs).map reset ∧
      (JoinedColors sites ((rs.map Prod.snd).map reset) →
        OpeningHistory τ sites (rows.map Prod.snd)) := by
  induction sites generalizing rs n m gone ys with
  | done =>
    cases al
    cases batch
    exact ⟨[],.nil,rfl,rfl,fun _ => rfl⟩
  | @step a b r cell tail ih =>
    rw [Sites.bands] at al
    cases al with
    | @cons _ dz _ rest head more =>
      rcases dz with ⟨d,z⟩
      cases cell with
      | forward p q arc =>
        cases d
        · change Batch _ _ _ (reset z :: (stream false rest).map reset) _ _ _ at batch
          cases batch with
          | @cons j _ y _ ys k l u v ch _ next =>
            obtain ⟨rows,align,fw,bw,hist⟩ := ih more next
            have e : HistoricalRow τ view L (.ordinary (.normal a b)) (false,y) := by
              simp only [HistoricalRow,ch.payload.1,ch.bounds.1,ch.bounds.2]
              exact head
            refine ⟨(false,y)::rows,.cons e align,congrArg (y :: ·) fw,bw,?_⟩
            intro colors
            refine ⟨arc.valid.1.points.trans e.2.2.symm,?_,hist colors.2⟩
            intro cl
            rw [ch.retained cl]
            exact colors.1 (ch.mode cl)
        exact False.elim head
      | reverse e f =>
        cases d
        · exact False.elim head
        change Batch _ _ _ ((stream false rest).map reset) _ _ _ at batch
        obtain ⟨rows,align,fw,bw,hist⟩ := ih more batch
        exact ⟨(true,reset z)::rows,.cons head align,fw,congrArg (reset z :: ·) bw,hist⟩

end DCH.Unified.Merger.TwoPhaseEngine
