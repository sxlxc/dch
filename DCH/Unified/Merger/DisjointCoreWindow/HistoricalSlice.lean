module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalCursor
public import DCH.Unified.Merger.DisjointCoreCreate.Payload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Overlay Historical Exchange DisjointCoreTwoPhase
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {tab : CandidateTable S} {a b c : SiteEnd S V H}

theorem inside_append (left : Sites tab a b) (right : Sites tab b c) :
    inside (left.append right) = inside left ++ inside right := by
  induction left with
  | done => rfl
  | step cell tail ih =>
    cases cell with
    | forward => exact congrArg (_ :: ·) (ih right)
    | reverse => exact ih right

/-- The three streams contain exactly the physical forward records, including
the shared endpoint in both adjacent splitter payloads. -/
theorem Guarded.live_rows (w : Guarded τ S V T H L ss us v l r own) :
    ∃ pre live post, ss = pre ++ (live ++ post) ∧
      List.Forall₂ (Corresponds τ) (inside w.faces.part.before) pre ∧
      List.Forall₂ (Corresponds τ) (inside w.faces.part.live) live ∧
      List.Forall₂ (Corresponds τ) (inside w.faces.part.after) post := by
  have rows := w.pair.ordinary
  rw [w.faces.part.same,inside_append,inside_append] at rows
  obtain ⟨pre,rest,eq,one,more⟩ := DisjointCoreCreate.Archive.partition rows
  obtain ⟨live,post,rfl,two,three⟩ := DisjointCoreCreate.Archive.partition more
  exact ⟨pre,live,post,eq,one,two,three⟩

def reverseCount : List (SiteBand S V H) → ℕ
  | [] => 0
  | .ordinary _ :: tail => reverseCount tail
  | .reversed .. :: tail => reverseCount tail + 1

theorem band_count (sites : Sites tab a b) :
    sites.bands.length = (inside sites).length + reverseCount sites.bands := by
  induction sites with
  | done => rfl
  | step cell tail ih =>
    cases cell <;> simp only [Sites.bands,Cell.band,inside,List.length_cons,reverseCount] <;> omega

private theorem cuts_length (sites : Sites tab a b) : sites.bands.length = sites.cuts.length := by
  induction sites with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

/-- Guard selection alone bounds the number of bands. Marker spacing is
only needed for bounding the number of columns in the opposite lane. -/
theorem Guarded.size (w : Guarded τ S V T H L ss us v l r own) :
    1 ≤ w.faces.part.live.bands.length ∧ w.faces.part.live.bands.length ≤ 24 := by
  have gp : GeneralPosition (V ∪ S : Finset Point) := by rw [Finset.union_comm];exact w.facts.oldGP
  constructor
  · have strict := w.faces.left.trans w.faces.right
    suffices ∀ {i j : SiteEnd S V H} (cells : Sites (storedRows (UpperChain S) rfl) i j),
        i.point.1 < j.point.1 → 1 ≤ cells.bands.length from this _ strict
    intro i j cells lt
    cases cells with
    | done => exact (lt_irrefl _ lt).elim
    | step => exact Nat.succ_pos _
  rw [cuts_length]
  exact w.faces.part.live.twenty_four w.facts.valid w.facts.west w.facts.east
    _ _ w.faces.part.indexed w.faces.first.guardCase
    (w.faces.last.guardCase.imp_right fun h => neg_le_neg_iff.mp h)
    w.facts.cuts gp w.facts.oldDis.symm w.facts.separate w.pair.archive.apart

theorem Guarded.physical_size (w : Guarded τ S V T H L ss us v l r own) :
    ∃ pre live post, ss = pre ++ (live ++ post) ∧
      List.Forall₂ (Corresponds τ) (inside w.faces.part.live) live ∧
      live.length + reverseCount w.faces.part.live.bands ≤ 24 := by
  obtain ⟨pre,live,post,eq,_,rows,_⟩ := w.live_rows
  exact ⟨pre,live,post,eq,rows,by rw [← rows.length_eq,← band_count];exact w.size.2⟩

theorem opened_count {sites : Sites tab a b} {rel : SiteBand S V H → SiteData → Prop}
    (physical : List.Forall₂ (Corresponds τ) (inside sites) ss)
    (aligned : List.Forall₂ rel sites.bands us) :
    us.length = ss.length + reverseCount sites.bands := by
  rw [← aligned.length_eq,← physical.length_eq,band_count]

/-- Once the physical cells are open, their geometric payload alignment
alone determines the historical input. -/
theorem opened_history {sites : Sites tab a b} {h : Heap} {lane : List Loc}
    (rows : sites.bands.Forall₂ (fun band z => OpenBand τ T band z ∧
      OpeningStops h lane T band z) ss)
    (opened : ∀ z ∈ ss, z.closed = false) :
    OpeningHistory τ sites ss := by
  induction sites generalizing ss with
  | done =>
    rw [Sites.bands] at rows
    cases rows
    rfl
  | step cell tail ih =>
    rw [Sites.bands] at rows
    cases rows with
    | cons hd rest =>
      have next := ih rest (fun z m => opened z (.tail _ m))
      cases cell with
      | reverse => exact next
      | forward p q arc =>
        exact ⟨arc.valid.1.points.trans hd.1.1.symm,
          fun h => False.elim (Bool.false_ne_true ((opened _ List.mem_cons_self).symm.trans h)),next⟩

end DCH.Unified.Merger.DisjointCoreWindow.History
