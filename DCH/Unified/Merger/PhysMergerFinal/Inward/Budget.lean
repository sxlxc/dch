module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Credit
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Route
import Mathlib.Tactic

/-! Recover the quantitative bounds for an actual archived stationary site.
The descriptor rows fix the two columns even if the geometric witnesses vary. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

open Set Historical PhysMergerStep Filter MergerBands
open TieBookWrapper (Name)
open Launch (oldInner oldOuter edited family)

structure Budget (S V T : Finset Point) (east : Bool) (lo hi x z : ℝ) (packet payload : ℕ) :
    Prop where
  packet : (between east T x z).card ≤ packet
  payload : (between east S x z).card ≤ payload
  credit : ∀ old new csp, (between east S x z).card ≤
    intervalWeight S (phaseDrop S V T old new csp) lo hi

variable {V S T : Finset Point} {x z lo hi : ℝ} {n m : ℕ}

theorem Budget.bound (a : Budget S V T east lo hi x z n m) :
    count east S T x z ≤ m + n + 1 :=
  Nat.add_le_add_right (Nat.add_le_add a.payload a.packet) 1

theorem Budget.paid (a : Budget S V T east lo hi x z n m) (old new : Finset Point) (csp : ℕ) :
    count east S T x z ≤ intervalWeight S (phaseDrop S V T old new csp) lo hi + n + 1 :=
  Nat.add_le_add_right (Nat.add_le_add (a.credit old new csp) a.packet) 1

variable {H L : Finset Shortcut} {tab : CandidateTable S} {a d : SiteEnd S V H}
  {view : SpliceView} {hist : List (Bool × SiteData)} {site : SiteData}

private theorem sound_site (sites : Sites tab a d)
    (aligned : sites.bands.Forall₂ (HistoricalRow τ view L) hist)
    (mem : site ∈ stream false hist) :
    ∃ i j : SiteEnd S V H, site.lo.matches τ false i ∧ site.hi.matches τ true j ∧
      (Band.normal i j).Sound (discretize V H) ∧
      site.inner.map (Loc.eval τ) = closedPart (UpperChain S) i.point.1 j.point.1 := by
  induction sites generalizing hist with
  | done => cases aligned; contradiction
  | @step i j d cell tail ih =>
    rw [Sites.bands] at aligned
    cases aligned with
    | @cons _ row _ rest head more =>
      obtain ⟨tag,v⟩ := row
      cases tag
      · rcases List.mem_cons.mp (show site ∈ v :: stream false rest from mem) with rfl|hit
        · cases cell with
          | reverse => exact head.elim
          | forward _ _ arc sound =>
            exact ⟨i,j,head.1,head.2.1,sound,head.2.2⟩
        exact ih more hit
      exact ih more mem

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h : Heap} {src out : Memory}

theorem station_budget (w : Work root I J K G u b flip p xs h f src out)
    (mem : site ∈ stream false w.hist) :
    ∀ᶠ τ in levels, ∀ i j : Launch.End w τ,
      site.lo.matches τ false i → site.hi.matches τ true j →
      ∀ (back : Bool) (z : ℝ) (t : State),
        Outcome w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b)
          (oldInner w τ) (edited w τ) (family w τ)
          (if back then j.point.1 else i.point.1) (if back then i.point.1 else j.point.1) z t →
        Budget (oldInner w τ) (oldOuter w τ) (edited w τ) (!back) i.point.1 j.point.1
          (if back then j.point.1 else i.point.1) z xs.length site.inner.length := by
  filter_upwards [w.ordered] with τ data
  obtain ⟨e,_,_,_,_,_,order,_⟩ := data
  obtain ⟨l,r,low,high,sound,shape⟩ := sound_site e.w.faces.part.live order.aligned mem
  intro i j lo hi back z t result
  have sameL := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.oldGP e.fr.oldDis lo low
  have sameR := Cursor.same_column e.fr.oldGP e.fr.oldDis e.fr.oldGP e.fr.oldDis hi high
  have range : Covered (!back) l.point.1 r.point.1 (if back then j.point.1 else i.point.1) z := by
    rw [←sameL,←sameR]
    have hy := result.range.2
    cases back <;> exact covered hy
  have editedBound := edited_count sound e.fr.edit e.fr.left e.fr.right range result.above
  have len : e.view.fresh.length = xs.length := by rw [e.fresh];simp [packet]
  refine ⟨editedBound.trans len.le,payload_count shape range,?_⟩
  have fee := stationary_count sound e.fr.oldGP e.fr.oldDis range result.above
  rw [←sameL,←sameR] at fee
  exact fee

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
