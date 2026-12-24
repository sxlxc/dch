module
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Far
import Mathlib.Tactic

/-! A physical scan from an inverted boundary must meet the edited roof
strictly inside the archived interval or report exhaustion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Set OracleArray TreeSplitter Contact

variable {S V T U : Finset Point} {H K : Finset Shortcut} {back : Bool}
  {a b : InitialEnd S T U H} {e : EdgeEquality S T H} {F : List (SiteBand S T H)}


open Historical
variable {L : Finset Shortcut} {tab : CandidateTable S} {i j : SiteEnd S V H}
  {view : SpliceView} {hist : List (Bool × SiteData)} {z : SiteData} {τ : Params}

def Prior (S V : Finset Point) (a b : ℝ) :=
  ∀ x ∈ Ioo a b, (x,roof (UpperChain S) x) ∈ upperClosure V

theorem prior (sound : (Band.normal i j).Sound (discretize V H)) :
    Prior S V i.point.1 j.point.1 := by
  intro x inside
  obtain ⟨p,mp,lo⟩ := (closure_iff_roof.mp (endpoint_mem i)).1.1
  obtain ⟨q,mq,hi⟩ := (closure_iff_roof.mp (endpoint_mem j)).1.2
  have old : (x,roof (UpperChain S) x) ∈ upperClosure (discretize V H) :=
    closure_iff_roof.mpr ⟨⟨⟨p,mp,lo.trans inside.1.le⟩,q,mq,inside.2.le.trans hi⟩,
      sound.2 _ (Ioo_subset_Icc_self inside)⟩
  rw [discretize_exact] at old
  exact (mem_clippedRegion.mp old).1

theorem prior_site (sites : Sites tab i j)
    (aligned : sites.bands.Forall₂ (HistoricalRow τ view L) hist)
    (mem : z ∈ stream false hist) :
    ∃ l r : SiteEnd S V H, z.lo.matches τ false l ∧ z.hi.matches τ true r ∧
      Prior S V l.point.1 r.point.1 := by
  induction sites generalizing hist with
  | done => cases aligned; contradiction
  | @step a b d cell tail ih =>
    rw [Sites.bands] at aligned
    cases aligned with
    | @cons _ row _ rest head more =>
      obtain ⟨tag,v⟩ := row
      cases tag
      · rcases List.mem_cons.mp (show z ∈ v :: stream false rest from mem) with rfl|hit
        · cases cell with
          | reverse => exact head.elim
          | forward _ _ arc sound => exact ⟨a,b,head.1,head.2.1,prior sound⟩
        exact ih more hit
      exact ih more mem

open Launch (firstX lastX)
theorem strict_inside {p q : Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (sub : upperClosure T ⊆ upperClosure V) (lo : z.lo.matches τ false i)
    (hi : z.hi.matches τ true j) (old : Prior S V i.point.1 j.point.1)
    (range : axis (!back) e.point.1 ∈ Ioc (axis (!back) (if back then j.point.1 else i.point.1))
      (axis (!back) (if back then i.point.1 else j.point.1)))
    (above : Inward.Before (!back) S T (if back then j.point.1 else i.point.1) e.point.1)
    (edge : Adjacent (upperVertices T) p q) (on : e.point ∈ segment ℝ p q) :
    e.point.1 ∈ Ioo i.point.1 j.point.1 := by
  obtain ⟨l,r⟩ := outer_interior gp dis edge on
  have strict (x : ℝ) (hx : axis (!back) x ∈ Ioo (axis (!back) (if back then j.point.1 else i.point.1))
      (axis (!back) e.point.1)) : roof (UpperChain T) x < roof (UpperChain S) x := by
    have bad := above _ hx
    rw [Inward.reflected_roof,Inward.reflected_roof] at bad
    exact bad
  cases back
  · have width : i.point.1 < e.point.1 := range.1
    have far : e.point.1 ≤ j.point.1 := range.2
    refine ⟨width,far.lt_of_ne (fun eq => ?_)⟩
    obtain ⟨x,left,right⟩ := exists_between (max_lt width l)
    obtain ⟨start,low⟩ := max_lt_iff.mp left
    exact (strict x ⟨start,right⟩).not_ge
      (old_support gp dis sub edge on hi eq x ⟨low.le,(right.trans r).le⟩ _
        (old x ⟨start,right.trans_le far⟩) rfl)
  have width : e.point.1 < j.point.1 := neg_lt_neg_iff.mp range.1
  have far : i.point.1 ≤ e.point.1 := neg_le_neg_iff.mp range.2
  refine ⟨far.lt_of_ne (fun eq => ?_),width⟩
  obtain ⟨x,left,right⟩ := exists_between (lt_min width r)
  obtain ⟨start,high⟩ := lt_min_iff.mp right
  exact (strict x ⟨neg_lt_neg start,neg_lt_neg left⟩).not_ge
    (old_support gp dis sub edge on lo eq.symm x ⟨(l.trans left).le,high.le⟩ _
      (old x ⟨far.trans_lt left,start⟩) rfl)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {side flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u side flip p xs h f src out}
open Launch (oldInner oldOuter edited family End)

theorem contact_strict (mem : z ∈ stream false w.hist) :
    ∀ᶠ τ in levels, ∀ i j : End w τ, z.lo.matches τ false i → z.hi.matches τ true j →
    ∀ (back : Bool) (e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)) (s : State) (q : Exact.Query),
      axis (!back) e.point.1 ∈ Ioc (axis (!back) (if back then j.point.1 else i.point.1)) (axis (!back) (if back then i.point.1 else j.point.1)) →
      Inward.Before (!back) (oldInner w τ) (edited w τ) (if back then j.point.1 else i.point.1) e.point.1 →
      Contact.Result w.ext (!back) τ (w.data.lane (!side)) (w.data.lane side) (edited w τ) e s q →
      e.point.1 ∈ Ioo i.point.1 j.point.1 := by
  filter_upwards [w.ordered] with τ data
  obtain ⟨ctx,_,_,_,_,_,order,_⟩ := data
  obtain ⟨l,r,low,high,old⟩ := prior_site ctx.w.faces.part.live order.aligned mem
  intro i j lo hi back e s q range above res
  have sameL := Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis low lo
  have sameR := Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis high hi
  rw [sameL,sameR] at old
  exact strict_inside ctx.fr.gp ctx.fr.dis ctx.fr.shrink lo hi old range above res.facing res.along

end DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
