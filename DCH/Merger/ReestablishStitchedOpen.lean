module

public import DCH.Merger.ReestablishStitched
public import DCH.Merger.ReestablishPaidOpen
import Mathlib.Tactic

/-! A single open streak joins one resumed old margin and one measured
extension. The shield separates their newly selected vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex OracleArray
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {tab : CandidateTable V} {rows : CandidateTable T}
local notation "C" => PointCertificate V S K
local notation "N" => PointCertificate T S K
local notation "Old" => SiteEnd V S K
local notation "New" => SiteEnd T S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T D

private theorem stitch_open {a b c : New} {Q : Finset C} (left : HeldSites rows a b) (right : HeldSites rows b c)
    (lhs rhs : List (PhaseEvent T S K)) (lkept : PhaseEvent.selections lhs⊆left.origins) (rkept : PhaseEvent.selections rhs⊆right.origins)
    (before : ∀ x∈PhaseEvent.selections lhs, x.1<b.point.1) (after : ∀ x∈PhaseEvent.selections rhs, b.point.1<x.1)
    (lwork rwork : ℕ) (lfee rfee : Finset Point → Finset Point → ℕ → ℕ)
    (lpaid : ∀ forward new csp, left.origins⊆new → 37≤csp → lwork+left.energy+(lhs.map (PhaseEvent.work W)).sum≤lfee forward new csp+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new (PhaseEvent.selections lhs) csp)
    (rpaid : ∀ forward new csp, right.origins⊆new → 37≤csp → rwork+right.energy+(rhs.map (PhaseEvent.work W)).sum≤rfee forward new csp+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new (PhaseEvent.selections rhs) csp) :
    ∃ out : StreakResult a c rows, out.ready=left.append right ∧
      out.work=lwork+rwork+((lhs++rhs).map (PhaseEvent.work W)).sum ∧
      ∀ forward new csp, out.ready.origins⊆new → 37≤csp → out.work+out.ready.energy≤lfee forward new csp+rfee forward new csp+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new out.selected csp := by
  let ready := left.append right
  have origins := left.append_origins right
  have ls : left.origins⊆ready.origins := origins ▸ Finset.subset_union_left
  have rs : right.origins⊆ready.origins := origins ▸ Finset.subset_union_right
  have dis : Disjoint (PhaseEvent.selections lhs) (PhaseEvent.selections rhs) := Finset.disjoint_left.mpr (fun {_} l r => (before _ l).asymm (after _ r))
  let out : StreakResult a c rows := ⟨ready,lwork+rwork+((lhs++rhs).map (PhaseEvent.work W)).sum,_,Finset.union_subset (lkept.trans ls) (rkept.trans rs)⟩
  refine ⟨out,rfl,rfl,?_⟩
  intro forward new csp keep large
  have first := lpaid forward new csp (ls.trans keep) large
  have last := rpaid forward new csp (rs.trans keep) large
  dsimp only [out,ready]
  rw [editedClaims_union _ _ _ _ _ dis,HeldSites.append_energy,List.map_append,List.sum_append]
  omega

theorem stitch_left_open {v : SpliceView} {a b : Old} {a' c : New} {p : N} {Q : Finset C} {full : Slice (SiteInput T)}
    (A : HeldSites tab a b) (margin : WingResult v false A a' (.selected p) rows Q) (shield : b.point=p.origin)
    (core : OpenLog rows (.selected p) c full) (model : RoofSite T S D K p.origin.1 c.point.1)
    (scan : ℕ) (fee : Finset Point → Finset Point → ℕ → ℕ)
    (paid : ∀ forward new csp, core.ready.origins⊆new → 37≤csp → scan+core.work+core.ready.energy+(core.events.map (PhaseEvent.work W)).sum≤fee forward new csp+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new (PhaseEvent.selections core.events) csp) :
    ∃ out : StreakResult a' c rows, out.ready=margin.ready.append core.ready ∧ A.origins⊆out.ready.origins ∧
      out.work=margin.work+(scan+core.work)+((margin.events++core.events).map (PhaseEvent.work W)).sum ∧
      ∀ forward new csp, out.ready.origins⊆new → 37≤csp → out.work+out.ready.energy≤A.energy+49+fee forward new csp+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new out.selected csp := by
  obtain ⟨out,eq,work,charge⟩ := stitch_open (Q:=Q) margin.ready core.ready margin.events core.events margin.kept core.kept
    (fun z m => (margin.inside z m).2.trans_eq (congrArg Prod.fst shield))
    (fun z m => (core.ordered.streak_origin core.ready model m).2.2.1) margin.work (scan+core.work) (fun _ _ _ => A.energy+49) fee (fun _ => margin.paid) paid
  exact ⟨out,eq,by rw [eq,HeldSites.append_origins]; exact margin.retained.trans Finset.subset_union_left,work,charge⟩

theorem stitch_right_open {v : SpliceView} {a b : Old} {c b' : New} {p : N} {Q : Finset C} {full : Slice (SiteInput T)}
    (A : HeldSites tab a b) (margin : WingResult v true A (.selected p) b' rows Q) (shield : a.point=p.origin)
    (core : OpenLog rows c (.selected p) full) (model : RoofSite T S D K c.point.1 p.origin.1)
    (scan : ℕ) (fee : Finset Point → Finset Point → ℕ → ℕ)
    (paid : ∀ forward new csp, core.ready.origins⊆new → 37≤csp → scan+core.work+core.ready.energy+(core.events.map (PhaseEvent.work W)).sum≤fee forward new csp+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new (PhaseEvent.selections core.events) csp) :
    ∃ out : StreakResult c b' rows, out.ready=core.ready.append margin.ready ∧ A.origins⊆out.ready.origins ∧
      out.work=(scan+core.work)+margin.work+((core.events++margin.events).map (PhaseEvent.work W)).sum ∧
      ∀ forward new csp, out.ready.origins⊆new → 37≤csp → out.work+out.ready.energy≤fee forward new csp+(A.energy+49)+editedClaims (S:=S) (V:=V) (T:=T) (Q.image PointCertificate.origin) new out.selected csp := by
  obtain ⟨out,eq,work,charge⟩ := stitch_open (Q:=Q) core.ready margin.ready core.events margin.events core.kept margin.kept
    (fun z m => (core.ordered.streak_origin core.ready model m).2.2.2)
    (fun z m => (congrArg Prod.fst shield).symm.trans_lt (margin.inside z m).1) (scan+core.work) margin.work fee (fun _ _ _ => A.energy+49) paid (fun _ => margin.paid)
  exact ⟨out,eq,by rw [eq,HeldSites.append_origins]; exact margin.retained.trans Finset.subset_union_right,work,charge⟩

end DCH.Merger.Historical
