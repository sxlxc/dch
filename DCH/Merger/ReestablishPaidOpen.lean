module

public import DCH.Merger.ReestablishOpenCredit
import Mathlib.Tactic

/-! Both single-open cases of Phase II, with the packet scan, saved
splitter, every ray search, outer columns and new selections accounted for. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "Rev" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "U" => discretize T G
local notation "D" => discretize S K

local notation "E" => EdgeEquality S T G
local notation "Cross" => EdgeEquality T S K

namespace Historical

theorem Sites.paid_open_at {a b p q : Old} {sites : Sites table a b} (part : sites.Local p q)
    (prior : Opposite (K:=K) tab sites.bands) {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (sites.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields sites.certs sites.equalities) (forwardZone S V G))
    (revApart : (prior.selections : Set C).PairwiseDisjoint PointCertificate.interval)
    (revSpaced : SpliceView.SpacedOn S K (fields prior.selections prior.crossings) (reverseZone S V G))
    (marks : Historical.ReverseMarks S V G (fields prior.selections prior.crossings))
    (belongs : ∀ z∈fields prior.selections prior.crossings, z∈MarkerGap.selectedMarkers prior.selections ∨ ∃ e : EdgeEquality S V G, e.point=z)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F)
    (d : Bool) (x : ℝ) (f : E) (placed : (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈F)
    (newTable : CandidateTable T) :
    ∃ (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (s : New) (c : Cross),
      old.point.1=x ∧ (if d then old.point.1∈Ioo v.old.1 r.1 else old.point.1∈Ioo l.1 v.old.1) ∧ c.point.1∈Ioo l.1 r.1 ∧ s.origin=shield.origin ∧ c.point=f.point ∧ shield∈prior.selections ∧ old∈prior.crossings ∧
      let prev := OpenAt.rows d saved
      let full := v.extensionSlice d newTable prev.first prev.past c.point.1
      ∃ log : OpenLog newTable (openStart d s c) (openStop d s c) full,
        ∀ (forwardNew reverseNew : Finset Point) (csp : ℕ), log.ready.origins⊆reverseNew → 37≤csp →
        let sel := PhaseEvent.selections log.events
        v.fresh.length+log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
          sliceCredit prev+(8+csp)*v.fresh.length+368+
          2*intervalWeight S (phaseDrop S V T sites.selected forwardNew csp) p.point.1 q.point.1+
          ∑ z∈sel∩V, ((phase V S (prior.selections.image PointCertificate.origin) z).credit csp-(phase T S reverseNew z).credit csp) := by
  obtain ⟨old,shield,saved,s,c,ex,ss,cf,sm,em,hit,arc,log,work⟩ := Sites.consume_open part prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean d x f placed newTable
  have sh : shield∈prior.selections := Finset.mem_biUnion.mpr ⟨_,sm,by simp [SiteEnd.names]⟩
  have oe : old∈prior.crossings := Finset.mem_biUnion.mpr ⟨_,em,Finset.mem_singleton_self _⟩
  refine ⟨old,shield,saved,s,c,ex,arc,cf ▸ hit,ss,cf,sh,oe,log,?_⟩
  intro fn rn csp keep large
  have former : GeneralPosition (V∪S : Finset Point) := Finset.union_comm S V ▸ oldGP
  have current : GeneralPosition (T∪S : Finset Point) := Finset.union_comm S T ▸ gp
  have revCuts (k : Shortcut) (m : k∈K) := (oldCuts k m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have own : InnerSpan (UpperChain S) c.point.1 := cf ▸ f.span_pair f ⟨le_rfl,le_rfl⟩
  have col : x∈Icc p.point.1 q.point.1 := by
    cases d
    · obtain ⟨_,lo,w,hi⟩ := clean.tiling.restrictions _ placed
      exact ⟨lo,w.le.trans hi⟩
    · obtain ⟨_,lo,w,hi⟩ := clean.tiling.restrictions _ placed
      exact ⟨lo.trans w.le,hi⟩
  have oldSpan := ex ▸ (domains x col).1
  have model : RoofSite T S D K (openStart d s c).point.1 (openStop d s c).point.1 := by
    cases d
    · exact model_between current dis.symm revCuts s.rays.vertex.1 c.inner (selected_span s) own
    · exact model_between current dis.symm revCuts c.inner s.rays.vertex.1 own (selected_span s)
  have oldModel : RoofSite V S D K (openStart d shield old).point.1 (openStop d shield old).point.1 := by
    cases d
    · exact model_between former oldDis.symm oldCuts shield.rays.vertex.1 old.inner (selected_span shield) oldSpan
    · exact model_between former oldDis.symm oldCuts old.inner shield.rays.vertex.1 oldSpan (selected_span shield)
  have reserve := open_selection_bank edit left right d old shield saved s c ss arc (cf ▸ hit) log model prior.selections sh revApart rn keep csp
  have outer := open_wing_columns d old shield saved s c ss oldModel former oldDis.symm formerCuts oldCuts prior.selections prior.crossings sh oe revApart revSpaced
  have slab {a b : ReverseEnd S T G} (m : SiteBand.reversed a b∈F) := part.live.fringe_columns edit left right (Sites.choice_wings part left right lp rq) prior.selections _ revSpaced revApart marks belongs oldGP oldDis formerCuts oldCuts gp dis shrunk domains clean m sites.selected fn csp
  have center : (if d then openColumns (UpperChain D) c.point.1 old.point.1 else openColumns (UpperChain D) old.point.1 c.point.1)≤50+5*part.live.cuts.length+intervalWeight S (phaseDrop S V T sites.selected fn csp) p.point.1 q.point.1 := by
    rw [ex,cf]
    cases d <;> exact slab placed
  have len := (Sites.choice_size part edit left right lp rq former oldDis.symm formerCuts shrunk owners owned separate apart spacing).1
  have less := Nat.mul_le_mul_right (PhaseEvent.selections log.events).card large
  dsimp only at reserve work ⊢
  rw [Nat.add_mul]
  omega

theorem Sites.paid_open {a b p q : Old} {sites : Sites table a b} (part : sites.Local p q)
    (prior : Opposite (K:=K) tab sites.bands) {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (sites.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields sites.certs sites.equalities) (forwardZone S V G))
    (revApart : (prior.selections : Set C).PairwiseDisjoint PointCertificate.interval)
    (revSpaced : SpliceView.SpacedOn S K (fields prior.selections prior.crossings) (reverseZone S V G))
    (marks : Historical.ReverseMarks S V G (fields prior.selections prior.crossings))
    (belongs : ∀ z∈fields prior.selections prior.crossings, z∈MarkerGap.selectedMarkers prior.selections ∨ ∃ e : EdgeEquality S V G, e.point=z)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F)
    (d : Bool) (x : ℝ) (f : E) (placed : (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈F)
    (newTable : CandidateTable T) :
    ∃ (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (s : New) (c : Cross),
      old.point.1=x ∧ s.origin=shield.origin ∧ c.point=f.point ∧ shield∈prior.selections ∧ old∈prior.crossings ∧
      let prev := OpenAt.rows d saved
      let full := v.extensionSlice d newTable prev.first prev.past c.point.1
      ∃ log : OpenLog newTable (openStart d s c) (openStop d s c) full,
        ∀ (forwardNew reverseNew : Finset Point) (csp : ℕ), log.ready.origins⊆reverseNew → 37≤csp →
        let sel := PhaseEvent.selections log.events
        v.fresh.length+log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
          sliceCredit prev+(8+csp)*v.fresh.length+368+
          2*intervalWeight S (phaseDrop S V T sites.selected forwardNew csp) p.point.1 q.point.1+
          ∑ z∈sel∩V, ((phase V S (prior.selections.image PointCertificate.origin) z).credit csp-(phase T S reverseNew z).credit csp) := by
  obtain ⟨old,shield,saved,s,c,ex,_,_,ss,cf,sh,oe,log,paid⟩ := Sites.paid_open_at part prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains owners owned separate apart spacing revApart revSpaced marks belongs clean d x f placed newTable
  exact ⟨old,shield,saved,s,c,ex,ss,cf,sh,oe,log,paid⟩

end Historical
end DCH.Merger
