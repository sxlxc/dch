module

public import DCH.Merger.ReestablishOuterCredit
public import DCH.Merger.MixedSlab
import Mathlib.Tactic

/-! Cost the full special-join branch against the old archive, the packet,
and the two sets of input credits. The old selected and equality families
are extracted from the records that supply the two splitter handles. -/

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

def Opposite.selections {bs : List (SiteBand S V G)} (s : Opposite (K:=K) tab bs) : Finset C :=
  s.ends.biUnion fun e => e.names.toFinset

def Opposite.crossings {bs : List (SiteBand S V G)} (s : Opposite (K:=K) tab bs) : Finset Rev :=
  s.ends.biUnion fun e => match e with | .equality c => {c} | .selected _ => ∅

namespace Historical

theorem Sites.paid_join_at {a b p q : Old} {sites : Sites table a b} (part : sites.Local p q)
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
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {x y : ℝ}
    (placed : SiteBand.reversed (.cut x) (.cut y)∈F) (newTable : CandidateTable T) :
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j))
      (i' j' : New) (log : JoinedLog newTable i' j'),
      e.point.1=x ∧ f.point.1=y ∧ e.point.1∈Ioo l.1 v.old.1 ∧ f.point.1∈Ioo v.old.1 r.1 ∧ i'.origin=i.origin ∧ j'.origin=j.origin ∧
      i∈prior.selections ∧ j∈prior.selections ∧ e∈prior.crossings ∧ f∈prior.crossings ∧
      JoinedFrom L R v log ∧
      ∀ (forwardNew reverseNew : Finset Point) (csp : ℕ), log.ready.origins⊆reverseNew → 37≤csp →
      let sel := PhaseEvent.selections log.events
      OpenBoundary.windowReads L+OpenBoundary.windowReads R+log.work+log.ready.energy+
        (log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
        L.cell.energy+R.cell.energy+(10+csp)*v.fresh.length+405+
        2*intervalWeight S (phaseDrop S V T sites.selected forwardNew csp) p.point.1 q.point.1+
        ∑ z∈sel∩V, ((phase V S (prior.selections.image PointCertificate.origin) z).credit csp-(phase T S reverseNew z).credit csp) := by
  obtain ⟨e,f,i,j,L,R,i',j',log,ex,fy,el,fr,im,jm,em,fm,ii,jj,ran,work⟩ :=
    sites.consume_join prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean placed newTable
  have iq : i∈prior.selections := Finset.mem_biUnion.mpr ⟨_,im,by simp [SiteEnd.names]⟩
  have jq : j∈prior.selections := Finset.mem_biUnion.mpr ⟨_,jm,by simp [SiteEnd.names]⟩
  have xe : e∈prior.crossings := Finset.mem_biUnion.mpr ⟨_,em,Finset.mem_singleton_self _⟩
  have xf : f∈prior.crossings := Finset.mem_biUnion.mpr ⟨_,fm,Finset.mem_singleton_self _⟩
  refine ⟨e,f,i,j,L,R,i',j',log,ex,fy,el,fr,ii,jj,iq,jq,xe,xf,ran,?_⟩
  intro fn rn csp keep large
  have former : GeneralPosition (V∪S : Finset Point) := Finset.union_comm S V ▸ oldGP
  have current : GeneralPosition (T∪S : Finset Point) := Finset.union_comm S T ▸ gp
  have revCuts (k : Shortcut) (m : k∈K) := (oldCuts k m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have model := model_between current dis.symm revCuts i'.rays.vertex.1 j'.rays.vertex.1 (selected_span i') (selected_span j')
  have reserve := log.selection_bank edit left right L R el fr ii jj model prior.selections iq jq revApart rn keep csp
  have ends := clean.ends _ placed
  have sameL := ex.trans (ends.1 rfl)
  have sameR := fy.trans (ends.2 rfl)
  have width : x<y := (clean.tiling.restrictions _ placed).2.2.1
  have lx : x=p.point.1 := ends.1 rfl
  have ry : y=q.point.1 := ends.2 rfl
  have order : p.point.1≤q.point.1 := lx ▸ ry ▸ width.le
  have lm := model_between former oldDis.symm oldCuts i.rays.vertex.1 e.inner (selected_span i) (sameL ▸ (domains p.point.1 ⟨le_rfl,order⟩).1)
  have rm := model_between former oldDis.symm oldCuts f.inner j.rays.vertex.1 (sameR ▸ (domains q.point.1 ⟨order,le_rfl⟩).1) (selected_span j)
  have outer := joined_columns L R lm rm former oldDis.symm formerCuts oldCuts iq jq xe xf revApart revSpaced
    (show i.origin.1 ≤ i'.right.1 by rw [←ii]; exact i'.origin_mem.2) (show j'.left.1 ≤ j.origin.1 by rw [←jj]; exact j'.origin_mem.1) (ex.trans_lt (width.trans_eq fy.symm))
  rw [ex,fy] at outer
  have slab := part.live.cut_columns edit left right (Sites.choice_wings part left right lp rq) prior.selections _ revSpaced revApart marks belongs oldGP oldDis formerCuts oldCuts gp dis shrunk domains clean placed sites.selected fn csp
  have len := (Sites.choice_size part edit left right lp rq former oldDis.symm formerCuts shrunk owners owned separate apart spacing).1
  have less := Nat.mul_le_mul_right (PhaseEvent.selections log.events).card large
  dsimp only at reserve work ⊢
  rw [Nat.add_mul]
  omega

theorem Sites.paid_join {a b p q : Old} {sites : Sites table a b} (part : sites.Local p q)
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
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {x y : ℝ}
    (placed : SiteBand.reversed (.cut x) (.cut y)∈F) (newTable : CandidateTable T) :
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j))
      (i' j' : New) (log : JoinedLog newTable i' j'),
      e.point.1=x ∧ f.point.1=y ∧ i'.origin=i.origin ∧ j'.origin=j.origin ∧
      i∈prior.selections ∧ j∈prior.selections ∧ e∈prior.crossings ∧ f∈prior.crossings ∧
      ∀ (forwardNew reverseNew : Finset Point) (csp : ℕ), log.ready.origins⊆reverseNew → 37≤csp →
      let sel := PhaseEvent.selections log.events
      OpenBoundary.windowReads L+OpenBoundary.windowReads R+log.work+log.ready.energy+
        (log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
        L.cell.energy+R.cell.energy+(10+csp)*v.fresh.length+405+
        2*intervalWeight S (phaseDrop S V T sites.selected forwardNew csp) p.point.1 q.point.1+
        ∑ z∈sel∩V, ((phase V S (prior.selections.image PointCertificate.origin) z).credit csp-(phase T S reverseNew z).credit csp) := by
  obtain ⟨e,f,i,j,L,R,a,b,log,ex,fy,_,_,si,sj,im,jm,em,fm,_,paid⟩ := Sites.paid_join_at part prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains owners owned separate apart spacing revApart revSpaced marks belongs clean placed newTable
  exact ⟨e,f,i,j,L,R,a,b,log,ex,fy,si,sj,im,jm,em,fm,paid⟩

end Historical
end DCH.Merger
