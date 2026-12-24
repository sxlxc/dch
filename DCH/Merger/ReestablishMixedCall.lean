module

public import DCH.Merger.ReestablishEnclosed
import Mathlib.Tactic

/-! Global forward archive publication for all four guard signs. Both
inward cases recover their old adjacent negative band, including the
case where the two new open fragments join. Retagged wings keep their
old search state and the potential is computed on the published state. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

def Sites.Local.Published {a b p q : Old} {all : Sites table a b} (s : all.Local p q) {v : SpliceView}
    (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V) (arr : ColumnArray (UpperChain U))
    (revArr : ColumnArray (UpperChain T)) (tab : CandidateTable T) (K : Finset Shortcut) (csp limit : ℕ) : Prop :=
    ∃ (w : Expanded s) (low : StableEnd v w.low) (high : StableEnd v w.high)
      (start stop_ x y : New) (front : Sites table start x) (middle : Sites table x y) (back : Sites table y stop_)
      (u : Updated T U G p) (ue : Updated T U G q) (F : List (SiteBand S T G)) (first : Pass (sharpWindows S U) s.live u arr F)
      (z : Expenses) (log : List (PhaseEvent S T G)),
      start.point=a.point ∧ stop_.point=b.point ∧ front.cuts=w.front.cuts ∧ back.cuts=w.back.cuts ∧
      x.point.1=w.low.point.1 ∧ y.point.1=w.high.point.1 ∧
      middle.bands=SiteBand.fuse (w.left.bands (Retagged edit shrunk w.low low) u++F++w.right.bands ue (Retagged edit shrunk w.high high)) ∧
      middle.energy=z.saved ∧ middle.selected=siteOrigins F ∧ Terminal (sharpWindows S U) first ue ∧
      SiteBand.Tiling U p.point.1 q.point.1 F ∧ Account (sharpWindows S U) first z log ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 log ∧
      (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈F.flatMap SiteBand.handles,e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
      PhaseEvent.selections log⊆middle.selected ∧ (∀ z∈s.live.selected, z∈interior (upperClosure T) → z∈middle.selected) ∧
      let fused := SiteBand.fuse F
      let core := fused.filter (fun b => !b.fringe)
      (fused.filter SiteBand.fringe).length≤2 ∧
      ∃ (out : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (look : ℕ)
        (second : StoredSecond (sharpWindows T (discretize S K)) tab revArr core last out look) (work : ℕ),
        core.Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) out ∧ SecondCosts (sharpWindows T (discretize S K)) second work ∧
        let next := front.append (middle.append back)
        let view := arr.splitSites s.live.cuts
        view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
          z.rounds+next.energy+z.visits+z.rayWork+look+work+SplitArray.potential last.keys.size+
          3*(∑ z∈S, (phase S T next.selected z).credit csp)≤limit

theorem Sites.Repaired.publish_mixed {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    {arr : ColumnArray (UpperChain U)} {revArr : ColumnArray (UpperChain T)} {tab : CandidateTable T}
    {csp limit : ℕ} (run : Sites.Repaired s arr revArr tab K csp limit)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (shrunk : upperClosure T⊆upperClosure V)
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (ld : a.point.1≤l.1) (rd : r.1≤b.point.1) (lp : Choice false all.certs all.equalities l.1 v.old.1 p)
    (rq : Choice true all.certs all.equalities r.1 v.old.1 q) (model : RoofSite S T U G a.point.1 b.point.1) :
    s.Published edit shrunk arr revArr tab K csp limit := by
  obtain ⟨w,low,high⟩ := s.expand ld rd lp rq
  obtain ⟨before,after_⟩ := w.localPart.stable_wings edit left right gp dis apart
  have keepP := before low w.low w.front.last_record
  have keepQ := after_ high w.high List.mem_cons_self
  have width := (lp.bound (edit.old_left_link left).2.2.1).trans (neg_lt_neg_iff.mp (rq.bound (neg_lt_neg (edit.old_right_link right).2.2.1)))
  obtain ⟨u,F,first,z,es,_,tile,cost,log,saved,eqs,marks,keep,fringes,_,out,last,look,second,effort,covers,paid,bound⟩ := run
  obtain ⟨ue,term,x,y,inner,xcol,ycol,bank,sel,shape⟩ := w.enclose edit shrunk keepP keepQ width
    (model.restrict w.front.order w.back.order) first tile saved
  obtain ⟨start,stop_,front,back,a',b',pre,post,energy,newMarked⟩ := w.localPart.publish edit shrunk (before low) (after_ high) model inner xcol ycol
  refine ⟨w,keepP,keepQ,start,stop_,x,y,front,inner,back,u,ue,F,first,z,es,a',b',pre,post,xcol,ycol,shape,bank,sel,term,tile,cost,log,eqs,sel ▸ marks,
    sel ▸ keep,fringes,out,last,look,second,effort,covers,paid,?_⟩
  dsimp only at bound ⊢
  rw [energy,newMarked,w.selected,bank,sel,w.energies.1,w.energies.2]
  omega

end DCH.Merger.Historical
