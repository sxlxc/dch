module

public import DCH.Merger.GuardChoice
import Mathlib.Tactic

/-! Bound the actual old records and new clipped columns in every one of
the four ordinary combinations of outward and inward Phase-I guards. The
old selected archive determines all records. Spacing is used on an outward
wing only, where the archived roof signs put the edited hull above. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Prior" => discretize V G

theorem Sites.choice_wings {a b p q : End} {all : Sites table a b} (s : all.Local p q) {v : SpliceView} {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false all.certs all.equalities l.1 v.old.1 p) (rq : Choice true all.certs all.equalities r.1 v.old.1 q) :
    Wings v S V G p.point.1 q.point.1 := by
  intro x range off
  apply le_of_not_gt
  intro neg
  obtain ⟨e,f,em,fm,first,between,last,reverse⟩ := s.live.negative (Ioo_subset_Icc_self range) neg
  have mem (g : End) (node : g∈p::s.live.records) : g∈ends all.certs all.equalities :=
    (List.mem_cons.mp node).elim (fun eq => eq ▸ lp.record) (s.indexed g)
  rcases off with ⟨l',eq,lo⟩|⟨r',eq,hi⟩
  · have same : l=l' := Option.some.inj (left.symm.trans eq)
    subst l'
    cases lp with
    | outside near sign =>
      have bound : f.point.1≤l.1 := le_of_not_gt (fun lt => (reverse l.1 ⟨between.1.trans lo,lt⟩).not_ge sign)
      have ended : f.point.1≤p.toRight.1 := near.2.2 (.equality f) (mem _ fm) bound
      exact between.2.not_ge (ended.trans ((before_contact p e first).trans between.1.le))
    | inside g _ inside _ => exact lo.not_ge (inside.1.le.trans range.1.le)
  · have same : r=r' := Option.some.inj (right.symm.trans eq)
    subst r'
    cases rq with
    | outside near sign =>
      have bound : r.1≤e.point.1 := le_of_not_gt (fun lt => (reverse r.1 ⟨lt,hi.trans between.2⟩).not_ge sign)
      have ended := near.2.2 (.equality e) (mem _ em) (show key true (face true (.equality e)).1≤key true r.1 from neg_le_neg bound)
      exact between.1.not_ge (between.2.le.trans ((after_contact f q last).trans (neg_le_neg_iff.mp ended)))
    | inside g _ inside _ => exact hi.not_ge (range.2.le.trans (neg_lt_neg_iff.mp inside.1).le)

theorem Sites.choice_size {a b p q : End} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false all.certs all.equalities l.1 v.old.1 p) (rq : Choice true all.certs all.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (V∪S : Finset Point)) (oldDis : Disjoint V S) (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V))
    (shrunk : upperClosure T⊆upperClosure V) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G)) :
    s.live.cuts.length≤24 ∧ openColumns (UpperChain (discretize T G)) p.point.1 q.point.1≤6*v.fresh.length+50 := by
  have lo := (edit.old_left_link left).2.2.1
  have hi := (edit.old_right_link right).2.2.1
  have lp' : p.point.1<v.old.1 := lp.bound lo
  have rq' : v.old.1<q.point.1 := neg_lt_neg_iff.mp (rq.bound (neg_lt_neg hi))
  have wings := Sites.choice_wings s left right lp rq
  have lm := lp.marks apart
  have rm := rq.marks apart
  let F := fields all.certs all.equalities
  have smallL : SpliceView.markerCount F p.point.1 l.1≤3 := lm
  have smallR : SpliceView.markerCount F r.1 q.point.1≤3 := by
    simpa only [SpliceView.markerCount,key,↓reduceIte,mem_Ioo,neg_lt_neg_iff,and_comm] using rm
  obtain ⟨⟨u,mu,ule⟩,_⟩ := brackets lp.record
  obtain ⟨_,⟨w,mw,wle⟩⟩ := brackets rq.record
  have columns := SpliceView.extended_columns_on edit owners owned shrunk separate spacing (p:=p.point) (q:=q.point) left right
    (fun x hx => wings x ⟨hx.1,hx.2.trans (lo.trans rq')⟩ (.inl ⟨l,left,hx.2⟩))
    (fun x hx => wings x ⟨(lp'.trans hi).trans hx.1,hx.2⟩ (.inr ⟨r,right,hx.1⟩))
    ⟨u,mu,ule⟩ ⟨w,mw,(lo.trans rq').le.trans wle⟩ ⟨u,mu,ule.trans (lp'.trans hi).le⟩ ⟨w,mw,wle⟩
  have total := s.live.twenty_four edit left right all.certs all.equalities s.indexed lp.guardCase
    (rq.guardCase.imp_right (fun h => neg_le_neg_iff.mp h)) cuts oldGP oldDis separate apart
  change _≤6*(v.fresh.length+2)+8+5*(SpliceView.markerCount F p.point.1 l.1+SpliceView.markerCount F r.1 q.point.1) at columns
  exact ⟨total,by omega⟩

end DCH.Merger.Historical
