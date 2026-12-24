module

public import DCH.Merger.ReestablishHybrid
import Mathlib.Tactic

/-! The double-cut branch of the replacement calls the special join and
then ordinary payload refinement on its exact child descriptors. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "Rev" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "U" => discretize T G
local notation "D" => discretize S K

theorem Sites.repair_join_stored {a b p q : Old} (sites : Sites table a b)
    (prior : Opposite (K:=K) tab sites.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {x y : ℝ}
    (placed : SiteBand.reversed (.cut x) (.cut y)∈F) (newTable : CandidateTable T) :
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j)),
      e.point.1=x ∧ f.point.1=y ∧ ∀ (low : OpenBoundary L) (high : OpenBoundary R),
      ∃ (i' j' : New) (d : SiteInput T), i'.origin=i.origin ∧ j'.origin=j.origin ∧
        ∀ (full : OracleArray.Slice (SiteInput T)), SliceRows i'.origin j'.origin full →
          CandidateFrame newTable i'.origin j'.origin full → JoinedRepair (p:=i') (q:=j') (read:=chainRecord T d)
            low high (v.fresh.map Prod.fst) newTable full := by
  obtain ⟨e,f,i,j,L,R,ex,fy,handle⟩ := sites.join_fringe_stored prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean placed
  refine ⟨e,f,i,j,L,R,ex,fy,?_⟩
  intro low high
  obtain ⟨i',j',d,added,calls,hi,hj,keys,run,_,_⟩ := handle low high
  have revCuts (h : Shortcut) (m : h∈K) := (oldCuts h m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have model := model_between (Finset.union_comm S T ▸ gp) dis.symm revCuts i'.rays.vertex.1 j'.rays.vertex.1 (selected_span i') (selected_span j')
  refine ⟨i',j',d,hi,hj,?_⟩
  intro full rows frame
  exact run.joined_arms low high _ model newTable full rows frame keys (keys ▸ siteKeys_rows d _ _)

theorem Sites.repair_join {a b p q : Old} (sites : Sites table a b)
    {w : EdgeWindows V D} {arr last : ColumnArray (UpperChain V)}
    {out : List (List (CertifiedPiece S V G K))} {k : ℕ} (prior : StoredSecond w tab arr sites.bands last out k)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {x y : ℝ}
    (placed : SiteBand.reversed (.cut x) (.cut y)∈F) (newTable : CandidateTable T) :
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j)),
      e.point.1=x ∧ f.point.1=y ∧ ∀ (low : OpenBoundary L) (high : OpenBoundary R),
      ∃ (i' j' : New) (d : SiteInput T), i'.origin=i.origin ∧ j'.origin=j.origin ∧
        ∀ (full : OracleArray.Slice (SiteInput T)), SliceRows i'.origin j'.origin full →
          CandidateFrame newTable i'.origin j'.origin full → JoinedRepair (p:=i') (q:=j') (read:=chainRecord T d)
            low high (v.fresh.map Prod.fst) newTable full := by
  exact sites.repair_join_stored prior.opposite.some edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean placed newTable

end DCH.Merger.Historical
