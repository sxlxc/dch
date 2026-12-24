module

public import DCH.Merger.ReestablishBoundaries
import Mathlib.Tactic

/-! The double-cut result from Phase I joins the two recovered open
boundary splitters. Their selected records, geometric signs and
working domains are all derived from the previous two-phase archive. -/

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

theorem Sites.join_fringe_at_edges {a b p q : Old} (sites : Sites table a b)
    (prior : Opposite (K:=K) tab sites.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {x y : ℝ}
    (placed : SiteBand.reversed (.cut x) (.cut y)∈F) :
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j)),
      e.point.1=x ∧ f.point.1=y ∧ e.point.1∈Ioo l.1 v.old.1 ∧ f.point.1∈Ioo v.old.1 r.1 ∧ .selected i∈prior.ends ∧ .selected j∈prior.ends ∧ .equality e∈prior.ends ∧ .equality f∈prior.ends ∧ ∀ (low : OpenBoundary L) (high : OpenBoundary R),
      ∃ (i' j' : New) (d : SiteInput T) (added : List New) (calls : ℕ),
        i'.origin=i.origin ∧ j'.origin=j.origin ∧
        let fresh := v.fresh.map Prod.fst
        let xs := low.block.items++fresh++high.block.items
        xs=siteKeys T i'.origin j'.origin ∧
        Refines (chainRecord T d) i' j' xs (TreeSplitter.join low.block high.block fresh) added calls ∧
        calls=2*added.length+1 ∧ (i'::(added++[j'])).IsChain (fun u v => u.right.1<v.left.1 ∧ Nonempty (TangentGap u v)) := by
  have newCuts (h : Shortcut) (m : h∈G) := (formerCuts h m).shrink (Subset.rfl : upperClosure S⊆_) shrunk
  have revCuts (h : Shortcut) (m : h∈K) := (oldCuts h m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have forward := RoofSite.on_domains gp dis newCuts domains
  obtain ⟨sound,_,_,_⟩ := clean.tiling.restrictions _ placed
  have low : x=p.point.1 := (clean.ends _ placed).1 rfl
  have high : y=q.point.1 := (clean.ends _ placed).2 rfl
  obtain ⟨e,u,i,sameP,first,arcL,im,um,⟨L⟩⟩ := sites.fringe_named prior edit left right false l rfl ld lp (low ▸ sound.1) oldGP oldDis formerCuts oldCuts
  obtain ⟨f,w,j,sameQ,second,arcR,jm,wm,⟨R⟩⟩ := sites.fringe_named prior edit left right true r rfl rd rq (high ▸ sound.2.1) oldGP oldDis formerCuts oldCuts
  subst p q
  change x=e.point.1 at low
  change y=f.point.1 at high
  subst x y
  have before : i.origin.1<u.point.1 := L.valid.2.1.1
  have after : w.point.1<j.origin.1 := R.valid.2.1.1
  have a : e.point.1∈Ioo l.1 v.old.1 := arcL
  have b : f.point.1∈Ioo v.old.1 r.1 := ⟨neg_lt_neg_iff.mp arcR.2,neg_lt_neg_iff.mp arcR.1⟩
  have iv := retained_vertex edit i.rays.vertex (fun eq => ((first ▸ before).trans a.2).ne (congrArg Prod.fst eq))
  have jv := retained_vertex edit j.rays.vertex (fun eq => (b.1.trans (second ▸ after)).ne (congrArg Prod.fst eq.symm))
  have old := model_between (Finset.union_comm S V ▸ oldGP) oldDis.symm oldCuts i.rays.vertex.1 j.rays.vertex.1 (selected_span i) (selected_span j)
  have later := model_between (Finset.union_comm S T ▸ gp) dis.symm revCuts iv.1 jv.1 (selected_span i) (selected_span j)
  refine ⟨u,w,i,j,L,R,congrArg Prod.fst first,congrArg Prod.fst second,first ▸ a,second ▸ b,im,jm,um,wm,?_⟩
  intro lo hi
  exact joined_boundaries edit left right i j u w L R lo hi (first ▸ a) (second ▸ b) old later (first ▸ second ▸ forward)
    newCuts revCuts shrunk (first ▸ second ▸ sound)

theorem Sites.join_fringe_stored {a b p q : Old} (sites : Sites table a b)
    (prior : Opposite (K:=K) tab sites.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    (lp : Choice false sites.certs sites.equalities l.1 v.old.1 p) (rq : Choice true sites.certs sites.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {x y : ℝ}
    (placed : SiteBand.reversed (.cut x) (.cut y)∈F) :
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j)),
      e.point.1=x ∧ f.point.1=y ∧ ∀ (low : OpenBoundary L) (high : OpenBoundary R),
      ∃ (i' j' : New) (d : SiteInput T) (added : List New) (calls : ℕ),
        i'.origin=i.origin ∧ j'.origin=j.origin ∧
        let fresh := v.fresh.map Prod.fst
        let xs := low.block.items++fresh++high.block.items
        xs=siteKeys T i'.origin j'.origin ∧
        Refines (chainRecord T d) i' j' xs (TreeSplitter.join low.block high.block fresh) added calls ∧
        calls=2*added.length+1 ∧ (i'::(added++[j'])).IsChain (fun u v => u.right.1<v.left.1 ∧ Nonempty (TangentGap u v)) := by
  obtain ⟨e,f,i,j,L,R,ex,fy,_,_,_,_,_,_,run⟩ := sites.join_fringe_at_edges prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean placed
  exact ⟨e,f,i,j,L,R,ex,fy,run⟩

theorem Sites.join_fringe {a b p q : Old} (sites : Sites table a b)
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
    (placed : SiteBand.reversed (.cut x) (.cut y)∈F) :
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j)),
      e.point.1=x ∧ f.point.1=y ∧ ∀ (low : OpenBoundary L) (high : OpenBoundary R),
      ∃ (i' j' : New) (d : SiteInput T) (added : List New) (calls : ℕ),
        i'.origin=i.origin ∧ j'.origin=j.origin ∧
        let fresh := v.fresh.map Prod.fst
        let xs := low.block.items++fresh++high.block.items
        xs=siteKeys T i'.origin j'.origin ∧
        Refines (chainRecord T d) i' j' xs (TreeSplitter.join low.block high.block fresh) added calls ∧
        calls=2*added.length+1 ∧ (i'::(added++[j'])).IsChain (fun u v => u.right.1<v.left.1 ∧ Nonempty (TangentGap u v)) := by
  exact sites.join_fringe_stored prior.opposite.some edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean placed

end DCH.Merger.Historical
