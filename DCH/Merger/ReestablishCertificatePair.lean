module

public import DCH.Merger.ReestablishPairPublication
public import DCH.Merger.ReestablishConsumedSelections
public import DCH.Merger.ReestablishEditedPotential
import Mathlib.Tactic

/-! Turn a measured two-phase execution with outward guards into two
complete, typed post-edit archives. Subtract only the reverse row credit
that was already counted in the recorded phase-II expenditure. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "D" => discretize S K
local notation "U" => discretize T G

theorem span_before (shrink : upperClosure T⊆upperClosure V) {x : ℝ} (h : InnerSpan (UpperChain T) x) : InnerSpan (UpperChain V) x := by
  obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := h
  obtain ⟨l,hl,le⟩ := (closure_iff_roof.mp (shrink (mem_upperChain.mp ha).1)).1.1
  obtain ⟨r,hr,ge⟩ := (closure_iff_roof.mp (shrink (mem_upperChain.mp hb).1)).1.2
  exact ⟨⟨l,hl,le.trans_lt ax⟩,r,hr,bx.trans_le ge⟩

theorem guard_distinct (p : Old) (z : Point) (vtx : z∈upperVertices V) (span : InnerSpan (UpperChain V) p.point.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) : p.point.1≠z.1 := by
  cases p with
  | equality e => exact opposite_avoids e vtx span gp dis cuts
  | selected c =>
    intro eq
    have a := upperVertices_subset _ c.rays.vertex
    have b := upperVertices_subset _ vtx
    have same := gp.columns (show c.origin∈(S∪V : Finset Point) from Finset.mem_union_left _ a)
      (show z∈(S∪V : Finset Point) from Finset.mem_union_right _ b) eq
    exact Finset.disjoint_left.mp dis a (same ▸ b)

def Sites.Local.Pair {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    (arr : ColumnArray (UpperChain U)) (revArr : ColumnArray (UpperChain T)) (tab : CandidateTable T) (K : Finset Shortcut) (csp limit : ℕ) (old : Finset Point := ∅) (countEdited : Bool := false) : Prop :=
    ∃ (start stop_ x y : New) (front : Sites table start x) (middle : Sites table x y) (back : Sites table y stop_)
      (reverse : Opposite (K:=K) tab (front.append (middle.append back)).bands)
      (u : Updated T U G p) (F : List (SiteBand S T G)) (first : Pass (sharpWindows S U) s.live u arr F) (z : Expenses) (log : List (PhaseEvent S T G)),
      start.point=a.point ∧ stop_.point=b.point ∧ (∀ u∈T, u∈old → u∈reverse.selections.image PointCertificate.origin) ∧ Account (sharpWindows S U) first z log ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 log ∧
      (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈F.flatMap SiteBand.handles,e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
      ∃ (out : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (look : ℕ)
        (second : StoredSecond (sharpWindows T (discretize S K)) tab revArr (SiteBand.fuse F) last out look) (effort : ℕ)
        (core : Opposite (K:=K) tab (SiteBand.fuse F)),
        CertifiedPiece.Tiles p.point.1 q.point.1 out.flatten ∧ SecondCosts (sharpWindows T (discretize S K)) second effort ∧ core.energy≤effort ∧
        let next := front.append (middle.append back)
        let view := arr.splitSites s.live.cuts
        view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
        z.rounds+z.visits+z.rayWork+look+(effort-core.energy)+SplitArray.potential last.keys.size+next.energy+reverse.energy+
        3*(∑ t∈S, (phase S T next.selected t).credit csp)+(if countEdited then ∑ t∈T, (phase T S (reverse.selections.image PointCertificate.origin) t).credit csp else 0)≤limit

/-- The previous reverse archive is an input to the execution, and the
result has this same representation for a future call. -/
theorem Sites.Repaired.certificate_pair_on {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    {arr : ColumnArray (UpperChain U)} {revArr : ColumnArray (UpperChain T)} {tab : CandidateTable T} {priorTab : CandidateTable V}
    {csp limit : ℕ} (run : Sites.Repaired s arr revArr tab K csp limit) (prior : Opposite (K:=K) priorTab all.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (shrunk : upperClosure T⊆upperClosure V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (low : p.toRight.1≤l.1) (high : r.1≤q.toLeft.1) (model : RoofSite S T U G a.point.1 b.point.1)
    (domain : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain T) x)
    (old : Finset Point) (subset : old⊆prior.selections.image PointCertificate.origin) (countEdited : Bool)
    (consumed : ∀ core : Opposite (K:=K) priorTab s.live.bands, ∀ c : PointCertificate V S K, .selected c∈core.ends → c.origin∈old → c.origin∉T) :
    s.Pair arr revArr tab K csp (limit+prior.energy+(if countEdited then (∑ t∈V, (phase V S old t).credit csp)+(csp+3)*v.fresh.length else 0)) old countEdited := by
  have ⟨oldL,oldR⟩ := s.stable_wings edit left right gp dis apart
  have stP := oldL low p s.before.last_record
  have stQ := oldR high q List.mem_cons_self
  let pp := retype edit shrunk p stP
  let qq := retype edit shrunk q stQ
  have width : p.point.1<q.point.1 := (owner_before false p).trans_lt (low.trans_lt ((edit.old_left_link left).2.2.1.trans
    ((edit.old_right_link right).2.2.1.trans_le (high.trans (neg_le_neg_iff.mp (owner_before true q))))))
  have pz := guard_distinct p l (edit.old_left_link left).1 (span_before shrunk (domain _ ⟨le_rfl,width.le⟩)) gp dis cuts
  have qz := guard_distinct q r (edit.old_right_link right).2.1 (span_before shrunk (domain _ ⟨width.le,le_rfl⟩)) gp dis cuts
  have before := lt_of_le_of_ne ((owner_before false p).trans low) pz
  have after := lt_of_le_of_ne (high.trans (neg_le_neg_iff.mp (owner_before true q))) qz.symm
  have localModel := model.restrict s.before.order s.after.order
  have boundsP := localModel.endpoint_height pp (by simp only [pp,retype_point]; exact ⟨le_rfl,width.le⟩)
  have boundsQ := localModel.endpoint_height qq (by simp only [qq,retype_point]; exact ⟨width.le,le_rfl⟩)
  simp only [pp,qq,retype_point] at boundsP boundsQ
  obtain ⟨u,F,first,z,es,x,y,middle,cost,log,exactEq,xp,yq,shape,energy,_,_,out,last,look,second,effort,tiles,_,paid,bound⟩ := run.restore localModel width ⟨boundsP,boundsQ⟩
  obtain ⟨core,stored⟩ := paid.store
  obtain ⟨head,mid,tail,_,reserve,records⟩ := s.cut_archive prior
  obtain ⟨start,stop_,front,back,repaired,first_,last_,_,_,_,_,_,_,_,total,sel,reverseBound,_,_,names⟩ := s.publish_framed edit left right shrunk (oldL low) (oldR high) before after model middle xp yq head tail (shape ▸ core)
  have survived (u : Point) (m : u∈T) (chosen : u∈old) : u∈repaired.selections.image PointCertificate.origin := by
    obtain ⟨c,hit,rfl⟩ := Finset.mem_image.mp (subset chosen)
    have owned := (prior.selection_iff c).mp hit
    rw [records] at owned
    rcases Finset.mem_union.mp owned with earlier|back
    · rcases Finset.mem_union.mp earlier with atHead|atMid
      · exact names ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((head.selection_iff c).mpr atHead))
      · exact (consumed mid c atMid chosen m).elim
    · exact names ▸ Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((tail.selection_iff c).mpr back)))
  have debit := settle_edited (S:=S) edit shrunk old (repaired.selections.image PointCertificate.origin) ∅ csp (fun u m found _ => survived u m found)
  have transfer {A B : List (SiteBand S T G)} (eq : A=B) (r : Opposite (K:=K) tab B) : (eq ▸ r : Opposite (K:=K) tab A).energy=r.energy := by subst B; rfl
  rw [transfer shape core] at reverseBound
  refine ⟨start,stop_,x,y,front,middle,back,repaired,u,F,first,z,es,first_,last_,survived,cost,log,exactEq,out,last,look,second,effort,core,tiles,paid,stored,?_⟩
  dsimp only at bound ⊢
  rw [sel]
  cases countEdited <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem Sites.Repaired.certificate_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    {arr : ColumnArray (UpperChain U)} {revArr : ColumnArray (UpperChain T)} {tab : CandidateTable T} {priorTab : CandidateTable V}
    {csp limit : ℕ} (run : Sites.Repaired s arr revArr tab K csp limit) (prior : Opposite (K:=K) priorTab all.bands)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (shrunk : upperClosure T⊆upperClosure V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (low : p.toRight.1≤l.1) (high : r.1≤q.toLeft.1) (model : RoofSite S T U G a.point.1 b.point.1)
    (domain : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain T) x) :
    s.Pair arr revArr tab K csp (limit+prior.energy) := by
  simpa using run.certificate_pair_on prior edit left right gp dis shrunk cuts apart low high model domain ∅ (Finset.empty_subset _) false (by simp)

end DCH.Merger.Historical
