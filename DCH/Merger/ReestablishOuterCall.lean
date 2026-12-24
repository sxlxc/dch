module

public import DCH.Merger.ReestablishPatch
import Mathlib.Tactic

/-! An outside/outside call returns its entire forward archive, the full
local reverse archive, and the same global energy used by the next call.
The outside records are reused by the logical framing proof. -/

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

theorem Sites.Repaired.publish_outer {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    {arr : ColumnArray (UpperChain U)} {revArr : ColumnArray (UpperChain T)} {tab : CandidateTable T}
    {csp limit : ℕ} (run : Sites.Repaired s arr revArr tab K csp limit)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (shrunk : upperClosure T⊆upperClosure V)
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (low : p.toRight.1≤l.1) (high : r.1≤q.toLeft.1)
    (model : RoofSite S T U G a.point.1 b.point.1) :
    ∃ (start stop_ x y : New) (front : Sites table start x) (middle : Sites table x y) (back : Sites table y stop_)
      (u : Updated T U G p) (F : List (SiteBand S T G)) (first : Pass (sharpWindows S U) s.live u arr F)
      (z : Expenses) (log : List (PhaseEvent S T G)),
      start.point=a.point ∧ stop_.point=b.point ∧ front.cuts=s.before.cuts ∧ back.cuts=s.after.cuts ∧
      x.point.1=p.point.1 ∧ y.point.1=q.point.1 ∧ middle.bands=SiteBand.fuse F ∧ middle.energy=z.saved ∧
      Account (sharpWindows S U) first z log ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 log ∧
      (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈F.flatMap SiteBand.handles,e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
      ∃ (out : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (look : ℕ)
        (second : StoredSecond (sharpWindows T D) tab revArr middle.bands last out look) (work : ℕ),
        CertifiedPiece.Tiles p.point.1 q.point.1 out.flatten ∧ (∀ ps∈out.flatten, Nonempty (ps.Archived table tab)) ∧
        SecondCosts (sharpWindows T D) second work ∧
        let next := front.append (middle.append back)
        let view := arr.splitSites s.live.cuts
        view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
          z.rounds+next.energy+z.visits+z.rayWork+look+work+SplitArray.potential last.keys.size+
          3*(∑ z∈S, (phase S T next.selected z).credit csp)≤limit := by
  obtain ⟨front,back⟩ := s.stable_wings edit left right gp dis apart
  have stableP := front low p s.before.last_record
  have stableQ := back high q List.mem_cons_self
  let wp := retype edit shrunk p stableP
  let wq := retype edit shrunk q stableQ
  have width : p.point.1<q.point.1 := (owner_before false p).trans_lt (low.trans_lt ((edit.old_left_link left).2.2.1.trans
    ((edit.old_right_link right).2.2.1.trans_le (high.trans (neg_le_neg_iff.mp (owner_before true q))))))
  have localModel := model.restrict s.before.order s.after.order
  have safeP := localModel.endpoint_height wp (by simp only [wp,retype_point]; exact ⟨le_rfl,width.le⟩)
  have safeQ := localModel.endpoint_height wq (by simp only [wq,retype_point]; exact ⟨width.le,le_rfl⟩)
  simp only [wp,wq,retype_point] at safeP safeQ
  obtain ⟨u,F,first,z,es,x,y,middle,cost,log,eqs,begins,ends,bands,energy,_,_,out,last,look,second,steps,tiles,cells,paid,bound⟩ :=
    run.restore localModel width ⟨safeP,safeQ⟩
  obtain ⟨start,stop_,head,tail,low_,high_,pre,post,bank,sel⟩ := s.publish edit shrunk (front low) (back high) model middle begins ends
  have rebuilt {A B : List (SiteBand S T G)} (same : A=B) (s' : StoredSecond (sharpWindows T D) tab revArr A last out look)
      (cost : SecondCosts (sharpWindows T D) s' steps) : ∃ s'' : StoredSecond (sharpWindows T D) tab revArr B last out look, SecondCosts (sharpWindows T D) s'' steps := by
    subst B; exact ⟨s',cost⟩
  obtain ⟨second,paid⟩ := rebuilt bands.symm second paid
  refine ⟨start,stop_,x,y,head,middle,tail,u,F,first,z,es,low_,high_,pre,post,begins,ends,bands,energy,cost,log,eqs,out,last,look,second,steps,tiles,cells,paid,?_⟩
  dsimp only at bound ⊢
  rw [bank,sel]
  omega

end DCH.Merger.Historical
