module

public import DCH.Merger.ReestablishJoinSlice
public import DCH.Merger.ReestablishStreakLog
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

/-- The joined splitter and slice are computed directly from the two old
descriptors and the incoming list. Neither endpoint calls a rank search. -/
def JoinedFrom {i j : C} {e f : Rev} {p q : New} {rows : CandidateTable T}
    (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j))
    (v : SpliceView) (log : JoinedLog rows p q) : Prop :=
  ∃ d, JoinTrace (SplitterJoin.join (OpenBoundary.window L).block.ends
    (OpenBoundary.window R).block.ends (v.fresh.map Prod.fst)) p q (chainRecord T d) rows
    (rows.joinSlice L.saved.rows.first (L.saved.rows.size+v.fresh.length+R.saved.rows.size))
    log.ready log.work log.events

theorem Sites.consume_join {a b p q : Old} (sites : Sites table a b)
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
    ∃ (e f : Rev) (i j : C) (L : Archived tab (.selected i) (.equality e)) (R : Archived tab (.equality f) (.selected j))
      (i' j' : New) (log : JoinedLog newTable i' j'),
      e.point.1=x ∧ f.point.1=y ∧ e.point.1∈Ioo l.1 v.old.1 ∧ f.point.1∈Ioo v.old.1 r.1 ∧ .selected i∈prior.ends ∧ .selected j∈prior.ends ∧ .equality e∈prior.ends ∧ .equality f∈prior.ends ∧ i'.origin=i.origin ∧ j'.origin=j.origin ∧
      JoinedFrom L R v log ∧
      let sel := PhaseEvent.selections log.events
      OpenBoundary.windowReads L+OpenBoundary.windowReads R+log.work+log.ready.energy+
        (log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
        L.cell.energy+R.cell.energy+10*v.fresh.length+17+37*sel.card+2*closedColumns (UpperChain D) i'.right.1 j'.left.1 := by
  obtain ⟨e,f,i,j,L,R,ex,fy,el,fr,im,jm,em,fm,repair⟩ := sites.join_fringe_at_edges prior edit left right ld rd lp rq oldGP oldDis gp dis formerCuts oldCuts shrunk domains clean placed
  let lo := OpenBoundary.window L
  let hi := OpenBoundary.window R
  obtain ⟨i',j',d,added,calls,ii,jj,keys,run,_,_⟩ := repair lo hi
  have revCuts (h : Shortcut) (m : h∈K) := (oldCuts h m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have model := model_between (Finset.union_comm S T ▸ gp) dis.symm revCuts i'.rays.vertex.1 j'.rays.vertex.1 (selected_span i') (selected_span j')
  have width : x<y := (clean.tiling.restrictions _ placed).2.2.1
  have w := (ex.trans_lt width).trans_eq fy.symm
  have pre : i.origin.1<e.point.1 := L.valid.2.1.1
  have post : f.point.1<j.origin.1 := R.valid.2.1.1
  have pos := (inner_replace_extents i i' ii.symm shrunk).2.trans_lt ((separated_by_contacts i j e f pre w post).trans_le (inner_replace_extents j j' jj.symm shrunk).1)
  have lsize : lo.block.items.length=L.saved.rows.size := lo.block.ends.size_ok.symm.trans lo.size
  have rsize : hi.block.items.length=R.saved.rows.size := hi.block.ends.size_ok.symm.trans hi.size
  have hcount := congrArg List.length keys
  simp only [List.length_append,List.length_map,lsize,rsize] at hcount
  have low := (clean.ends _ placed).1 rfl
  have oldInside := lp.bound (edit.old_left_link left).2.2.1
  have before := edit.left_target_covers left i.rays.vertex (pre.trans ((ex.trans low).trans_lt oldInside))
  let full := newTable.joinSlice L.saved.rows.first (L.saved.rows.size+v.fresh.length+R.saved.rows.size)
  have ord := i'.origin_mem.2.trans_lt (pos.trans_le j'.origin_mem.1)
  obtain ⟨rows,frame⟩ := CandidateTable.joinSlice_spec edit left L.saved.rows L.valid.1 L.frame i.rays.vertex before pre.le (q:=j'.origin) (by change i.origin.1 ≤ j'.origin.1; rw [← ii]; exact ord.le) R.saved.rows.size (by change _ = (siteKeys T i.origin j'.origin).length; rw [← ii]; exact hcount) newTable
  have rows' : SliceRows i'.origin j'.origin full := ii ▸ rows
  have frame' : CandidateFrame newTable i'.origin j'.origin full := ii ▸ frame
  have fixed := run.joined_arms lo hi _ model newTable full rows' frame' keys (keys ▸ siteKeys_rows d _ _)
  obtain ⟨log,ran,_,cost⟩ := fixed.store pos model rows' frame' keys
  have num := log.selection_count model
  have outside := log.no_reversal model |>.1
  have no : (UpperChain T).countP (fun z => decide (PhaseEvent.outsideRecord log.events z))=0 := by simp [outside]
  simp only [no,Nat.mul_zero,Nat.add_zero,List.length_map] at cost
  have reads := OpenBoundary.window_reads L R
  refine ⟨e,f,i,j,L,R,i',j',log,ex,fy,el,fr,im,jm,em,fm,ii,jj,⟨d,ran⟩,?_⟩
  dsimp only
  change _ ≤ sliceCredit L.saved.rows+sliceCredit R.saved.rows+10*v.fresh.length+17+37*(PhaseEvent.selections log.events).card+2*closedColumns (UpperChain D) i'.right.1 j'.left.1
  omega

end DCH.Merger.Historical
