module

public import DCH.Merger.ReestablishTwinShape
public import DCH.Merger.ReestablishSinglePair
import Mathlib.Tactic

/-! Global publication when both old boundary equalities vanish into
two distinct new reverse streaks. The first and last new equality columns
separate the two sets of candidate selections. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "B" => SiteBand S T G
local notation "E" => EdgeEquality S T G

set_option maxHeartbeats 1000000 in
theorem FringeInput.boundary_pair_rows {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    (start : Updated T U G p) (stop_ : Updated T U G q) {raw : List B} (available : Available table raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {lostL lostR : Bool} {f g : E} (caseL : BoundaryCase false l.1 p.point (SiteBand.fuse raw) f lostL) (caseR : BoundaryCase true r.1 q.point (SiteBand.fuse raw) g lostR) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => 2*((8+csp)*v.fresh.length+417)) 4) := by
  have localModel := model.restrict s.before.order s.after.order
  have clean := SiteBand.fuse_correct tile localModel
  obtain ⟨head,mid,tail,oldBlocks,reserve,records⟩ := s.cut_archive prior
  have ownL : head.ends⊆ends prior.selections prior.crossings := by rw [←prior.record_index,records]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have ownR : tail.ends⊆ends prior.selections prior.crossings := by rw [←prior.record_index,records]; exact Finset.subset_union_right
  obtain ⟨reportL⟩ := BoundaryCase.report h rows clean (d:=false) caseL
  obtain ⟨reportR⟩ := BoundaryCase.report h rows clean (d:=true) caseR
  obtain ⟨i,j,front,first,L,wl,ps,pre,_,boundL,lc,ln,lRange,⟨left⟩⟩ := h.left_from_report head ownL rows reportL
  obtain ⟨k,n,back,last,R,wr,qs,post,_,boundR,rc,rn,rRange,⟨right⟩⟩ := h.right_from_report tail ownR rows reportR
  subst p q
  let w : Expanded s := ⟨.equality i,.equality n,front,back,.inverted i j wl L.negative,.inverted k n wr R.negative,pre,post⟩
  have low : i.point.1<l.1 := (congrArg Prod.fst L.start).symm.trans_lt lRange.1
  have high : r.1<n.point.1 := rRange.2.trans_eq (congrArg Prod.fst R.stop)
  obtain ⟨oldL,oldR⟩ := w.localPart.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart
  have stL := oldL low.le w.low w.front.last_record
  have stR := oldR high.le w.high List.mem_cons_self
  obtain ⟨lo,hi,middle,lcol,rcol,energy,marks,bands⟩ := w.enclose_rows h.edit h.shrink stL stR h.width (model.restrict w.front.order w.back.order) start stop_ available tile saved
  have count := w.record_limit middle bands
  have cutL := caseL.tag start clean localModel ⟨le_rfl,h.width.le⟩
  have cutR := caseR.tag stop_ clean localModel ⟨h.width.le,le_rfl⟩
  have both := caseL.both_padding (outerL:=left.outside) (outerR:=right.outside) caseR clean localModel h.width.le
  have keepL := retag_endpoint h.edit h.shrink i left.outside left.same.symm stL
  have keepR := retag_endpoint h.edit h.shrink n right.outside right.same.symm stR
  change middle.bands=SiteBand.fuse ([SiteBand.reversed (Retagged h.edit h.shrink (.equality i) stL).reverseEnd start.reverseEnd]++raw++[SiteBand.reversed stop_.reverseEnd (Retagged h.edit h.shrink (.equality n) stR).reverseEnd]) at bands
  rw [keepL,keepR] at bands
  have closed : ClosedFrom w raw middle.bands :=
    ⟨⟨some (left.outside,start.reverseEnd),some (stop_.reverseEnd,right.outside)⟩,bands,
      ⟨left.outside,start,left.same,rfl⟩,⟨right.outside,stop_,right.same,rfl⟩⟩
  rw [cutL,cutR] at bands
  let bands0 := (SiteBand.fuse raw).filter (fun z => !z.fringe)
  have layout : middle.bands=[openBand false left.outside f]++(bands0++[openBand true right.outside g]) := bands.trans both.2
  let assembled := left.ready.append (core.append right.ready)
  let patch : Opposite (K:=K) rows middle.bands := layout ▸ assembled
  have names : patch.selections.image PointCertificate.origin=left.ready.selections.image PointCertificate.origin∪(core.selections.image PointCertificate.origin∪right.ready.selections.image PointCertificate.origin) :=
    (Opposite.transport_origins layout.symm assembled).trans (by simp only [assembled,Opposite.append_origins])
  have insideL : left.ready.selections.image PointCertificate.origin⊆patch.selections.image PointCertificate.origin := names ▸ Finset.subset_union_left
  have insideR : right.ready.selections.image PointCertificate.origin⊆patch.selections.image PointCertificate.origin := names ▸ Finset.subset_union_right.trans Finset.subset_union_right
  have spent : patch.energy=left.ready.energy+(core.energy+right.ready.energy) := (Opposite.transport layout.symm assembled).1.trans (by simp only [assembled,Opposite.append_energy])
  have kept := Finset.union_subset (left.kept.trans insideL) (right.kept.trans insideR)
  have dis : Disjoint left.selected right.selected := Finset.disjoint_left.mpr (fun {z} l r =>
    (show z.1<f.point.1 from left.selected_column l).not_ge (both.1.trans (show g.point.1<z.1 from right.selected_column r).le))
  have survived (u : Point) (now : u∈T) (mem : u∈prior.selections.image PointCertificate.origin) :
      u∈first.selections.image PointCertificate.origin ∨ u∈patch.selections.image PointCertificate.origin ∨ u∈last.selections.image PointCertificate.origin := by
    obtain ⟨c,m,rfl⟩ := Finset.mem_image.mp mem
    have record := (prior.selection_iff c).mp m
    rw [records,ln,rn] at record
    rcases Finset.mem_union.mp record with earlier|later
    · rcases Finset.mem_union.mp earlier with head|middle
      · rcases Finset.mem_union.mp head with before|side
        · exact .inl (Finset.mem_image_of_mem _ ((first.selection_iff c).mpr before))
        · exact .inr (.inl (left.survived.trans insideL ((L.cells.recorded_origin c side).resolve_right (by simp))))
      · exact ((s.consumed_selection h.edit h.left h.right h.first h.last mid c middle).2 now).elim
    · rcases Finset.mem_union.mp later with side|after
      · exact .inr (.inl (right.survived.trans insideR ((R.cells.recorded_origin c side).resolve_right (by simp))))
      · exact .inr (.inr (Finset.mem_image_of_mem _ ((last.selection_iff c).mpr after)))
  rw [←marks,←energy]
  have block : core.blocks <:+: patch.blocks := by
    rw [Opposite.blocks_cast layout assembled]
    refine ⟨left.ready.blocks,right.ready.blocks,?_⟩
    simp only [assembled,Opposite.append_blocks,List.append_assoc]
  have leftMem : L.block∈prior.blocks := by rw [oldBlocks,boundL];simp
  have rightMem : R.block∈prior.blocks := by rw [oldBlocks,boundR];simp
  have trace : MiddleTrace v j.point k.point prior.blocks (SiteBand.fuse raw) core.blocks patch.blocks (left.work+right.work) := by
    rw [Opposite.blocks_cast layout assembled]
    simp only [assembled,Opposite.append_blocks]
    exact MiddleTrace.both (inward_left h.left (lRange.2.trans_eq (congrArg Prod.fst L.stop)))
      (inward_right h.right ((congrArg Prod.fst R.start).symm.trans_lt rRange.1))
      leftMem rightMem L.stop R.start caseL.contact caseR.contact left.read right.read
  have cut : Detached v j.point k.point prior.blocks first.blocks last.blocks := by
    refine ⟨(L.block::mid.blocks)++[R.block],?_,fun _ => ⟨L.block,rfl,L.stop⟩,
      fun _ => ⟨R.block,List.getLast?_concat,R.start⟩⟩
    rw [oldBlocks,boundL,boundR]
    simp only [List.append_assoc,List.nil_append,List.cons_append]
  apply h.publish_window w first last low.le high.le low high
    ⟨.inr (lRange.2.trans_eq (congrArg Prod.fst L.stop)),
      .inr ((congrArg Prod.fst R.start).symm.trans_lt rRange.1)⟩ model middle lcol rcol count closed patch block (left.work+right.work) trace cut (left.selected∪right.selected) kept survived
  intro forward new csp allKept large
  have leftCost := left.paid forward new csp (insideL.trans allKept) large
  have rightCost := right.paid forward new csp (insideR.trans allKept) large
  rw [spent,editedClaims_union _ _ _ _ _ dis]
  omega

theorem FringeInput.boundary_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {lostL lostR : Bool} {f g : E} (caseL : BoundaryCase false l.1 p.point (SiteBand.fuse raw) f lostL) (caseR : BoundaryCase true r.1 q.point (SiteBand.fuse raw) g lostR) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => 2*((8+csp)*v.fresh.length+417)) 4) := by
  obtain ⟨last,_⟩ := pass.terminal
  exact h.boundary_pair_rows model start last pass.available tile saved core caseL caseR

theorem FringeInput.twin_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {x y : ℝ} {f g : E} (openedL : .reversed (.cut x) (.equality f)∈SiteBand.fuse raw) (openedR : .reversed (.equality g) (.cut y)∈SiteBand.fuse raw) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => 2*((8+csp)*v.fresh.length+417)) 4) := by
  have clean := SiteBand.fuse_correct tile (model.restrict s.before.order s.after.order)
  have xeq : x=p.point.1 := (clean.ends _ openedL).1 rfl
  have yeq : y=q.point.1 := (clean.ends _ openedR).2 rfl
  subst x y
  exact h.boundary_pair model pass tile saved core (.opened openedL) (.opened openedR)

end DCH.Merger.Historical
