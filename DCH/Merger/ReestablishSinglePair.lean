module

public import DCH.Merger.ReestablishWindowPair
public import DCH.Merger.ReestablishGuardBoundary
import Mathlib.Tactic

/-! Publish both full directional archives when one equality is lost
and the other guard was chosen outside the edited interval. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "B" => SiteBand S T G
local notation "E" => EdgeEquality S T G

theorem Opposite.transport_origins {A Z : List (SiteBand S T G)} (eq : A=Z) (s : Opposite (K:=K) rows A) :
    (eq ▸ s : Opposite (K:=K) rows Z).selections.image PointCertificate.origin=s.selections.image PointCertificate.origin := by subst Z; rfl

namespace Historical

set_option maxHeartbeats 900000 in
theorem FringeInput.left_boundary_pair_rows {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1) (far : r.1≤q.toLeft.1)
    (start : Updated T U G p) (last : Updated T U G q) {raw : List B} (available : Available table raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {f : E} {lost : Bool} (edge : BoundaryCase false l.1 p.point (SiteBand.fuse raw) f lost) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := by
  have localModel := model.restrict s.before.order s.after.order
  have clean := SiteBand.fuse_correct tile localModel
  obtain ⟨head,mid,tail,oldBlocks,reserve,records⟩ := s.cut_archive prior
  have owned : head.ends⊆ends prior.selections prior.crossings := by rw [←prior.record_index,records]; exact Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨report⟩ := BoundaryCase.report h rows clean (d:=false) edge
  obtain ⟨i,j,kept,outside,margin,width,shape,repr,_,oldMargin,budget,marginRecords,atAnchor,⟨fixed⟩⟩ := h.left_from_report head owned rows report
  subst p
  let w : Expanded s := ⟨.equality i,q,kept,s.after,.inverted i j width margin.negative,.same q,repr,rfl⟩
  have off : i.point.1<l.1 := (congrArg Prod.fst margin.start).symm.trans_lt atAnchor.1
  have farSide := h.retained_right far model
  have low : w.low.toRight.1≤l.1 := off.le
  have high : r.1≤w.high.toLeft.1 := far
  obtain ⟨oldL,oldR⟩ := w.localPart.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart
  have stableL := oldL low w.low w.front.last_record
  have stableR := oldR high w.high List.mem_cons_self
  obtain ⟨lo,hi,middle,lcol,rcol,energy,marks,bands⟩ := w.enclose_rows h.edit h.shrink stableL stableR h.width (model.restrict w.front.order w.back.order) start last available tile saved
  have count := w.record_limit middle bands
  have clipped := edge.tag start clean localModel ⟨le_rfl,h.width.le⟩
  have outer := retag_endpoint h.edit h.shrink i fixed.outside fixed.same.symm stableL
  change middle.bands=SiteBand.fuse ([SiteBand.reversed (Retagged h.edit h.shrink (.equality i) stableL).reverseEnd start.reverseEnd]++raw++[]) at bands
  rw [outer] at bands
  have closed : ClosedFrom w raw middle.bands := ⟨⟨some (fixed.outside,start.reverseEnd),none⟩,bands,
    ⟨fixed.outside,start,fixed.same,rfl⟩,rfl⟩
  rw [clipped,List.append_nil] at bands
  have layout : middle.bands=([openBand false fixed.outside f]++(SiteBand.fuse raw).filter (fun b => !b.fringe)) := bands.trans (edge.left_padding clean localModel h.width.le farSide.2)
  let assembled := fixed.ready.append core
  let patch : Opposite (K:=K) rows middle.bands := layout ▸ assembled
  have names : patch.selections.image PointCertificate.origin=assembled.selections.image PointCertificate.origin := Opposite.transport_origins layout.symm assembled
  have included : fixed.ready.selections.image PointCertificate.origin⊆patch.selections.image PointCertificate.origin := by rw [names]; rw [show assembled=fixed.ready.append core from rfl,Opposite.append_origins]; exact Finset.subset_union_left
  have spent : patch.energy=fixed.ready.energy+core.energy := (Opposite.transport layout.symm assembled).1.trans (Opposite.append_energy _ _)
  have survived (u : Point) (now : u∈T) (mem : u∈prior.selections.image PointCertificate.origin) :
      u∈outside.selections.image PointCertificate.origin ∨ u∈patch.selections.image PointCertificate.origin ∨ u∈tail.selections.image PointCertificate.origin := by
    obtain ⟨c,cm,rfl⟩ := Finset.mem_image.mp mem
    have record := (prior.selection_iff c).mp cm
    rw [records,marginRecords] at record
    rcases Finset.mem_union.mp record with first|after
    · rcases Finset.mem_union.mp first with left_|middle
      · rcases Finset.mem_union.mp left_ with front|boundary
        · exact .inl (Finset.mem_image_of_mem _ ((outside.selection_iff c).mpr front))
        · exact .inr (.inl (fixed.survived.trans included ((margin.cells.recorded_origin c boundary).resolve_right (by simp))))
      · exact ((s.consumed_selection h.edit h.left h.right h.first h.last mid c middle).2 now).elim
    · exact .inr (.inr (Finset.mem_image_of_mem _ ((tail.selection_iff c).mpr after)))
  rw [←marks,←energy]
  have block : core.blocks <:+: patch.blocks := by
    rw [Opposite.blocks_cast layout assembled,Opposite.append_blocks]
    exact ⟨fixed.ready.blocks,[],List.append_nil _⟩
  have member : margin.block∈prior.blocks := by rw [oldBlocks,oldMargin];simp
  have trace : MiddleTrace v j.point q.point prior.blocks (SiteBand.fuse raw) core.blocks patch.blocks fixed.work := by
    rw [Opposite.blocks_cast layout assembled,Opposite.append_blocks]
    exact MiddleTrace.left (inward_left h.left (atAnchor.2.trans_eq (congrArg Prod.fst margin.stop)))
      (outside_right h.right farSide.1) member margin.stop edge.contact fixed.read
  have cut : Detached v j.point q.point prior.blocks outside.blocks tail.blocks := by
    refine ⟨margin.block::mid.blocks,?_,fun _ => ⟨margin.block,rfl,margin.stop⟩,?_⟩
    · rw [oldBlocks,oldMargin]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    · rw [outside_right h.right farSide.1]
      intro no
      cases no
  apply h.publish_window w outside tail low high off farSide.1
    ⟨.inr (atAnchor.2.trans_eq (congrArg Prod.fst margin.stop)),.inl rfl⟩ model middle lcol rcol count closed patch block fixed.work trace cut fixed.selected (fixed.kept.trans included) survived
  intro forward new csp allKept large
  have charged := fixed.paid forward new csp (included.trans allKept) large
  rw [spent]
  omega

theorem FringeInput.left_boundary_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1) (far : r.1≤q.toLeft.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {f : E} {lost : Bool} (edge : BoundaryCase false l.1 p.point (SiteBand.fuse raw) f lost) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := by
  obtain ⟨last,_⟩ := pass.terminal
  exact h.left_boundary_pair_rows model far start last pass.available tile saved core edge

theorem FringeInput.left_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1) (far : r.1≤q.toLeft.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {x : ℝ} {f : E} (placed : .reversed (.cut x) (.equality f)∈SiteBand.fuse raw) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := by
  have clean := SiteBand.fuse_correct tile (model.restrict s.before.order s.after.order)
  have eq : x=p.point.1 := (clean.ends _ placed).1 rfl
  subst x
  exact h.left_boundary_pair model far pass tile saved core (.opened placed)


set_option maxHeartbeats 900000 in
theorem FringeInput.right_boundary_pair_rows {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1) (far : p.toRight.1≤l.1)
    (start : Updated T U G p) (last : Updated T U G q) {raw : List B} (available : Available table raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {f : E} {lost : Bool} (edge : BoundaryCase true r.1 q.point (SiteBand.fuse raw) f lost) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := by
  have localModel := model.restrict s.before.order s.after.order
  have clean := SiteBand.fuse_correct tile localModel
  obtain ⟨head,mid,tail,oldBlocks,reserve,records⟩ := s.cut_archive prior
  have owned : tail.ends⊆ends prior.selections prior.crossings := by rw [←prior.record_index,records]; exact Finset.subset_union_right
  obtain ⟨report⟩ := BoundaryCase.report h rows clean (d:=true) edge
  obtain ⟨i,j,kept,outside,margin,width,shape,repr,_,oldMargin,budget,marginRecords,atAnchor,⟨fixed⟩⟩ := h.right_from_report tail owned rows report
  subst q
  let w : Expanded s := ⟨p,.equality j,s.before,kept,.same p,.inverted i j width margin.negative,(s.before.append_done).symm,repr⟩
  have off : r.1<j.point.1 := atAnchor.2.trans_eq (congrArg Prod.fst margin.stop)
  have farSide := h.retained_left far model
  have low : w.low.toRight.1≤l.1 := far
  have high : r.1≤w.high.toLeft.1 := off.le
  obtain ⟨oldL,oldR⟩ := w.localPart.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart
  have stableL := oldL low w.low w.front.last_record
  have stableR := oldR high w.high List.mem_cons_self
  obtain ⟨lo,hi,middle,lcol,rcol,energy,marks,bands⟩ := w.enclose_rows h.edit h.shrink stableL stableR h.width (model.restrict w.front.order w.back.order) start last available tile saved
  have count := w.record_limit middle bands
  have clipped := edge.tag last clean localModel ⟨h.width.le,le_rfl⟩
  have outer := retag_endpoint h.edit h.shrink j fixed.outside fixed.same.symm stableR
  change middle.bands=SiteBand.fuse ([]++raw++[SiteBand.reversed last.reverseEnd (Retagged h.edit h.shrink (.equality j) stableR).reverseEnd]) at bands
  rw [outer] at bands
  have closed : ClosedFrom w raw middle.bands := ⟨⟨none,some (last.reverseEnd,fixed.outside)⟩,bands,
    rfl,⟨fixed.outside,last,fixed.same,rfl⟩⟩
  rw [clipped,List.nil_append] at bands
  have layout : middle.bands=((SiteBand.fuse raw).filter (fun b => !b.fringe)++[openBand true fixed.outside f]) := bands.trans (edge.right_padding clean localModel h.width.le farSide.2)
  let assembled := core.append fixed.ready
  let patch : Opposite (K:=K) rows middle.bands := layout ▸ assembled
  have names : patch.selections.image PointCertificate.origin=assembled.selections.image PointCertificate.origin := Opposite.transport_origins layout.symm assembled
  have included : fixed.ready.selections.image PointCertificate.origin⊆patch.selections.image PointCertificate.origin := by rw [names]; rw [show assembled=core.append fixed.ready from rfl,Opposite.append_origins]; exact Finset.subset_union_right
  have spent : patch.energy=core.energy+fixed.ready.energy := (Opposite.transport layout.symm assembled).1.trans (Opposite.append_energy _ _)
  have survived (u : Point) (now : u∈T) (mem : u∈prior.selections.image PointCertificate.origin) :
      u∈head.selections.image PointCertificate.origin ∨ u∈patch.selections.image PointCertificate.origin ∨ u∈outside.selections.image PointCertificate.origin := by
    obtain ⟨c,cm,rfl⟩ := Finset.mem_image.mp mem
    have record := (prior.selection_iff c).mp cm
    rw [records,marginRecords] at record
    rcases Finset.mem_union.mp record with first|right_
    · rcases Finset.mem_union.mp first with front|middle
      · exact .inl (Finset.mem_image_of_mem _ ((head.selection_iff c).mpr front))
      · exact ((s.consumed_selection h.edit h.left h.right h.first h.last mid c middle).2 now).elim
    · rcases Finset.mem_union.mp right_ with boundary|after
      · exact .inr (.inl (fixed.survived.trans included ((margin.cells.recorded_origin c boundary).resolve_right (by simp))))
      · exact .inr (.inr (Finset.mem_image_of_mem _ ((outside.selection_iff c).mpr after)))
  rw [←marks,←energy]
  have block : core.blocks <:+: patch.blocks := by
    rw [Opposite.blocks_cast layout assembled,Opposite.append_blocks]
    exact ⟨[],fixed.ready.blocks,rfl⟩
  have member : margin.block∈prior.blocks := by rw [oldBlocks,oldMargin];simp
  have trace : MiddleTrace v p.point i.point prior.blocks (SiteBand.fuse raw) core.blocks patch.blocks fixed.work := by
    rw [Opposite.blocks_cast layout assembled,Opposite.append_blocks]
    exact MiddleTrace.right (outside_left h.left farSide.1)
      (inward_right h.right ((congrArg Prod.fst margin.start).symm.trans_lt atAnchor.1)) member margin.start edge.contact fixed.read
  have cut : Detached v p.point i.point prior.blocks head.blocks outside.blocks := by
    refine ⟨mid.blocks++[margin.block],?_,?_,fun _ => ⟨margin.block,by simp,margin.start⟩⟩
    · rw [oldBlocks,oldMargin]
      simp only [List.append_assoc,List.singleton_append]
    · rw [outside_left h.left farSide.1]
      intro no
      cases no
  apply h.publish_window w head outside low high farSide.1 off
    ⟨.inl rfl,.inr ((congrArg Prod.fst margin.start).symm.trans_lt atAnchor.1)⟩ model middle lcol rcol count closed patch block fixed.work trace cut fixed.selected (fixed.kept.trans included) survived
  intro forward new csp allKept large
  have charged := fixed.paid forward new csp (included.trans allKept) large
  rw [spent]
  omega

theorem FringeInput.right_boundary_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1) (far : p.toRight.1≤l.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {f : E} {lost : Bool} (edge : BoundaryCase true r.1 q.point (SiteBand.fuse raw) f lost) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := by
  obtain ⟨last,_⟩ := pass.terminal
  exact h.right_boundary_pair_rows model far start last pass.available tile saved core edge

theorem FringeInput.right_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1) (far : p.toRight.1≤l.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {x : ℝ} {f : E} (placed : .reversed (.equality f) (.cut x)∈SiteBand.fuse raw) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := by
  have clean := SiteBand.fuse_correct tile (model.restrict s.before.order s.after.order)
  have eq : x=q.point.1 := (clean.ends _ placed).2 rfl
  subst x
  exact h.right_boundary_pair model far pass tile saved core (.opened placed)

end Historical
end DCH.Merger
