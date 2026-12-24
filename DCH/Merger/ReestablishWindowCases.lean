module

public import DCH.Merger.ReestablishTwinPair
public import DCH.Merger.ReestablishJoinedPair
public import DCH.Merger.ReestablishBoundaryChoice
import Mathlib.Tactic

/-! Complete the two directed archives for every first-phase result on
a bracketed two-neighbor working slab, including unchanged inward
equalities, two separated openings, and a single crossing join. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "B" => SiteBand S T G

def WindowResult.weaken {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    {blocks : List (HeldSegment S K rows)} {marks : Finset Point} {raw : List (SiteBand S T G)} {saved counted fromWeight toWeight : ℕ} {fromFee toFee : ℕ→ℕ}
    (out : WindowResult v s prior rows l r raw blocks marks saved counted fromFee fromWeight) (fee : ∀ c, fromFee c≤toFee c) (scale : fromWeight≤toWeight) :
    WindowResult v s prior rows l r raw blocks marks saved counted toFee toWeight where
  start := out.start
  stop_ := out.stop_
  forward := out.forward
  reverse := out.reverse
  work := out.work
  selected := out.selected
  source := out.source
  marks := out.marks
  trace := out.trace
  within := out.within
  stored := out.stored
  kept := out.kept
  survived := out.survived
  patch := out.patch
  bracket := out.bracket
  reached := out.reached
  closed := out.closed
  paid csp large := by
    have paid := out.paid csp large
    have amount := fee csp
    have weight := Nat.mul_le_mul_right (intervalWeight S (phaseDrop S V T all.selected out.forward.selected csp) p.point.1 q.point.1) scale
    omega

theorem FringeInput.closed_pair_rows {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    (before : p.toRight.1≤l.1) (after : r.1≤q.toLeft.1)
    (start : Updated T U G p) (last : Updated T U G q) {raw : List B} (available : Available table raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe))) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun _ => 0) 0) := by
  obtain ⟨lp,ps⟩ := h.retained_left before model
  obtain ⟨rq,qs⟩ := h.retained_right after model
  obtain ⟨head,mid,tail,oldBlocks,reserve,records⟩ := s.cut_archive prior
  let w : Expanded s := ⟨p,q,s.before,s.after,.same p,.same q,s.before.append_done.symm,rfl⟩
  obtain ⟨lStable,rStable⟩ := s.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart
  have settle := w.enclose_rows h.edit h.shrink (lStable before p s.before.last_record) (rStable after q List.mem_cons_self) h.width (model.restrict s.before.order s.after.order) start last available tile saved
  obtain ⟨x,y,middle,xc,yc,en,orig,shape⟩ := settle
  have clean := SiteBand.fuse_correct tile (model.restrict s.before.order s.after.order)
  have same := clean.closed_ends ⟨ps,qs⟩
  have eq : middle.bands=(SiteBand.fuse raw).filter (fun b => !b.fringe) := (by simpa only [w,Margin.bands,List.nil_append,List.append_nil] using shape : middle.bands=SiteBand.fuse raw) |>.trans same.symm
  let part : Opposite (K:=K) rows middle.bands := eq ▸ core
  rw [←orig,←en]
  have closed : ClosedFrom w raw middle.bands := ⟨⟨none,none⟩,shape,rfl,rfl⟩
  have block : core.blocks <:+: part.blocks := by
    rw [Opposite.blocks_cast eq core]
  have trace : MiddleTrace v p.point q.point prior.blocks (SiteBand.fuse raw) core.blocks part.blocks 0 := by
    rw [Opposite.blocks_cast eq core]
    exact .closed (outside_left h.left lp) (outside_right h.right rq)
  have cut : Detached v p.point q.point prior.blocks head.blocks tail.blocks := by
    refine ⟨mid.blocks,oldBlocks,?_,?_⟩
    · rw [outside_left h.left lp]
      intro no
      cases no
    · rw [outside_right h.right rq]
      intro no
      cases no
  apply h.publish_window w head tail before after lp rq ⟨.inl rfl,.inl rfl⟩ model middle xc yc (w.record_limit middle shape) closed part block 0 trace cut ∅ (Finset.empty_subset _)
  · intro u now chosen
    obtain ⟨c,hit,rfl⟩ := Finset.mem_image.mp chosen
    have record := (prior.selection_iff c).mp hit
    rw [records] at record
    rcases Finset.mem_union.mp record with first|last
    · rcases Finset.mem_union.mp first with left|consumed
      · exact .inl (Finset.mem_image_of_mem _ ((head.selection_iff c).mpr left))
      · exact ((s.consumed_selection h.edit h.left h.right h.first h.last mid c consumed).2 now).elim
    · exact .inr (.inr (Finset.mem_image_of_mem _ ((tail.selection_iff c).mpr last)))
  · intro forward new csp kept large
    have spent : part.energy=core.energy := (Opposite.transport eq.symm core).1
    rw [spent]
    omega

theorem FringeInput.closed_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    (before : p.toRight.1≤l.1) (after : r.1≤q.toLeft.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe))) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun _ => 0) 0) := by
  obtain ⟨last,_⟩ := pass.terminal
  exact h.closed_pair_rows model before after start last pass.available tile saved core

private theorem add_counted {w a b c d e : ℕ} (k : ℕ) (h : w≤a+b+c+d+e) : w≤a+k+(b+c)+d+e := by omega

private theorem lostLeft {a b : Old} (m : Margin a b) {e f : EdgeEquality S T G}
    (z : ℝ) (outer : e.point=a.point) (gap : a.point.1<b.point.1)
    (above : roof (UpperChain U) b.point.1<roof (UpperChain S) b.point.1) :
    (BandMargins.mk (some (e,.cut b.point.1)) (some (.cut z,f))).Left m := by
  cases m with
  | same => exact gap.false.elim
  | inverted i j =>
    change roof (UpperChain U) j.point.1<roof (UpperChain S) j.point.1 at above
    exact ⟨e,.lost j (above.trans_eq j.height.symm),outer,rfl⟩

private theorem lostRight {a b : Old} (m : Margin a b) {e f : EdgeEquality S T G}
    (z : ℝ) (outer : f.point=b.point) (gap : a.point.1<b.point.1)
    (above : roof (UpperChain U) a.point.1<roof (UpperChain S) a.point.1) :
    (BandMargins.mk (some (e,.cut z)) (some (.cut a.point.1,f))).Right m := by
  cases m with
  | same => exact gap.false.elim
  | inverted i j =>
    change roof (UpperChain U) i.point.1<roof (UpperChain S) i.point.1 at above
    exact ⟨f,.lost i (above.trans_eq i.height.symm),outer,rfl⟩

theorem FringeInput.joined_window {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    {raw : List B} (clean : SiteBand.Fused U p.point.1 q.point.1 (SiteBand.fuse raw)) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe)))
    {x y : ℝ} (hit : .reversed (.cut x) (.cut y)∈SiteBand.fuse raw) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (10+csp)*v.fresh.length+503) 2) := by
  obtain ⟨rfl,rfl,only⟩ := clean.only_join hit
  have sign := (clean.tiling.restrictions _ hit).1
  have names : siteOrigins raw=∅ := by rw [←fuse_origins,only]; rfl
  have cells : raw.flatMap SiteBand.pair=[] := by rw [←SiteBand.fuse_pairs,only]; rfl
  have empty : credit=0 := by
    obtain ⟨led⟩ := saved
    rw [cells] at led
    cases led; rfl
  obtain ⟨x₀,y₀,fwd,rev,w,selected,lo,hi,marked,en,kept,survived,done,⟨patch,bracket,u,z,shape,uz,zz,lp,qr⟩,bill⟩ := h.joined_pair rows model clean hit
  have block : core.blocks <:+: rev.blocks := by
    rw [core.no_blocks (by rw [only]; rfl)]
    exact ⟨[],rev.blocks,rfl⟩
  have trace : LocatedTrace v p.point q.point prior.blocks (SiteBand.fuse raw) core.blocks rev.blocks w s.before.spans s.after.spans := by
    rw [core.no_blocks (by rw [only]; rfl)]
    exact done
  refine ⟨⟨x₀,y₀,fwd,rev,w,selected,⟨lo,hi⟩,by rw [names,Finset.union_empty,marked],trace,block,by rw [empty,Nat.add_zero,en],kept,survived,
    {patch with count := patch.count.trans (by omega)},bracket,⟨.inr lp,.inr qr⟩,
    ⟨⟨some (u,.cut p.point.1),some (.cut q.point.1,z)⟩,shape.trans (SiteBand.fuse_joined u z only).symm,
      lostLeft patch.old.left _ uz (bracket.1.trans lp) sign.1,
      lostRight patch.old.right _ zz (qr.trans bracket.2) sign.2.1⟩,?_⟩⟩
  intro csp large
  exact add_counted core.energy (bill csp large)

theorem FringeInput.window_rows {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    (start : Updated T U G p) (last : Updated T U G q) {raw : List B} (available : Available table raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe))) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => 2*((8+csp)*v.fresh.length+417)) 4) := by
  have localModel := model.restrict s.before.order s.after.order
  have clean := SiteBand.fuse_correct tile localModel
  by_cases join : ∃ x y, .reversed (.cut x) (.cut y)∈SiteBand.fuse raw
  · obtain ⟨x,y,hit⟩ := join
    obtain ⟨out⟩ := h.joined_window model clean saved core hit
    refine ⟨out.weaken (fun csp => ?_) (by decide)⟩
    have eq : 2*(8+csp)*v.fresh.length=2*((8+csp)*v.fresh.length) := Nat.mul_assoc ..
    have diff := Nat.mul_le_mul_right v.fresh.length (show 10+csp≤2*(8+csp) by omega)
    omega
  have single (out : WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := out.weaken (toFee:=fun csp => 2*((8+csp)*v.fresh.length+417)) (toWeight:=4) (fun _ => by omega) (by decide)
  rcases Choice.location false h.first with farL|⟨e,ps,innerL⟩
  · rcases Choice.location true h.last with farR|⟨z,qs,innerR⟩
    · obtain ⟨out⟩ := h.closed_pair_rows model farL (neg_le_neg_iff.mp farR) start last available tile saved core
      exact ⟨out.weaken (fun _ => Nat.zero_le _) (by decide)⟩
    · subst q
      obtain ⟨f,lost,edge⟩ := boundary_choice clean localModel h.width true last rfl innerR join
      obtain ⟨out⟩ := h.right_boundary_pair_rows model farL start last available tile saved core edge
      exact ⟨single out⟩
  · subst p
    obtain ⟨f,lost,edge⟩ := boundary_choice clean localModel h.width false start rfl innerL join
    rcases Choice.location true h.last with farR|⟨z,qs,innerR⟩
    · obtain ⟨out⟩ := h.left_boundary_pair_rows model (neg_le_neg_iff.mp farR) start last available tile saved core edge
      exact ⟨single out⟩
    · subst q
      obtain ⟨g,lost',edge'⟩ := boundary_choice clean localModel h.width true last rfl innerR join
      exact h.boundary_pair_rows model start last available tile saved core edge edge'

theorem FringeInput.window {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (model : RoofSite S T U G a.point.1 b.point.1)
    {arr : ColumnArray (UpperChain U)} {start : Updated T U G p} {raw : List B} (pass : Pass (sharpWindows S U) s.live start arr raw)
    (tile : SiteBand.Tiling U p.point.1 q.point.1 raw) {credit : ℕ} (saved : SavedCredit table raw credit)
    (core : Opposite (K:=K) rows ((SiteBand.fuse raw).filter (fun b => !b.fringe))) :
    Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) credit core.energy (fun csp => 2*((8+csp)*v.fresh.length+417)) 4) := by
  obtain ⟨last,_⟩ := pass.terminal
  exact h.window_rows model start last pass.available tile saved core

end DCH.Merger.Historical
