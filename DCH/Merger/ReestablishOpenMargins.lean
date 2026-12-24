module

public import DCH.Merger.ReestablishEdgeReport
public import DCH.Merger.ReverseOpenRead
public import DCH.Merger.ReestablishReverseOrigins
import Mathlib.Tactic

/-! Retrieve the old edge and its neighboring splitter from the input
archive and produce the complete repaired reverse streak for a single
open band. Its outside endpoint is the original unaffected equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex OracleArray
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "F" => EdgeEquality S V G
local notation "E" => EdgeEquality S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

def openBand (d : Bool) (outside hit : E) : SiteBand S T G :=
  if d then .reversed (.equality hit) (.equality outside) else .reversed (.equality outside) (.equality hit)

structure ClosedOpen (v : SpliceView) {i j : F} (margin : OwnedMargin (K:=K) tab i j) (d : Bool) (hit : E) (rows : CandidateTable T)
    (oldF oldR : Finset Point) (lo hi : ℝ) where
  outside : E
  same : outside.point=(if d then j.point else i.point)
  ready : Opposite (K:=K) rows [openBand d outside hit]
  work : ℕ
  selected : Finset Point
  read : ReadOpening v G d margin.block hit.point ready.blocks work
  kept : selected⊆ready.selections.image PointCertificate.origin
  survived : margin.cells.origins⊆ready.selections.image PointCertificate.origin
  paid : ∀ (forward new : Finset Point) (csp : ℕ), ready.selections.image PointCertificate.origin⊆new → 37≤csp →
    work+ready.energy≤margin.cells.energy+(8+csp)*v.fresh.length+417+
      2*intervalWeight S (phaseDrop S V T oldF forward csp) lo hi+editedClaims (S:=S) (V:=V) (T:=T) oldR new selected csp

def retagCross (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V) (e : F) (safe : ¬v.InEdit e.point.1) : E :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,Classical.byContradiction (fun no => safe (edit.lost_in_edit shrunk e.facing no))⟩

set_option maxHeartbeats 800000 in
theorem FringeInput.left_from_report {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (outside : Opposite (K:=K) tab s.before.bands) (owned : outside.ends⊆ends prior.selections prior.crossings)
    (rows : CandidateTable T) {f : E} (report : EdgeReport s prior v l r false p.point.1 f rows) :
    ∃ (i j : F) (kept : Sites table a (.equality i)) (held : Opposite (K:=K) tab kept.bands) (margin : OwnedMargin (K:=K) tab i j)
      (w : i.point.1<j.point.1) (shape : p=.equality j),
      (shape ▸ s.before)=kept.append (.step (.reverse i j w margin.negative) (.done _)) ∧ s.before.bands=kept.bands++[SiteBand.reversed (.equality i) (.equality j)] ∧
      outside.blocks=held.blocks++[margin.block] ∧ outside.energy=held.energy+margin.cells.energy ∧ outside.ends=held.ends∪margin.cells.ends ∧ l.1∈Ioo margin.lo.point.1 margin.hi.point.1 ∧
      Nonempty (ClosedOpen v margin false f rows all.selected (prior.selections.image PointCertificate.origin) p.point.1 q.point.1) := by
  obtain ⟨old,shield,saved,u,c,guardCol,inside,hit,ss,cf,sm,_,core,bill⟩ := report
  obtain ⟨i,j,kept,held,margin,w,shape,atAnchor,bands,blocks,bank,stored,records,eq_,repr⟩ := s.old_left_margin outside (h.edit.old_left_link h.left).1 h.low.1 h.first (inside.1.trans_eq guardCol)
  have same : old=margin.hi := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality old) (a₂:=.equality margin.hi) (guardCol.trans ((congrArg (fun z : Old => z.point.1) shape).trans (congrArg Prod.fst margin.stop).symm)))
  subst old
  let wing : ReverseWing v V T l r false := ⟨h.edit,h.left,h.right⟩
  have gp := Finset.union_comm S T ▸ h.gp
  obtain ⟨side,rest,source,short,energy,orig⟩ := wing.left_margin margin.start margin.stop atAnchor inside.2 margin.cells shield u ss.symm saved rows h.oldGP h.oldDis gp h.dis.symm h.cuts h.rev margin.negative h.shrink (stored.trans owned) sm h.reverseApart h.reverseSpaced
  have cuts (k : Shortcut) (m : k∈K) := (h.rev k m).shrink h.shrink (Subset.rfl : upperClosure S⊆_)
  have model := model_between gp h.dis.symm cuts u.rays.vertex.1 c.inner (selected_span u) (cf ▸ f.span_pair f ⟨le_rfl,le_rfl⟩)
  let fee (forward _new : Finset Point) (csp : ℕ) := saved.cell.energy+(8+csp)*v.fresh.length+368+2*intervalWeight S (phaseDrop S V T all.selected forward csp) p.point.1 q.point.1
  obtain ⟨block,formed,keep,spent,charge⟩ := stitch_left_open side rest ss.symm core model v.fresh.length fee bill
  have oldOutside : i.point.1<l.1 := (congrArg Prod.fst margin.start).symm.trans_lt atAnchor.1
  let outer := retagCross h.edit h.shrink i (fun m => oldOutside.asymm (m.1 l h.left))
  let one : Opposite (K:=K) rows [openBand false outer f] := .reverse outer f (wing.crossing margin.lo atAnchor.1) c margin.start cf block.ready .done
  have ran : ReadOpening v G false margin.block f.point one.blocks block.work := by
    change ReadOpening v G false margin.block f.point [⟨wing.crossing margin.lo atAnchor.1,c,block.ready⟩] block.work
    rw [←cf,formed,spent]
    exact read_left_opening margin side saved source ss rfl short rest core model
  have names : block.ready.origins⊆one.selections.image PointCertificate.origin := one.retains_cells block.ready (by intro z m; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ m)))
  refine ⟨i,j,kept,held,margin,w,eq_,repr,bands,blocks,bank,records,atAnchor,⟨⟨outer,rfl,one,block.work,block.selected,ran,block.kept.trans names,orig ▸ keep.trans names,?_⟩⟩⟩
  intro forward new csp kept_ large
  have paid := charge forward new csp (names.trans kept_) large
  change block.work+(block.ready.energy+0)≤_
  dsimp only [fee] at paid
  omega

theorem FringeInput.left_open {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (outside : Opposite (K:=K) tab s.before.bands) (owned : outside.ends⊆ends prior.selections prior.crossings)
    (rows : CandidateTable T) {bands : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 bands)
    {x : ℝ} {f : E} (placed : .reversed (.cut x) (.equality f)∈bands) :
    ∃ (i j : F) (kept : Sites table a (.equality i)) (held : Opposite (K:=K) tab kept.bands) (margin : OwnedMargin (K:=K) tab i j)
      (w : i.point.1<j.point.1) (shape : p=.equality j),
      (shape ▸ s.before)=kept.append (.step (.reverse i j w margin.negative) (.done _)) ∧ s.before.bands=kept.bands++[SiteBand.reversed (.equality i) (.equality j)] ∧
      outside.blocks=held.blocks++[margin.block] ∧ outside.energy=held.energy+margin.cells.energy ∧ outside.ends=held.ends∪margin.cells.ends ∧ l.1∈Ioo margin.lo.point.1 margin.hi.point.1 ∧
      Nonempty (ClosedOpen v margin false f rows all.selected (prior.selections.image PointCertificate.origin) p.point.1 q.point.1) := by
  obtain ⟨report⟩ := h.open_report rows clean false x f placed
  have eq : x=p.point.1 := (clean.ends _ placed).1 rfl
  subst x
  exact h.left_from_report outside owned rows report


set_option maxHeartbeats 800000 in
theorem FringeInput.right_from_report {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (outside : Opposite (K:=K) tab s.after.bands) (owned : outside.ends⊆ends prior.selections prior.crossings)
    (rows : CandidateTable T) {f : E} (report : EdgeReport s prior v l r true q.point.1 f rows) :
    ∃ (i j : F) (kept : Sites table (.equality j) b) (held : Opposite (K:=K) tab kept.bands) (margin : OwnedMargin (K:=K) tab i j)
      (w : i.point.1<j.point.1) (shape : q=.equality i),
      (shape ▸ s.after)=(Sites.step (.reverse i j w margin.negative) (.done _)).append kept ∧ s.after.bands=[SiteBand.reversed (.equality i) (.equality j)]++kept.bands ∧
      outside.blocks=margin.block::held.blocks ∧ outside.energy=margin.cells.energy+held.energy ∧ outside.ends=margin.cells.ends∪held.ends ∧ r.1∈Ioo margin.lo.point.1 margin.hi.point.1 ∧
      Nonempty (ClosedOpen v margin true f rows all.selected (prior.selections.image PointCertificate.origin) p.point.1 q.point.1) := by
  obtain ⟨old,shield,saved,u,c,guardCol,inside,hit,ss,cf,sm,_,core,bill⟩ := report
  obtain ⟨i,j,kept,held,margin,w,shape,atAnchor,bands,blocks,bank,stored,records,eq_,repr⟩ := s.old_right_margin outside (h.edit.old_right_link h.right).2.1 h.high.2 h.last (guardCol.symm.trans_lt inside.2)
  have same : old=margin.lo := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality old) (a₂:=.equality margin.lo) (guardCol.trans ((congrArg (fun z : Old => z.point.1) shape).trans (congrArg Prod.fst margin.start).symm)))
  subst old
  let wing : ReverseWing v V T l r true := ⟨h.edit,h.left,h.right⟩
  have gp := Finset.union_comm S T ▸ h.gp
  obtain ⟨side,rest,source,short,energy,orig⟩ := wing.right_margin margin.start margin.stop atAnchor inside.1 margin.cells shield u ss.symm saved rows h.oldGP h.oldDis gp h.dis.symm h.cuts h.rev margin.negative h.shrink (stored.trans owned) sm h.reverseApart h.reverseSpaced
  have cuts (k : Shortcut) (m : k∈K) := (h.rev k m).shrink h.shrink (Subset.rfl : upperClosure S⊆_)
  have model := model_between gp h.dis.symm cuts c.inner u.rays.vertex.1 (cf ▸ f.span_pair f ⟨le_rfl,le_rfl⟩) (selected_span u)
  let fee (forward _new : Finset Point) (csp : ℕ) := saved.cell.energy+(8+csp)*v.fresh.length+368+2*intervalWeight S (phaseDrop S V T all.selected forward csp) p.point.1 q.point.1
  obtain ⟨block,formed,keep,spent,charge⟩ := stitch_right_open side rest ss.symm core model v.fresh.length fee bill
  have oldOutside : r.1<j.point.1 := atAnchor.2.trans_eq (congrArg Prod.fst margin.stop)
  let outer := retagCross h.edit h.shrink j (fun m => oldOutside.asymm (m.2 r h.right))
  let one : Opposite (K:=K) rows [openBand true outer f] := .reverse f outer c (wing.crossing margin.hi atAnchor.2) cf margin.stop block.ready .done
  have ran : ReadOpening v G true margin.block f.point one.blocks block.work := by
    change ReadOpening v G true margin.block f.point [⟨c,wing.crossing margin.hi atAnchor.2,block.ready⟩] block.work
    rw [←cf,formed,spent]
    exact read_right_opening margin side saved source ss rfl short rest core model
  have names : block.ready.origins⊆one.selections.image PointCertificate.origin := one.retains_cells block.ready (by intro z m; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ m)))
  refine ⟨i,j,kept,held,margin,w,eq_,repr,bands,blocks,bank,records,atAnchor,⟨⟨outer,rfl,one,block.work,block.selected,ran,block.kept.trans names,orig ▸ keep.trans names,?_⟩⟩⟩
  intro forward new csp kept_ large
  have paid := charge forward new csp (names.trans kept_) large
  change block.work+(block.ready.energy+0)≤_
  dsimp only [fee] at paid
  omega

theorem FringeInput.right_open {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (outside : Opposite (K:=K) tab s.after.bands) (owned : outside.ends⊆ends prior.selections prior.crossings)
    (rows : CandidateTable T) {bands : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 bands)
    {x : ℝ} {f : E} (placed : .reversed (.equality f) (.cut x)∈bands) :
    ∃ (i j : F) (kept : Sites table (.equality j) b) (held : Opposite (K:=K) tab kept.bands) (margin : OwnedMargin (K:=K) tab i j)
      (w : i.point.1<j.point.1) (shape : q=.equality i),
      (shape ▸ s.after)=(Sites.step (.reverse i j w margin.negative) (.done _)).append kept ∧ s.after.bands=[SiteBand.reversed (.equality i) (.equality j)]++kept.bands ∧
      outside.blocks=margin.block::held.blocks ∧ outside.energy=margin.cells.energy+held.energy ∧ outside.ends=margin.cells.ends∪held.ends ∧ r.1∈Ioo margin.lo.point.1 margin.hi.point.1 ∧
      Nonempty (ClosedOpen v margin true f rows all.selected (prior.selections.image PointCertificate.origin) p.point.1 q.point.1) := by
  obtain ⟨report⟩ := h.open_report rows clean true x f placed
  have eq : x=q.point.1 := (clean.ends _ placed).2 rfl
  subst x
  exact h.right_from_report outside owned rows report

end DCH.Merger.Historical
