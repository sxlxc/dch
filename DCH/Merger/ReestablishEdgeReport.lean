module

public import DCH.Merger.ReestablishFringeInput
public import DCH.Merger.ReestablishPaidOpen
import Mathlib.Tactic

/-! Recover the saved opening from an inward guard independently of
its post-edit polarity. A paid edge report includes the concrete opening
state, new shield, replayed run, and all participating event charges. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex OracleArray
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "F" => EdgeEquality S V G
local notation "Rev" => EdgeEquality V S K
local notation "E" => EdgeEquality S T G
local notation "C" => PointCertificate V S K
local notation "N" => PointCertificate T S K
local notation "X" => EdgeEquality T S K
local notation "D" => discretize S K
local notation "U" => discretize T G

theorem Sites.inward_opening {a b p : Old} (sites : Sites table a b) (prior : Opposite (K:=K) tab sites.bands)
    {d : Bool} {z : Point} {tip : ℝ} (source : z∈upperVertices V) (range : z.1∈Icc a.point.1 b.point.1)
    (choice : Choice d sites.certs sites.equalities z.1 tip p) (inner : key d z.1<key d p.point.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (rev : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)) :
    ∃ (e : F) (old : Rev) (shield : C), p=.equality e ∧ old.point=e.point ∧ key d e.point.1∈Ioo (key d z.1) (key d tip) ∧
      .selected shield∈prior.ends ∧ .equality old∈prior.ends ∧ Nonempty (OpenAt d tab old shield) := by
  cases choice with
  | outside near _ => exact (inner.not_ge ((owner_before d p).trans near.2.1)).elim
  | inside e _ arc near neg =>
    obtain ⟨_,_,el,er,_,lo,hi,_,nl,nr,⟨i,im,em,_,oldL⟩,j,jm,fm,_,oldR⟩ := sites.boundary_splitters_named prior source range (lt_of_not_ge neg) gp dis cuts rev
    cases d
    · obtain rfl := equality_unique near nr
      exact ⟨_,er,j,rfl,hi,arc,jm,fm,oldR⟩
    · obtain rfl := equality_unique near nl
      exact ⟨_,el,i,rfl,lo,arc,im,em,oldL⟩

structure EdgeReport {a b p q : Old} {all : Sites table a b} (part : all.Local p q) (prior : Opposite (K:=K) tab all.bands)
    (v : SpliceView) (l r : Point) (d : Bool) (x : ℝ) (f : E) (rows : CandidateTable T) where
  old : Rev
  shield : C
  saved : OpenAt d tab old shield
  sel : N
  cross : X
  column : old.point.1=x
  position : if d then old.point.1∈Ioo v.old.1 r.1 else old.point.1∈Ioo l.1 v.old.1
  newInside : cross.point.1∈Ioo l.1 r.1
  origin : sel.origin=shield.origin
  point : cross.point=f.point
  present : shield∈prior.selections
  live : old∈prior.crossings
  log : OpenLog rows (openStart d sel cross) (openStop d sel cross) (v.extensionSlice d rows (OpenAt.rows d saved).first (OpenAt.rows d saved).past cross.point.1)
  paid : ∀ forward new csp, log.ready.origins⊆new → 37≤csp →
      v.fresh.length+log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤
        sliceCredit (OpenAt.rows d saved)+(8+csp)*v.fresh.length+368+
        2*intervalWeight S (phaseDrop S V T all.selected forward csp) p.point.1 q.point.1+
        editedClaims (S:=S) (V:=V) (T:=T) (prior.selections.image PointCertificate.origin) new (PhaseEvent.selections log.events) csp

theorem FringeInput.open_report {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (rows : CandidateTable T) {bands : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 bands)
    (d : Bool) (x : ℝ) (f : E) (placed : (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈bands) :
    Nonempty (EdgeReport s prior v l r d x f rows) := by
  obtain ⟨old,shield,saved,sel,c,col,arc,inside,orig,pt,sm,om,log,bill⟩ := Sites.paid_open_at s prior h.edit h.left h.right h.low h.high h.first h.last h.oldGP h.oldDis h.gp h.dis h.cuts h.rev h.shrink h.domain h.owners h.owned h.separate h.apart h.spaced h.reverseApart h.reverseSpaced h.marks h.belongs clean d x f placed rows
  exact ⟨⟨old,shield,saved,sel,c,col,arc,inside,orig,pt,sm,om,log,bill⟩⟩

end DCH.Merger.Historical
