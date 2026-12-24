module

public import DCH.Merger.ReestablishOpenEnds
public import DCH.Merger.SearchRankedTrace
public import DCH.Merger.ReestablishCertificatePair
public import DCH.Merger.ReestablishWindowImage
import Mathlib.Tactic

/-! Publish a repaired window between unchanged forward and reverse
archives. Its reverse budget includes the exact retained phase-II core
energy, so the core's splitters are charged only once. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G

/-- The first phase emits a stream of bands. An inward guard adds
one reversed margin on its side. Its inner end is a retained equality
or the cut left by a lost one. -/
structure BandMargins (S T : Finset Point) (G : Finset Shortcut) where
  left : Option (EdgeEquality S T G × ReverseEnd S T G)
  right : Option (ReverseEnd S T G × EdgeEquality S T G)

def BandMargins.front (m : BandMargins S T G) : List (SiteBand S T G) :=
  match m.left with
  | none => []
  | some (e,r) => [.reversed (.equality e) r]

def BandMargins.back (m : BandMargins S T G) : List (SiteBand S T G) :=
  match m.right with
  | none => []
  | some (l,e) => [.reversed l (.equality e)]

def BandMargins.close (m : BandMargins S T G) (raw : List (SiteBand S T G)) :=
  SiteBand.fuse (m.front++raw++m.back)

/-- Keep the provenance of both padding records. The outside contact is
the old saved one. The inside contact comes from classifying the actual
first or last endpoint of the traversal. -/
def BandMargins.Left (m : BandMargins S T G) : {x y : Old} → Margin x y → Prop
  | _,_,.same _ => m.left=none
  | _,_,.inverted i j .. =>
    ∃(e : EdgeEquality S T G) (v : Updated T U G (.equality j)),
      e.point=i.point ∧ m.left=some (e,v.reverseEnd)

def BandMargins.Right (m : BandMargins S T G) : {x y : Old} → Margin x y → Prop
  | _,_,.same _ => m.right=none
  | _,_,.inverted i j .. =>
    ∃(e : EdgeEquality S T G) (v : Updated T U G (.equality i)),
      e.point=j.point ∧ m.right=some (v.reverseEnd,e)

def ClosedFrom {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    (w : Expanded s) (raw out : List (SiteBand S T G)) : Prop :=
  ∃ m : BandMargins S T G,out=m.close raw ∧ m.Left w.left ∧ m.Right w.right

/-- The inner guard comparison decides whether to take one extra old
link. These two tests recover the exterior endpoints from the guard
addresses, before we know anything about the repaired interval. -/
def Expanded.Reached {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    (w : Expanded s) (l r : Point) : Prop :=
  (w.low=p ∨ l.1<p.point.1) ∧ (w.high=q ∨ q.point.1<r.1)

structure WindowResult (v : SpliceView) {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (prior : Opposite (K:=K) oldTab all.bands)
    (rows : CandidateTable T) (l r : Point) (raw : List (SiteBand S T G)) (blocks : List (HeldSegment S K rows)) (origins : Finset Point) (saved counted : ℕ) (fee : ℕ→ℕ) (weight : ℕ) where
  start : New
  stop_ : New
  forward : Sites table start stop_
  reverse : Opposite (K:=K) rows forward.bands
  work : ℕ
  selected : Finset Point
  source : start.point=a.point ∧ stop_.point=b.point
  marks : forward.selected=(all.selected\s.live.selected)∪origins
  trace : LocatedTrace v p.point q.point prior.blocks (SiteBand.fuse raw) blocks reverse.blocks work s.before.spans s.after.spans
  within : blocks <:+: reverse.blocks
  stored : forward.energy=s.before.energy+saved+s.after.energy
  kept : selected⊆reverse.selections.image PointCertificate.origin
  survived : ∀ z∈T, z∈prior.selections.image PointCertificate.origin → z∈reverse.selections.image PointCertificate.origin
  patch : ArchivePatch s forward raw.length
  bracket : patch.old.low.point.1<l.1 ∧ r.1<patch.old.high.point.1
  reached : patch.old.Reached l r
  closed : ClosedFrom patch.old raw patch.window.live.bands
  paid : ∀ csp, 37≤csp → work+reverse.energy≤prior.energy+counted+fee csp+
    weight*intervalWeight S (phaseDrop S V T all.selected forward.selected csp) p.point.1 q.point.1+
    editedClaims (S:=S) (V:=V) (T:=T) (prior.selections.image PointCertificate.origin) (reverse.selections.image PointCertificate.origin) selected csp

theorem FringeInput.width {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) : p.point.1<q.point.1 :=
  (h.first.bound (h.edit.old_left_link h.left).2.2.1).trans (neg_lt_neg_iff.mp (h.last.bound (neg_lt_neg (h.edit.old_right_link h.right).2.2.1)))

theorem FringeInput.retained_left {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (far : p.toRight.1≤l.1) (model : RoofSite S T U G a.point.1 b.point.1) :
    p.point.1<l.1 ∧ roof (UpperChain S) p.point.1≤roof (UpperChain U) p.point.1 := by
  have pos : p.point.1∈Icc p.point.1 q.point.1 := ⟨le_rfl,h.width.le⟩
  have neq := guard_distinct p l (h.edit.old_left_link h.left).1 (span_before h.shrink (h.domain _ pos).2) h.oldGP h.oldDis h.cuts
  have saved := (s.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart).1 far p s.before.last_record
  have upper := (model.restrict s.before.order s.after.order).endpoint_height (retype h.edit h.shrink p saved) (by simpa only [retype_point] using pos)
  exact ⟨lt_of_le_of_ne ((owner_before false p).trans far) neq,by simpa only [retype_point] using upper⟩

theorem FringeInput.retained_right {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (far : r.1≤q.toLeft.1) (model : RoofSite S T U G a.point.1 b.point.1) :
    r.1<q.point.1 ∧ roof (UpperChain S) q.point.1≤roof (UpperChain U) q.point.1 := by
  have pos : q.point.1∈Icc p.point.1 q.point.1 := ⟨h.width.le,le_rfl⟩
  have neq := guard_distinct q r (h.edit.old_right_link h.right).2.1 (span_before h.shrink (h.domain _ pos).2) h.oldGP h.oldDis h.cuts
  have saved := (s.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart).2 far q List.mem_cons_self
  have upper := (model.restrict s.before.order s.after.order).endpoint_height (retype h.edit h.shrink q saved) (by simpa only [retype_point] using pos)
  exact ⟨lt_of_le_of_ne (far.trans (neg_le_neg_iff.mp (owner_before true q))) neq.symm,by simpa only [retype_point] using upper⟩

theorem FringeInput.publish_window {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) (w : Expanded s) (head : Opposite (K:=K) oldTab w.front.bands) (tail : Opposite (K:=K) oldTab w.back.bands)
    (low : w.low.toRight.1≤l.1) (hi : r.1≤w.high.toLeft.1) (pre : w.low.point.1<l.1) (post : r.1<w.high.point.1)
    (reached : w.Reached l r) (model : RoofSite S T U G a.point.1 b.point.1) {x y : New} (middle : Sites table x y) (start : x.point.1=w.low.point.1) (stop_ : y.point.1=w.high.point.1)
    {raw : List (SiteBand S T G)} (count : middle.records.length≤raw.length+2) (closed : ClosedFrom w raw middle.bands)
    (part : Opposite (K:=K) rows middle.bands) {blocks : List (HeldSegment S K rows)}
    (contained : blocks <:+: part.blocks) (work : ℕ)
    (trace : MiddleTrace v p.point q.point prior.blocks (SiteBand.fuse raw) blocks part.blocks work)
    (detached : Detached v p.point q.point prior.blocks head.blocks tail.blocks) (selected : Finset Point) (kept : selected⊆part.selections.image PointCertificate.origin)
    (covers : ∀ u∈T, u∈prior.selections.image PointCertificate.origin → u∈head.selections.image PointCertificate.origin ∨ u∈part.selections.image PointCertificate.origin ∨ u∈tail.selections.image PointCertificate.origin)
    (counted : ℕ) (fee : ℕ→ℕ) (weight : ℕ) (charge : ∀ forward new csp, part.selections.image PointCertificate.origin⊆new → 37≤csp →
      work+(head.energy+part.energy+tail.energy)≤prior.energy+counted+fee csp+weight*intervalWeight S (phaseDrop S V T all.selected forward csp) p.point.1 q.point.1+editedClaims (S:=S) (V:=V) (T:=T) (prior.selections.image PointCertificate.origin) new selected csp) :
    Nonempty (WindowResult v s prior rows l r raw blocks middle.selected middle.energy counted fee weight) := by
  obtain ⟨first,last⟩ := w.localPart.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart
  obtain ⟨a',b',front,back,rev,aa,bb,_,_,initial,frontKeys,backKeys,frontSlots,backSlots,energy,names,bill,_,within,orig⟩ := w.localPart.publish_framed h.edit h.left h.right h.shrink (first low) (last hi) pre post model middle start stop_ head tail part
  let forward := front.append (middle.append back)
  have keptCore : part.selections.image PointCertificate.origin⊆rev.selections.image PointCertificate.origin := orig ▸ Finset.subset_union_left.trans Finset.subset_union_right
  refine ⟨⟨a',b',forward,rev,work,selected,⟨aa,bb⟩,by simpa only [w.selected] using names,trace.locate detached within
      (w.positions head tail h.left h.right pre post reached.1 reached.2),contained.trans within.sub,by simpa only [w.energies.1,w.energies.2] using energy,kept.trans keptCore,?_,
    ⟨w,x,y,⟨front,middle,back,rfl⟩,start,stop_,
      stable_owner_of_column h.edit h.shrink _ (first low _ w.front.last_record) _ start,
      stable_owner_of_column h.edit h.shrink _ (last hi _ List.mem_cons_self) _ stop_,initial,frontKeys,backKeys,frontSlots,backSlots,count⟩,⟨pre,post⟩,reached,closed,?_⟩⟩
  · intro z now old
    rcases covers z now old with head|here|tail
    · exact orig ▸ Finset.mem_union_left _ head
    · exact keptCore here
    · exact orig ▸ Finset.mem_union_right _ (Finset.mem_union_right _ tail)
  · intro csp large
    rw [bill]
    exact charge forward.selected _ csp keptCore large

end DCH.Merger.Historical
