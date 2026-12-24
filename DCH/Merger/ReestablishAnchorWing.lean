module

public import DCH.Merger.ReestablishWingPieces
import Mathlib.Tactic

/-! Publish either whole retained side of an inward guard. The old boundary
cell may contain an ordinary splitter or a suspended join. All its former
selected vertices survive, and new selections lie strictly on this side. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd V S K
local notation "New" => SiteEnd T S K
local notation "C" => PointCertificate V S K
local notation "Xc" => EdgeEquality V S K
local notation "D" => discretize S K
local notation "W" => sharpWindows T D

/-- The splice unlinks one cell adjacent to a shield. All other
resident cursor fields are a frame for this operation. -/
inductive WingTrace (v : SpliceView) {tab : CandidateTable V} {rows : CandidateTable T} :
    Bool → {p q : Old} → HeldSites tab p q → {p' q' : New} → HeldSites rows p' q' → ℕ → List (PhaseEvent T S K) → Prop
  | left {p m q : Old} {p' m' q' : New}
      (head : HeldSites tab p m) (c : HeldCell tab m q)
      (front : HeldSites rows p' m') (result : HeldSites rows m' q')
      (same : ReverseWing.tokens front=ReverseWing.tokens head) {n es}
      (action : AnchorAction v false rows c m' q' result n es)
      (bound : closedColumns (UpperChain D) m'.point.1 q'.point.1≤16)
      (ordered : EventList W m' q' es)
      (model : RoofSite T S D K m'.point.1 q'.point.1) (width : m'.point.1<q'.point.1) :
      WingTrace v false (head.append (.step c (.done _))) (front.append result) n es
  | right {p m q : Old} {p' m' q' : New}
      (c : HeldCell tab p m) (tail : HeldSites tab m q)
      (result : HeldSites rows p' m') (back : HeldSites rows m' q')
      (same : ReverseWing.tokens back=ReverseWing.tokens tail) {n es}
      (action : AnchorAction v true rows c p' m' result n es)
      (bound : closedColumns (UpperChain D) p'.point.1 m'.point.1≤16)
      (ordered : EventList W p' m' es)
      (model : RoofSite T S D K p'.point.1 m'.point.1) (width : p'.point.1<m'.point.1) :
      WingTrace v true (.step c tail) (result.append back) n es

structure WingResult (v : SpliceView) (d : Bool) {p q : Old} {tab : CandidateTable V} (s : HeldSites tab p q) (p' q' : New) (rows : CandidateTable T) (Q : Finset C) where
  ready : HeldSites rows p' q'
  work : ℕ
  events : List (PhaseEvent T S K)
  action : WingTrace v d s ready work events
  retained : s.origins⊆ready.origins
  kept : PhaseEvent.selections events⊆ready.origins
  inside : ∀ x∈PhaseEvent.selections events, x.1∈Ioo p.point.1 q.point.1
  paid : ∀ (new : Finset Point) (csp : ℕ), ready.origins⊆new → 37≤csp →
    let sel := PhaseEvent.selections events
    work+ready.energy+(events.map (PhaseEvent.work W)).sum≤s.energy+49+
      ∑ a∈sel∩V, ((phase V S (Q.image PointCertificate.origin) a).credit csp-(phase T S new a).credit csp)

theorem ReverseWing.left_archive {p q : Old} {q' : New} (w : ReverseWing v V T l r false)
    (hp : p.point.1<l.1) (hq : q.point.1≤l.1) (updated : SameSourceEnd q q') {tab : CandidateTable V} (s : HeldSites tab p q)
    (width : p.point.1<q.point.1) (rows : CandidateTable T) (old : RoofSite V S D K p.point.1 q.point.1)
    (model : RoofSite T S D K p.point.1 q.point.1) (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (cuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) {Q : Finset C} {X : Finset Xc} (stored : s.ends⊆ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) :
    Nonempty (WingResult v false s (w.endpoint p hp) q' rows Q) := by
  obtain ⟨m,head,c,repr,cm,_,cost,names⟩ := s.peel_last width
  have mid : m.point.1<l.1 := c.order.1.trans_le hq
  let m' := w.endpoint m mid
  have at_ : SameSourceEnd m m' := w.same_end m mid
  have live : RoofSite T S D K m'.point.1 q'.point.1 := by rw [←at_.point,←updated.point]; exact model.restrict head.order le_rfl
  obtain ⟨tail,n,es,ran,bound,ordered,keep,bill⟩ := w.adjust_cell (p:=m) (q:=q) (p':=m') (q':=q') mid.le hq at_ updated c rows (old.restrict head.order le_rfl) live gp dis formerCuts cuts shrunk (stored cm) (stored s.last_end) apart spaced
  obtain ⟨front,same,bank,marks⟩ := w.sites_marks hp mid head rows
  let out := front.append tail
  have sum := front.append_energy tail
  have merged := front.append_origins tail
  have nextWidth : m'.point.1<q'.point.1 := (congrArg Prod.fst at_.point).symm.trans_lt (c.order.1.trans_eq (congrArg Prod.fst updated.point))
  obtain ⟨low,high⟩ := tail.terminal_origins nextWidth
  rw [←at_.origins] at low
  rw [←updated.origins] at high
  have right : tail.origins⊆out.origins := merged ▸ Finset.subset_union_right
  refine ⟨⟨out,n,es,by rw [repr]; exact .left head c front tail same ran bound ordered live nextWidth,?_,keep.trans right,?_,?_⟩⟩
  · rw [names]
    exact Finset.union_subset (Finset.union_subset (marks ▸ (merged ▸ Finset.subset_union_left)) (low.trans right)) (high.trans right)
  · intro x hit
    obtain ⟨_,_,inside⟩ := ordered.streak_origin tail live hit
    rw [←at_.point,←updated.point] at inside
    exact ⟨head.order.trans_lt inside.1,inside.2⟩
  · intro new csp kept large
    have charge := bill new csp (right.trans kept) large
    rw [cost]
    change n+(front.append tail).energy+_≤_
    rw [sum,bank]
    dsimp only at charge
    omega

theorem ReverseWing.right_archive {p q : Old} {p' : New} (w : ReverseWing v V T l r true)
    (hp : r.1≤p.point.1) (hq : r.1<q.point.1) (updated : SameSourceEnd p p') {tab : CandidateTable V} (s : HeldSites tab p q)
    (width : p.point.1<q.point.1) (rows : CandidateTable T) (old : RoofSite V S D K p.point.1 q.point.1)
    (model : RoofSite T S D K p.point.1 q.point.1) (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (cuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) {Q : Finset C} {X : Finset Xc} (stored : s.ends⊆ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) :
    Nonempty (WingResult v true s p' (w.endpoint q hq) rows Q) := by
  obtain ⟨m,c,tail,repr,cm,_,cost,names⟩ := s.peel_first width
  have mid : r.1<m.point.1 := hp.trans_lt c.order.1
  let m' := w.endpoint m mid
  have at_ : SameSourceEnd m m' := w.same_end m mid
  have live : RoofSite T S D K p'.point.1 m'.point.1 := by rw [←at_.point,←updated.point]; exact model.restrict le_rfl tail.order
  obtain ⟨front,n,es,ran,bound,ordered,keep,bill⟩ := w.adjust_cell (p:=p) (q:=m) (p':=p') (q':=m') hp mid.le updated at_ c rows (old.restrict le_rfl tail.order) live gp dis formerCuts cuts shrunk (stored s.first_end) (stored cm) apart spaced
  obtain ⟨back,same,bank,marks⟩ := w.sites_marks mid hq tail rows
  let out := front.append back
  have sum := front.append_energy back
  have merged := front.append_origins back
  have nextWidth : p'.point.1<m'.point.1 := (congrArg Prod.fst updated.point).symm.trans_lt (c.order.1.trans_eq (congrArg Prod.fst at_.point))
  obtain ⟨low,high⟩ := front.terminal_origins nextWidth
  rw [←updated.origins] at low
  rw [←at_.origins] at high
  have left : front.origins⊆out.origins := merged ▸ Finset.subset_union_left
  refine ⟨⟨out,n,es,by rw [repr]; exact .right c tail front back same ran bound ordered live nextWidth,?_,keep.trans left,?_,?_⟩⟩
  · rw [names]
    exact Finset.union_subset (Finset.union_subset (low.trans left) (high.trans left)) (marks ▸ (merged ▸ Finset.subset_union_right))
  · intro x hit
    obtain ⟨_,_,inside⟩ := ordered.streak_origin front live hit
    rw [←at_.point,←updated.point] at inside
    exact ⟨inside.1,inside.2.trans_le tail.order⟩
  · intro new csp kept large
    have charge := bill new csp (left.trans kept) large
    rw [cost]
    change n+(front.append back).energy+_≤_
    rw [sum,bank]
    dsimp only at charge
    omega

end DCH.Merger.Historical
