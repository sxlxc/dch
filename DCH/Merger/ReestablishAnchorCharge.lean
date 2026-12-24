module

public import DCH.Merger.ReestablishAnchorRun
public import DCH.Merger.ReestablishOpenCredit
import Mathlib.Tactic

/-! Bound the work on the outward cell incident to a selected replacement
anchor by old spacing and the phase drops of its actual new selections. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex OracleArray
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable V} {rows : CandidateTable T}
variable {v : SpliceView} {l r : Point} {d : Bool}
local notation "Old" => SiteEnd V S K
local notation "New" => SiteEnd T S K
local notation "C" => PointCertificate V S K
local notation "Xc" => EdgeEquality V S K
local notation "D" => discretize S K

private theorem named {p : Old} {Q : Finset C} {X : Finset Xc} (h : p∈ends Q X) {c : C} (m : c∈p.names) : c∈Q := by
  cases p with
  | equality => simp [SiteEnd.names] at m
  | selected a => exact (show c=a by simpa [SiteEnd.names] using m) ▸ selected_mem h

private theorem names_have_origin {p : Old} {c : C} (m : c∈p.names) : c.origin=p.point := by
  cases p with
  | equality => simp [SiteEnd.names] at m
  | selected a => exact congrArg PointCertificate.origin (by simpa [SiteEnd.names] using m : c=a)

private theorem names_have_exits {p : Old} {c : C} (m : c∈p.names) : c.left=p.toLeft ∧ c.right=p.toRight := by
  cases p with
  | equality => simp [SiteEnd.names] at m
  | selected a =>
    obtain rfl : c=a := by simpa [SiteEnd.names] using m
    exact ⟨rfl,rfl⟩

private theorem both_named {p q : Old} {Q : Finset C} {X : Finset Xc} (pi : p∈ends Q X) (qi : q∈ends Q X) (c : C) (h : c∈p.names++q.names) : c∈Q :=
  (List.mem_append.mp h).elim (named pi) (named qi)

theorem anchor_columns {p q : Old} (arc : Archived tab p q) (model : RoofSite V S D K p.point.1 q.point.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (cuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    {Q : Finset C} {X : Finset Xc} (pi : p∈ends Q X) (qi : q∈ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) {x y : ℝ} (lo : p.point.1≤x) (hi : y≤q.point.1) :
    closedColumns (UpperChain D) x y≤16 := by
  obtain ⟨zone,noEq⟩ := outer_gap arc model gp dis formerCuts cuts
  have owners : (fields Q X).filter (fun z => z.1∈Ioo p.point.1 q.point.1)⊆{p.toRight,q.toLeft} := by
    intro z mem
    obtain ⟨hit,inside⟩ := Finset.mem_filter.mp mem
    obtain ⟨c,chosen,out⟩ := arc.marker_owner (both_named pi qi) apart (fun e _ => noEq e) z hit inside
    rcases List.mem_append.mp chosen with left|right
    · have exits := names_have_exits left
      have same := names_have_origin left
      rcases out with rfl|rfl
      · exact (inside.1.not_ge (c.origin_mem.1.trans_eq (congrArg Prod.fst same))).elim
      · simp [exits.2]
    · have exits := names_have_exits right
      have same := names_have_origin right
      rcases out with rfl|rfl
      · simp [exits.1]
      · exact (inside.2.not_ge ((congrArg Prod.fst same).symm.trans_le c.origin_mem.2)).elim
  have card := (Finset.card_le_card owners).trans (Finset.card_insert_le p.toRight {q.toLeft})
  simp only [Finset.card_singleton] at card
  have op := SpliceView.density_columns_on spaced _ _ zone (brackets pi).1 (brackets qi).2
  unfold SpliceView.markerCount at op
  have oc := closed_open_columns (UpperChain D) (upperChain_increasing D) p.point.1 q.point.1
  have sub (A : List Point) : closedColumns A x y≤closedColumns A p.point.1 q.point.1 := by
    induction A with
    | nil => rfl
    | cons z A ih => simp only [closedColumns,List.countP_cons,decide_eq_true_eq,mem_Icc] at ih ⊢; split_ifs <;> grind
  have cmp := sub (UpperChain D)
  omega

theorem EventList.anchor_bank {p q : Old} {p' q' : New} (w : ReverseWing v V T l r d)
    (hp : ReverseWing.OnWing (d:=d) (l:=l) (r:=r) p.point.1) (hq : ReverseWing.OnWing (d:=d) (l:=l) (r:=r) q.point.1)
    (u : SameSourceEnd p p') (z : SameSourceEnd q q') (arc : Archived tab p q) {events : List (PhaseEvent T S K)} (ordered : EventList (sharpWindows T D) p' q' events) (ready : HeldSites rows p' q') (kept : PhaseEvent.selections events⊆ready.origins)
    (model : RoofSite T S D K p'.point.1 q'.point.1) {Q : Finset C} {X : Finset Xc} (pi : p∈ends Q X) (qi : q∈ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (new : Finset Point) (keep : ready.origins⊆new) (csp : ℕ) :
    let sel := PhaseEvent.selections events
    csp*sel.card=∑ a∈sel∩V, ((phase V S (Q.image PointCertificate.origin) a).credit csp-(phase T S new a).credit csp) := by
  let sel := PhaseEvent.selections events
  have facts (a : Point) (m : a∈sel) : a∈V ∧ a∈T ∧ a∈interior (upperClosure S) ∧ a∉Q.image PointCertificate.origin := by
    obtain ⟨vtx,inside,rng⟩ := ordered.streak_origin ready model m
    have range : a.1∈Ioo p.point.1 q.point.1 := u.point ▸ z.point ▸ rng
    have mem : a∈closedPart (UpperChain T) p.point.1 q.point.1 := List.mem_filter.mpr ⟨mem_upperChain.mpr vtx,decide_eq_true (Ioo_subset_Icc_self range)⟩
    rw [w.closed_part _ _ hp hq] at mem
    refine ⟨upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp mem).1),upperVertices_subset _ vtx,inside,?_⟩
    rintro hit
    obtain ⟨c,cm,rfl⟩ := Finset.mem_image.mp hit
    rcases List.mem_append.mp (arc.no_selection (both_named pi qi) apart c cm (Ioo_subset_Icc_self range)) with lc|rc
    · exact range.1.ne (congrArg Prod.fst (names_have_origin lc).symm)
    · exact range.2.ne (congrArg Prod.fst (names_have_origin rc))
  have all : sel∩V=sel := Finset.inter_eq_left.mpr (fun a m => (facts a m).1)
  change csp*sel.card=∑ a∈sel∩V, _
  rw [all]
  calc
    _ = ∑ _a∈sel,csp := by simp [Nat.mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a m
      obtain ⟨ov,nv,inside,no⟩ := facts a m
      have has := keep (kept m)
      simp only [phase,ov,nv,inside,has,no,not_true_eq_false,↓reduceIte,Phase.credit]
      omega

theorem AnchorLog.selection_bank {p q : Old} {p' q' : New} (w : ReverseWing v V T l r d)
    (hp : ReverseWing.OnWing (d:=d) (l:=l) (r:=r) p.point.1) (hq : ReverseWing.OnWing (d:=d) (l:=l) (r:=r) q.point.1)
    (u : SameSourceEnd p p') (z : SameSourceEnd q q') (arc : Archived tab p q) {full : Slice (SiteInput T)} (log : AnchorLog rows p' q' full)
    (model : RoofSite T S D K p'.point.1 q'.point.1) {Q : Finset C} {X : Finset Xc} (pi : p∈ends Q X) (qi : q∈ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (new : Finset Point) (keep : log.ready.origins⊆new) (csp : ℕ) :
    let sel := PhaseEvent.selections log.events
    csp*sel.card=∑ a∈sel∩V, ((phase V S (Q.image PointCertificate.origin) a).credit csp-(phase T S new a).credit csp) := by
  exact EventList.anchor_bank w hp hq u z arc log.ordered log.ready log.kept model pi qi apart new keep csp

theorem ReverseWing.paid_anchor {p q : Old} {p' q' : New} (w : ReverseWing v V T l r d)
    (hp : ReverseWing.OnWing (d:=d) (l:=l) (r:=r) p.point.1) (hq : ReverseWing.OnWing (d:=d) (l:=l) (r:=r) q.point.1)
    (u : SameSourceEnd p p') (z : SameSourceEnd q q') (arc : Archived tab p q) (rows : CandidateTable T)
    (old : RoofSite V S D K p.point.1 q.point.1) (model : RoofSite T S D K p'.point.1 q'.point.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (cuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) {Q : Finset C} {X : Finset Xc} (pi : p∈ends Q X) (qi : q∈ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) :
    let full := rebase (d:=d) (v:=v) rows arc.saved.rows
    ∃ log : AnchorLog rows p' q' full, ReusesSearch p q arc.saved full log.query.start ∧
      ∀ (new : Finset Point) (csp : ℕ), log.ready.origins⊆new → 37≤csp →
      let sel := PhaseEvent.selections log.events
      log.work+log.ready.energy+(log.events.map (PhaseEvent.work (sharpWindows T D))).sum ≤ arc.cell.energy+34+
        ∑ a∈sel∩V, ((phase V S (Q.image PointCertificate.origin) a).credit csp-(phase T S new a).credit csp) := by
  obtain ⟨log,reuse,_,work⟩ := w.adjust hp hq u z arc rows old model gp dis cuts shrunk
  refine ⟨log,reuse,?_⟩
  intro new csp keep large
  have pl : p'.point.1≤p'.toRight.1 := by cases p' with | equality => rfl | selected c => exact c.origin_mem.2
  have qr : q'.toLeft.1≤q'.point.1 := by cases q' with | equality => rfl | selected c => exact c.origin_mem.1
  have count := anchor_columns arc old gp dis formerCuts cuts pi qi apart spaced ((congrArg Prod.fst u.point).trans_le pl) (qr.trans_eq (congrArg Prod.fst z.point).symm)
  have bank := log.selection_bank w hp hq u z arc model pi qi apart new keep csp
  have le := Nat.mul_le_mul_right (PhaseEvent.selections log.events).card large
  dsimp only at bank ⊢
  omega

end DCH.Merger.Historical
