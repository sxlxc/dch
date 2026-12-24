module

public import DCH.Merger.ReestablishConsumeOpen
public import DCH.Merger.ReestablishPaidJoin
import Mathlib.Tactic

/-! A one-sided extension selects old pivots from only one saved open
cell. Every other pivot belongs to the fresh prefix or suffix of the
packet. The old wing has constant outer scan cost. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "C" => PointCertificate V S K
local notation "Rev" => EdgeEquality V S K
local notation "New" => PointCertificate T S K
local notation "Cross" => EdgeEquality T S K
local notation "U" => discretize T G
local notation "D" => discretize S K

theorem open_selection_bank {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (d : Bool) (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (s : New) (c : Cross) (same : s.origin=shield.origin)
    (edge : if d then old.point.1∈Ioo v.old.1 r.1 else old.point.1∈Ioo l.1 v.old.1) (hit : c.point.1∈Ioo l.1 r.1)
    {rows : CandidateTable T} {full : Slice (SiteInput T)} (log : OpenLog rows (openStart d s c) (openStop d s c) full)
    (model : RoofSite T S D K (openStart d s c).point.1 (openStop d s c).point.1)
    (Q : Finset C) (shi : shield∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (new : Finset Point) (keep : log.ready.origins⊆new) (csp : ℕ) :
    let sel := PhaseEvent.selections log.events
    csp*sel.card ≤ csp*v.fresh.length+∑ z∈sel∩V, ((phase V S (Q.image PointCertificate.origin) z).credit csp-(phase T S new z).credit csp) := by
  apply streak_selection_bank edit _ _ _ _ _ (log.kept.trans keep)
  swap
  · intro z sel
    obtain ⟨vtx,inside,_⟩ := log.ordered.streak_origin log.ready model sel
    exact ⟨upperVertices_subset _ vtx,inside⟩
  intro z sel
  obtain ⟨vtx,_,inside⟩ := log.ordered.streak_origin log.ready model sel
  cases d with
  | false =>
    change Archived tab (.selected shield) (.equality old) at saved
    change old.point.1∈Ioo l.1 v.old.1 at edge
    change z.1∈Ioo s.origin.1 c.point.1 at inside
    rw [same] at inside
    have anchor := edit.left_target_covers left shield.rays.vertex ((show shield.origin.1<old.point.1 from saved.valid.2.1.1).trans edge.2)
    have m : z∈closedPart (UpperChain T) shield.origin.1 c.point.1 := List.mem_filter.mpr ⟨mem_upperChain.mpr vtx,decide_eq_true (Ioo_subset_Icc_self inside)⟩
    rw [edit.extend_left left right anchor edge hit] at m
    rcases List.mem_append.mp m with oldMem|packet
    · obtain ⟨vt,loc⟩ := List.mem_filter.mp oldMem
      refine .inr ⟨upperVertices_subset _ (mem_upperChain.mp vt),?_⟩
      intro chosen
      obtain ⟨cert,mm,rfl⟩ := Finset.mem_image.mp chosen
      have only := saved.no_selection (by simpa [SiteEnd.names]) apart cert mm (of_decide_eq_true loc)
      have same : cert=shield := by simpa [SiteEnd.names] using only
      exact inside.1.ne (congrArg (fun a : C => a.origin.1) same.symm)
    · exact .inl (List.mem_filter.mp packet).1
  | true =>
    change Archived tab (.equality old) (.selected shield) at saved
    change old.point.1∈Ioo v.old.1 r.1 at edge
    change z.1∈Ioo c.point.1 s.origin.1 at inside
    rw [same] at inside
    have anchor := edit.right_target_covers right shield.rays.vertex (edge.1.trans (show old.point.1<shield.origin.1 from saved.valid.2.1.1))
    have m : z∈closedPart (UpperChain T) c.point.1 shield.origin.1 := List.mem_filter.mpr ⟨mem_upperChain.mpr vtx,decide_eq_true (Ioo_subset_Icc_self inside)⟩
    rw [edit.extend_right left right anchor edge hit] at m
    rcases List.mem_append.mp m with packet|oldMem
    · exact .inl (List.mem_filter.mp packet).1
    · obtain ⟨vt,loc⟩ := List.mem_filter.mp oldMem
      refine .inr ⟨upperVertices_subset _ (mem_upperChain.mp vt),?_⟩
      intro chosen
      obtain ⟨cert,mm,rfl⟩ := Finset.mem_image.mp chosen
      have only := saved.no_selection (by simpa [SiteEnd.names]) apart cert mm (of_decide_eq_true loc)
      have same : cert=shield := by simpa [SiteEnd.names] using only
      exact inside.2.ne (congrArg (fun a : C => a.origin.1) same)

theorem Sites.fringe_columns {p q : Old} (sites : Sites table p q) {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (wings : Wings v S V G p.point.1 q.point.1)
    (Q : Finset C) (E : Finset Point) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T) (shrunk : upperClosure T⊆upperClosure V)
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {a b : ReverseEnd S T G}
    (placed : SiteBand.reversed a b∈F) (old new : Finset Point) (csp : ℕ) :
    openColumns (UpperChain D) a.column b.column ≤ 50+5*sites.cuts.length+intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  have newCuts (h : Shortcut) (mem : h∈G) := (formerCuts h mem).shrink (Subset.rfl : upperClosure S⊆_) shrunk
  have revCuts (h : Shortcut) (mem : h∈K) := (oldCuts h mem).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have forward := RoofSite.on_domains gp dis newCuts domains
  have reverse := RoofSite.on_domains (Finset.union_comm S T ▸ gp) dis.symm revCuts (fun u h => (domains u h).symm)
  have all := second_reserve clean.tiling forward reverse newCuts revCuts oldCuts (fun x h => (domains x h).1) old new csp
  have past := old_columns_le (K:=K) (V:=V) clean.tiling
  have before := sites.old_columns spaced marks oldGP oldDis
  have ten := sites.ten_markers edit left right wings Q apart E belongs
  have bound : SiteBand.reverseColumns (UpperChain D) (.reversed a b)≤(F.map (SiteBand.reverseColumns (UpperChain D))).sum := by
    apply List.single_le_sum (fun n _ => Nat.zero_le n)
    exact List.mem_map_of_mem placed
  change openColumns (UpperChain D) a.column b.column≤_ at bound
  omega

theorem scan_two {x y a m b : ℝ} (lo : a≤x) (hi : y≤b) :
    closedColumns (UpperChain D) x y≤openColumns (UpperChain D) a m+openColumns (UpperChain D) m b+4 := by
  have bound (A : List Point) : closedColumns A x y≤closedColumns A a m+closedColumns A m b := by
    induction A with
    | nil => rfl
    | cons z A ih => simp only [closedColumns,List.countP_cons,decide_eq_true_eq,mem_Icc] at ih ⊢; split_ifs <;> grind
  have left := closed_open_columns (UpperChain D) (upperChain_increasing D) a m
  have right := closed_open_columns (UpperChain D) (upperChain_increasing D) m b
  have all := bound (UpperChain D)
  omega

theorem open_wing_columns (d : Bool) (old : Rev) (shield : C) (saved : OpenAt d tab old shield) (s : New) (c : Cross) (same : s.origin=shield.origin)
    (model : RoofSite V S D K (openStart d shield old).point.1 (openStop d shield old).point.1)
    (oldGP : GeneralPosition (V∪S : Finset Point)) (oldDis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (Q : Finset C) (X : Finset Rev) (shi : shield∈Q) (xm : old∈X) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) :
    closedColumns (UpperChain D) (openStart d s c).toRight.1 (openStop d s c).toLeft.1 ≤
    (if d then openColumns (UpperChain D) c.point.1 old.point.1 else openColumns (UpperChain D) old.point.1 c.point.1)+13 := by
  cases d with
  | false =>
    change Archived tab (.selected shield) (.equality old) at saved
    obtain ⟨zone,noEq⟩ := outer_gap saved model oldGP oldDis formerCuts oldCuts
    have wing := old_extension_columns shield old saved shi xm apart (fun z _ => noEq z) zone spaced
    have all := scan_two (S:=S) (K:=K) (m:=old.point.1) (show shield.origin.1 ≤ s.right.1 by rw [←same]; exact s.origin_mem.2) (le_refl c.point.1)
    change closedColumns (UpperChain D) s.right.1 c.point.1≤openColumns (UpperChain D) old.point.1 c.point.1+13
    omega
  | true =>
    change Archived tab (.equality old) (.selected shield) at saved
    obtain ⟨zone,noEq⟩ := outer_gap saved model oldGP oldDis formerCuts oldCuts
    have wing := old_extension_columns_after shield old saved shi xm apart (fun z _ => noEq z) zone spaced
    have all := scan_two (S:=S) (K:=K) (m:=old.point.1) (le_refl c.point.1) (show s.left.1 ≤ shield.origin.1 by rw [←same]; exact s.origin_mem.1)
    change closedColumns (UpperChain D) c.point.1 s.left.1≤openColumns (UpperChain D) c.point.1 old.point.1+13
    omega

end DCH.Merger.Historical
