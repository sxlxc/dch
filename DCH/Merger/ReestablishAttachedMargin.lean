module

public import DCH.Merger.ReestablishOpeningPieces
import Mathlib.Tactic

/-! Recover and repair the complete retained side of a lost equality from
its old streak and the splitter actually used by the fringe operation.
The two pieces account for exactly the old streak's energy. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter OracleArray GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable V} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd V S K
local notation "New" => SiteEnd T S K
local notation "C" => PointCertificate V S K
local notation "N" => PointCertificate T S K
local notation "E" => EdgeEquality V S K
local notation "F" => EdgeEquality S V G
local notation "D" => discretize S K
local notation "U" => discretize V G

private theorem old_margin {a b : E} {i j : F} (ai : a.point=i.point) (bj : b.point=j.point)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (rev : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (neg : ∀ x∈Ioo i.point.1 j.point.1, roof (UpperChain U) x<roof (UpperChain S) x) :
    RoofSite V S D K a.point.1 b.point.1 ∧ ∀ x∈Ioo a.point.1 b.point.1, roof (UpperChain V) x<roof (UpperChain D) x := by
  have span (x : ℝ) (pos : x∈Icc i.point.1 j.point.1) := And.intro (i.span_pair j pos) (a.span_pair b (ai ▸ bj ▸ pos))
  have forward := RoofSite.on_domains gp dis cuts span
  have back := RoofSite.on_domains (Finset.union_comm S V ▸ gp) dis.symm rev (fun x h => (span x h).symm)
  refine ⟨ai ▸ bj ▸ back,?_⟩
  rw [ai,bj]
  intro x pos
  exact reverse_polarity forward back cuts rev (span x (Ioo_subset_Icc_self pos)).1 (Ioo_subset_Icc_self pos) (neg x pos)

theorem ReverseWing.left_margin {a b : E} {i j : F} (ai : a.point=i.point) (bj : b.point=j.point)
    (w : ReverseWing v V T l r false) (atAnchor : l.1∈Ioo a.point.1 b.point.1) (lost : b.point.1<v.old.1)
    (s : HeldSites tab (.equality a) (.equality b)) (p : C) (p' : N) (same : p.origin=p'.origin) (arc : Archived tab (.selected p) (.equality b)) (rows : CandidateTable T)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (T∪S : Finset Point)) (dis : Disjoint T S)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (rev : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (neg : ∀ x∈Ioo i.point.1 j.point.1, roof (UpperChain U) x<roof (UpperChain S) x) (shrunk : upperClosure T⊆upperClosure V)
    {Q : Finset C} {X : Finset E} (stored : s.ends⊆ends Q X) (pm : p∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) :
    ∃ (head : HeldSites tab (.equality a) (.selected p)) (_out : WingResult v false head (.equality (w.crossing a atAnchor.1)) (.selected p') rows Q),
      s.LastOpen head arc ∧ closedColumns (UpperChain D) p.origin.1 b.point.1≤16 ∧ s.energy=head.energy+arc.cell.energy ∧ s.origins=head.origins := by
  obtain ⟨old,was⟩ := old_margin ai bj oldGP oldDis cuts rev neg
  obtain ⟨head,piece,sub,cost,orig⟩ := s.before_open p arc stored pm apart old was (w.edit.old_left_link w.left).1 atAnchor
  have width : a.point.1<p.origin.1 := lt_of_le_of_ne head.order (fun he => a.no_vertex p.rays.vertex he.symm)
  have pos := w.edit.left_target_covers w.left p.rays.vertex (arc.valid.2.1.1.trans lost)
  have cut (k : Shortcut) (m : k∈K) := (rev k m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have now : RoofSite T S D K a.point.1 p.origin.1 := same ▸ model_between gp dis cut (w.crossing a atAnchor.1).inner p'.rays.vertex.1 (ai ▸ i.span_pair i ⟨le_rfl,le_rfl⟩) (selected_span p')
  obtain ⟨out⟩ := w.left_archive (p:=.equality a) (q:=.selected p) atAnchor.1 pos (.selected p p' same) head width rows (old.restrict le_rfl arc.valid.2.1.1.le) now (Finset.union_comm S V ▸ oldGP) oldDis.symm cuts rev shrunk (sub.trans stored) apart spaced
  have bound := anchor_columns arc (old.restrict head.order le_rfl) (Finset.union_comm S V ▸ oldGP) oldDis.symm cuts rev
    (sel_end pm) (stored s.last_end) apart spaced le_rfl le_rfl
  exact ⟨head,out,piece,bound,cost,orig⟩

theorem ReverseWing.right_margin {a b : E} {i j : F} (ai : a.point=i.point) (bj : b.point=j.point)
    (w : ReverseWing v V T l r true) (atAnchor : r.1∈Ioo a.point.1 b.point.1) (lost : v.old.1<a.point.1)
    (s : HeldSites tab (.equality a) (.equality b)) (p : C) (p' : N) (same : p.origin=p'.origin) (arc : Archived tab (.equality a) (.selected p)) (rows : CandidateTable T)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (T∪S : Finset Point)) (dis : Disjoint T S)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (rev : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (neg : ∀ x∈Ioo i.point.1 j.point.1, roof (UpperChain U) x<roof (UpperChain S) x) (shrunk : upperClosure T⊆upperClosure V)
    {Q : Finset C} {X : Finset E} (stored : s.ends⊆ends Q X) (pm : p∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) :
    ∃ (tail : HeldSites tab (.selected p) (.equality b)) (_out : WingResult v true tail (.selected p') (.equality (w.crossing b atAnchor.2)) rows Q),
      s.FirstOpen tail arc ∧ closedColumns (UpperChain D) a.point.1 p.origin.1≤16 ∧ s.energy=arc.cell.energy+tail.energy ∧ s.origins=tail.origins := by
  obtain ⟨old,was⟩ := old_margin ai bj oldGP oldDis cuts rev neg
  obtain ⟨tail,piece,sub,cost,orig⟩ := s.after_open p arc stored pm apart old was (w.edit.old_right_link w.right).2.1 atAnchor
  have width : p.origin.1<b.point.1 := lt_of_le_of_ne tail.order (fun he => b.no_vertex p.rays.vertex he)
  have pos := w.edit.right_target_covers w.right p.rays.vertex (lost.trans arc.valid.2.1.1)
  have cut (k : Shortcut) (m : k∈K) := (rev k m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have now : RoofSite T S D K p.origin.1 b.point.1 := same ▸ model_between gp dis cut p'.rays.vertex.1 (w.crossing b atAnchor.2).inner (selected_span p') (bj ▸ j.span_pair j ⟨le_rfl,le_rfl⟩)
  obtain ⟨out⟩ := w.right_archive (p:=.selected p) (q:=.equality b) pos atAnchor.2 (.selected p p' same) tail width rows (old.restrict arc.valid.2.1.1.le le_rfl) now (Finset.union_comm S V ▸ oldGP) oldDis.symm cuts rev shrunk (sub.trans stored) apart spaced
  have bound := anchor_columns arc (old.restrict le_rfl tail.order) (Finset.union_comm S V ▸ oldGP) oldDis.symm cuts rev
    (stored s.first_end) (sel_end pm) apart spaced le_rfl le_rfl
  exact ⟨tail,out,piece,bound,cost,orig⟩

end DCH.Merger.Historical
