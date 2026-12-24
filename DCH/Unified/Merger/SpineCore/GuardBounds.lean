module
public import DCH.Unified.Merger.SpineCore.Alignment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical Exchange GuardIndex Set DisjointCoreWindow

variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns}


private theorem lower {Q : Finset (PointCertificate S V H)} {X : Finset (EdgeEquality S V H)}
    {p : SiteEnd S V H} {e : EdgeEquality S V H}
    (ch : Choice false Q X l.1 view.old.1 p) (m : .equality e ∈ ends Q X)
    (lt : l.1 < e.point.1) : p.point.1 ≤ e.point.1 := by
  cases ch with
  | outside near => exact ((owner_before false _).trans near.2.1).trans lt.le
  | inside _ _ _ near => exact neg_le_neg_iff.mp (near.2.2 _ m (neg_le_neg lt.le))

private theorem upper {Q : Finset (PointCertificate S V H)} {X : Finset (EdgeEquality S V H)}
    {p : SiteEnd S V H} {e : EdgeEquality S V H}
    (ch : Choice true Q X r.1 view.old.1 p) (m : .equality e ∈ ends Q X)
    (lt : e.point.1 < r.1) : e.point.1 ≤ p.point.1 := by
  cases ch with
  | outside near => exact lt.le.trans (neg_le_neg_iff.mp ((owner_before true _).trans near.2.1))
  | inside _ _ _ near => exact near.2.2 _ m lt.le

variable (w : History.Guarded τ S V T H L ss us view l r own)
include w

theorem reverse_index (i : EdgeEquality V S L) :
    ∃ e : EdgeEquality S V H, .equality e ∈ ends w.pair.archive.certs w.pair.archive.equalities ∧
      e.point = i.point := by
  have st := w.pair.strip
  have mem := (w.pair.archive.front_index st.forward st.width st.gp st.dis st.front st.domains
    (z:=i.point) (w.pair.reverseRange i)).mpr
    ⟨(front_unchanged st.back i.inner).mp i.facing,i.front⟩
  obtain ⟨e,m,eq⟩ := Finset.mem_image.mp mem
  exact ⟨e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ m),eq⟩

theorem low_contact {a : SiteEnd V S L} (lo : z.lo.matches τ false a)
    (eq : z.lo.vertex.eval τ = view.old) :
    a.point.1 ∈ Ico w.faces.p.point.1 w.faces.q.point.1 := by
  cases a with
  | selected a =>
    have same : a.origin = view.old := lo.2.1.symm.trans eq
    exact ⟨w.faces.left.le.trans_eq (congrArg Prod.fst same.symm),
      (congrArg Prod.fst same).trans_lt w.faces.right⟩
  | equality i =>
    have same : i.r = view.old := lo.2.1.symm.trans eq
    have adj := w.facts.valid.old_left_link w.facts.west
    have le : l.1 ≤ i.l.1 := le_of_not_gt fun h =>
      adj.2.2.1.not_ge ((congrArg Prod.fst same.symm).le.trans (i.edge.2.2.2 l adj.1 h))
    obtain ⟨e,m,he⟩ := reverse_index w i
    have lt := le.trans_lt i.column.1
    rw [←he] at lt
    exact ⟨(lower w.faces.first m lt).trans_eq (congrArg Prod.fst he),
      (i.column.2.trans_eq (congrArg Prod.fst same)).trans w.faces.right⟩

theorem high_contact {a : SiteEnd V S L} (hi : z.hi.matches τ true a)
    (eq : z.hi.vertex.eval τ = view.old) :
    a.point.1 ∈ Ioc w.faces.p.point.1 w.faces.q.point.1 := by
  cases a with
  | selected a =>
    have same : a.origin = view.old := hi.2.1.symm.trans eq
    exact ⟨w.faces.left.trans_eq (congrArg Prod.fst same.symm),
      (congrArg Prod.fst same).le.trans w.faces.right.le⟩
  | equality i =>
    have same : i.l = view.old := hi.2.1.symm.trans eq
    have adj := w.facts.valid.old_right_link w.facts.east
    have le : i.r.1 ≤ r.1 := i.edge.2.2.2 r adj.2.1
      ((congrArg Prod.fst same).trans_lt adj.2.2.1)
    obtain ⟨e,m,he⟩ := reverse_index w i
    have lt := i.column.2.trans_le le
    rw [←he] at lt
    exact ⟨w.faces.left.trans ((congrArg Prod.fst same.symm).trans_lt i.column.1),
      (congrArg Prod.fst he.symm).le.trans (upper w.faces.last m lt)⟩

end DCH.Unified.Merger.SpineCore
