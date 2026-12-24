module

public import DCH.Merger.ReestablishArchive
public import DCH.Merger.ReestablishOpposite
public import DCH.Merger.ReestablishInward
public import DCH.Merger.BoundaryExtension
import Mathlib.Tactic

/-! Recover neighboring reverse boundary splitters from the preceding
two-phase result. Their witnesses belong to the represented old row
sequence and are used to extend or to join an existing reversed streak. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "Rev" => EdgeEquality V S K
local notation "Prior" => discretize V G
local notation "D" => discretize S K

theorem StoredSecond.member {A : Finset Point} {w : EdgeWindows V A} {arr last : ColumnArray (UpperChain V)}
    {F : List (SiteBand S V G)} {out : List (List (CertifiedPiece S V G K))} {k : ℕ}
    (trace : StoredSecond w tab arr F last out k) {b : SiteBand S V G} (mem : b∈F) :
    ∃ before after piece n, piece∈out ∧ StoredSecondStep w tab before b after piece n := by
  induction trace with
  | done => cases mem
  | step first _ ih =>
    rcases List.mem_cons.mp mem with eq|inTail
    · exact ⟨_,_,_,_,List.mem_cons_self,eq ▸ first⟩
    · obtain ⟨_,_,_,_,found,h⟩ := ih inTail
      exact ⟨_,_,_,_,List.mem_cons_of_mem _ found,h⟩

theorem EdgeEquality.span_pair {S V : Finset Point} {G : Finset Shortcut} (e f : EdgeEquality S V G)
    {x : ℝ} (range : x∈Icc e.point.1 f.point.1) : InnerSpan (UpperChain S) x :=
  ⟨⟨_,mem_upperChain.mpr e.edge.1,e.column.1.trans_le range.1⟩,_,mem_upperChain.mpr f.edge.2.1,range.2.trans_lt f.column.2⟩

theorem RoofSite.on_domains {S T : Finset Point} {G : Finset Shortcut} {lo hi : ℝ}
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T))
    (dom : ∀ x∈Icc lo hi, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) :
    RoofSite S T (discretize T G) G lo hi := by
  apply RoofSite.of_shortcuts cuts (fun x h => (dom x h).2)
  · intro x h
    obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := (dom x h).1
    exact ⟨⟨a,ha,ax.le⟩,b,hb,bx.le⟩
  · intro z v _
    exact no_partner_boundary gp (upperVertices_subset _ v) (Finset.disjoint_left.mp dis (upperVertices_subset _ v))

namespace Historical

theorem Sites.negative_band {a b : Old} (sites : Sites table a b) {x : ℝ}
    (range : x∈Icc a.point.1 b.point.1) (neg : roof (UpperChain Prior) x<roof (UpperChain S) x) :
    ∃ e f : E, .reversed (.equality e) (.equality f)∈sites.bands ∧
      .equality e∈a::sites.records ∧ .equality f∈a::sites.records ∧ x∈Ioo e.point.1 f.point.1 ∧
      ∀ y∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) y<roof (UpperChain S) y := by
  have pos (e : Old) : roof (UpperChain S) e.point.1≤roof (UpperChain Prior) e.point.1 :=
    (site_height e).symm.le.trans (closure_iff_roof.mp (endpoint_mem e)).2
  induction sites with
  | done p => exact (neg.not_ge ((range.1.antisymm range.2) ▸ pos p)).elim
  | @step p m q cell tail ih =>
    by_cases rest : m.point.1≤x
    · obtain ⟨e,f,band,l,r,arc,sign⟩ := ih ⟨rest,range.2⟩
      exact ⟨e,f,.tail _ band,.tail _ l,.tail _ r,arc,sign⟩
    · have bound := lt_of_not_ge rest
      cases cell with
      | forward a b _ sound _ => exact (neg.not_ge (sound.2 x ⟨range.1,bound.le⟩)).elim
      | reverse e f _ sign =>
        have starts : e.point.1<x := lt_of_le_of_ne range.1 (fun eq => neg.not_ge (eq ▸ pos (.equality e)))
        exact ⟨e,f,.head _,.head _,.tail _ (.head _),⟨starts,bound⟩,sign⟩

/-- The reverse streak's actual two old boundary records. No prior
reverse certificate or neighboring splitter is supplied separately. -/
theorem Sites.boundary_splitters_named {a b : Old} (sites : Sites table a b)
    (trace : Opposite (K:=K) tab sites.bands)
    {z : Point} (vertex : z∈upperVertices V) (range : z.1∈Icc a.point.1 b.point.1)
    (neg : roof (UpperChain Prior) z.1<roof (UpperChain S) z.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)) :
    ∃ (e f : E) (e' f' : Rev), .reversed (.equality e) (.equality f)∈sites.bands ∧
      e'.point=e.point ∧ f'.point=f.point ∧ z.1∈Ioo e.point.1 f.point.1 ∧
      Nearest false sites.certs sites.equalities (.equality e) z.1 ∧ Nearest true sites.certs sites.equalities (.equality f) z.1 ∧
      (∃ p : PointCertificate V S K, .selected p∈trace.ends ∧ .equality e'∈trace.ends ∧ p.origin.1≤f.point.1 ∧ Nonempty (Archived tab (.equality e') (.selected p))) ∧
      ∃ q : PointCertificate V S K, .selected q∈trace.ends ∧ .equality f'∈trace.ends ∧ e.point.1≤q.origin.1 ∧ Nonempty (Archived tab (.selected q) (.equality f')) := by
  obtain ⟨e,f,band,em,fm,arc,sign⟩ := sites.negative_band range neg
  obtain ⟨i,j,cells,hi,hj,im,jm,within⟩ := trace.lookup_named e f band
  have dom (x) (h : x∈Icc e.point.1 f.point.1) := And.intro (e.span_pair f h) (i.span_pair j (hi ▸ hj ▸ h))
  have forw := RoofSite.on_domains gp dis cuts dom
  have back := RoofSite.on_domains (Finset.union_comm S V ▸ gp) dis.symm revCuts (fun x h => (dom x h).symm)
  have reversed (x : ℝ) (h : x∈Ioo e.point.1 f.point.1) := reverse_polarity forw back cuts revCuts
    (dom x (Ioo_subset_Icc_self h)).1 (Ioo_subset_Icc_self h) (sign x h)
  obtain ⟨⟨p,pm,pr,head⟩,q,qm,qr,tail⟩ := cells.openings_named (hi ▸ hj ▸ back) (hi ▸ hj ▸ reversed) vertex (hi ▸ hj ▸ arc)
  have nearL : Nearest false sites.certs sites.equalities (.equality e) z.1 := by
    refine ⟨(sites.index _).mpr em,arc.1.le,?_⟩
    intro p mem le
    exact le_of_not_gt (fun h => reversal_no_marker sign _ _ _ (face_field false mem) ⟨h,le.trans_lt arc.2⟩)
  have nearR : Nearest true sites.certs sites.equalities (.equality f) z.1 := by
    refine ⟨(sites.index _).mpr fm,neg_le_neg arc.2.le,?_⟩
    intro p mem le
    apply neg_le_neg
    exact le_of_not_gt (fun h => reversal_no_marker sign _ _ _ (face_field true mem) ⟨arc.1.trans_le (neg_le_neg_iff.mp le),h⟩)
  exact ⟨e,f,i,j,band,hi,hj,arc,nearL,nearR,⟨p,within pm,im,hj ▸ pr,head⟩,q,within qm,jm,hi ▸ qr,tail⟩

theorem Sites.boundary_splitters_stored {a b : Old} (sites : Sites table a b)
    (trace : Opposite (K:=K) tab sites.bands)
    {z : Point} (vertex : z∈upperVertices V) (range : z.1∈Icc a.point.1 b.point.1)
    (neg : roof (UpperChain Prior) z.1<roof (UpperChain S) z.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)) :
    ∃ (e f : E) (e' f' : Rev), .reversed (.equality e) (.equality f)∈sites.bands ∧
      e'.point=e.point ∧ f'.point=f.point ∧ z.1∈Ioo e.point.1 f.point.1 ∧
      Nearest false sites.certs sites.equalities (.equality e) z.1 ∧ Nearest true sites.certs sites.equalities (.equality f) z.1 ∧
      (∃ p : PointCertificate V S K, p.origin.1≤f.point.1 ∧ Nonempty (Archived tab (.equality e') (.selected p))) ∧
      ∃ q : PointCertificate V S K, e.point.1≤q.origin.1 ∧ Nonempty (Archived tab (.selected q) (.equality f')) := by
  obtain ⟨e,f,u,w,m,l,r,arc,nl,nr,⟨p,_,_,lo,head⟩,q,_,_,hi,tail⟩ :=
    sites.boundary_splitters_named trace vertex range neg gp dis cuts revCuts
  exact ⟨e,f,u,w,m,l,r,arc,nl,nr,⟨p,lo,head⟩,q,hi,tail⟩

theorem Sites.boundary_splitters {a b : Old} (sites : Sites table a b)
    {w : EdgeWindows V D} {arr last : ColumnArray (UpperChain V)}
    {out : List (List (CertifiedPiece S V G K))} {k : ℕ} (trace : StoredSecond w tab arr sites.bands last out k)
    {z : Point} (vertex : z∈upperVertices V) (range : z.1∈Icc a.point.1 b.point.1)
    (neg : roof (UpperChain Prior) z.1<roof (UpperChain S) z.1)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S)) :
    ∃ (e f : E) (e' f' : Rev), .reversed (.equality e) (.equality f)∈sites.bands ∧
      e'.point=e.point ∧ f'.point=f.point ∧ z.1∈Ioo e.point.1 f.point.1 ∧
      Nearest false sites.certs sites.equalities (.equality e) z.1 ∧ Nearest true sites.certs sites.equalities (.equality f) z.1 ∧
      (∃ p : PointCertificate V S K, p.origin.1≤f.point.1 ∧ Nonempty (Archived tab (.equality e') (.selected p))) ∧
      ∃ q : PointCertificate V S K, e.point.1≤q.origin.1 ∧ Nonempty (Archived tab (.selected q) (.equality f')) := by
  exact sites.boundary_splitters_stored trace.opposite.some vertex range neg gp dis cuts revCuts

end Historical
end DCH.Merger
