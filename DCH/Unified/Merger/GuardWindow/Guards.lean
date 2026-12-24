module

public import DCH.Unified.Merger.GuardWindow.Locate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open Historical GuardIndex GuardSeek Set Overlay
variable {S V T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
local notation "End" => SiteEnd S V G
variable {a b : SiteEnd S V G} {archive : Sites tab a b} {h : Rows 10} {loc : SiteEnd S V G → ℕ}
  {d : Bool} {x center : ℝ} {w : Word}

structure Anchor (archive : Sites tab a b) (h : Rows 10) (loc : End → ℕ)
    (d : Bool) (x center : ℝ) (w : Word) : Prop where
  eligible : ∃ p ∈ GuardIndex.ends archive.certs archive.equalities, GuardIndex.key d (face d p).1 ≤ GuardIndex.key d x
  bound : ∃ z ∈ GuardIndex.fields archive.certs archive.equalities, GuardIndex.key d x ≤ GuardIndex.key d z.1
  wing : x ∈ forwardZone S V G → ∀ p, Nearest d archive.certs archive.equalities p x →
    ∀ z, GuardIndex.key d z ∈ Ioo (GuardIndex.key d p.point.1) (GuardIndex.key d x) → z ∈ forwardZone S V G
  cache : ∃ (i : ℕ) (row : Fin 10 → Word), w = .ptr i ∧ h.lookup i = some row ∧
    (row 0 = .nil ↔ x ∈ forwardZone S V G) ∧
    (∃ xs, row 2 = GuardSeek.head xs ∧ Thread10 h d loc xs ∧
      Indexed d archive.certs archive.equalities xs x) ∧
    (x ∉ forwardZone S V G → ∃ e : EdgeEquality S V G,
      SiteEnd.equality e ∈ GuardIndex.ends archive.certs archive.equalities ∧
      (GuardIndex.key d x < GuardIndex.key d e.point.1 ∧ GuardIndex.key d e.point.1 < GuardIndex.key d center) ∧
      Nearest (!d) archive.certs archive.equalities (.equality e) x ∧ row 3 = .ptr (loc (.equality e)))

theorem Anchor.route (desc : Anchor archive h loc d x center w)
    (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn V G (GuardIndex.fields archive.certs archive.equalities) (forwardZone S V G)) :
    ∃ p, Incident h d w (.ptr (loc p)) ∧ Choice d archive.certs archive.equalities x center p ∧
      (wingMarkers d (GuardIndex.fields archive.certs archive.equalities) p.point.1 x).card ≤ 3 ∧
      (wingVertices d p.point.1 x (UpperChain (discretize V G))).length ≤ 19 := by
  obtain ⟨i,row,rfl,lk,tag,⟨xs,src,chain,idx⟩,inner⟩ := desc.cache
  by_cases sign : x ∈ forwardZone S V G
  · obtain ⟨r,p,hit,mark,_,near,_⟩ := located idx desc.eligible
    have cap := skip_bound_on idx desc.eligible apart spaced (desc.wing sign) desc.bound
    exact ⟨p,.outer lk (tag.mpr sign) src chain hit mark cap,.outside near sign,
      nearest_three d near apart,wing_count_on d near apart spaced (desc.wing sign p near) desc.bound⟩
  obtain ⟨e,mem,arc,near,next⟩ := inner sign
  have ch : Choice d archive.certs archive.equalities x center (.equality e) := .inside e mem arc near sign
  refine ⟨_,.inward lk (mt tag.mp sign) next,ch,ch.marks apart,?_⟩
  change (wingVertices d e.point.1 x _).length ≤ 19
  simp [wingVertices,Ioo_eq_empty_of_le arc.1.le]

theorem ordinary_runs {s : Mem} {v : SpliceView} {l r : Point} {dir : ℕ} {row : Fin 10 → Word}
    (lo : Anchor archive s.heap loc false l.1 v.old.1 (s.reg 0))
    (hi : Anchor archive s.heap loc true r.1 v.old.1 (s.reg 6))
    (root : s.reg 9 = .ptr dir) (lk : s.heap.lookup dir = some row)
    (edit : v.Valid V T) (left : v.leftEnd = some l) (right : v.rightEnd = some r)
    (gp : GeneralPosition (V ∪ S : Finset Point)) (dis : Disjoint V S)
    (cuts : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure V))
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn V G (GuardIndex.fields archive.certs archive.equalities) (forwardZone S V G)) :
    ∃ (t : Mem) (p q : End) (part : archive.Local p q),
      locateGuardWindowRoutine.Runs s t 215 s.size ∧ t.heap = s.heap ∧
      t.reg 7 = .ptr (loc p) ∧ t.reg 0 = .ptr (loc q) ∧ t.reg 5 = row 7 ∧
      Choice false archive.certs archive.equalities l.1 v.old.1 p ∧
      Choice true archive.certs archive.equalities r.1 v.old.1 q ∧
      part.live.Covers archive.selected ∧ part.live.records.length ≤ 24 ∧
      part.live.cuts.length ≤ 24 := by
  obtain ⟨p,a₁,cp,_⟩ := lo.route apart spaced
  obtain ⟨q,a₂,cq,_⟩ := hi.route apart spaced
  obtain ⟨t,go,eq,pl,qr,saved,_⟩ := locateGuardWindowRoutine_runs a₁ a₂ root lk
  have ll := (edit.old_left_link left).2.2.1
  have rr := (edit.old_right_link right).2.2.1
  have width : p.point.1 < q.point.1 :=
    lt_trans (cp.bound ll) (neg_lt_neg_iff.mp (cq.bound (neg_lt_neg rr)))
  obtain ⟨part⟩ := archive.slice ((archive.index _).mp cp.record) ((archive.index _).mp cq.record) width
  have cap := part.live.twenty_four edit left right archive.certs archive.equalities part.indexed
    cp.guardCase (cq.guardCase.imp_right fun z => neg_le_neg_iff.mp z) cuts gp dis sep apart
  exact ⟨t,p,q,part,go,eq,pl,qr,saved,cp,cq,part.cover,by rw [Sites.record_count];exact cap,cap⟩

end DCH.Unified.Merger.GuardWindow
