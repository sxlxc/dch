module

public import DCH.Merger.InitialReal
public import DCH.Merger.EndStreak
import Mathlib.Tactic

/-! Certify the marker gaps at virtual endpoints. The finite outer tip
bounds the scan; every shortening chord lies in a certified slab. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅
local notation "G" => MarkerGap S T ∅
local notation "B" => clippedRegion (upperClosure T) (∅ : Finset Shortcut)

theorem tip_front {p : Point} (v : p ∈ upperVertices T) : p ∈ frontier B := by
  have h := RoofSite.vertex_height v
  have span := (closure_iff_roof.mp v.1).1
  have graph := (graph_roof (upperChain_increasing T) p).mpr ⟨span,h⟩
  simpa [clippedRegion,upperHull] using (upperHull_iff_graph_or_ray _).mpr (.inl graph)

theorem front_span {p : Point} (h : p ∈ frontier B) : Spans (UpperChain T) p.1 := by
  have h' : p ∈ frontier (upperClosure T) := by simpa [clippedRegion] using h
  have closed : p ∈ upperClosure T := (isClosed_upperClosure T).closure_eq ▸ h'.1
  exact (closure_iff_roof.mp closed).1

theorem tip_bounds {p : Point} {d : Bool} (tip : endpoint (UpperChain T) d=some p)
    {v : Point} (front : v ∈ frontier B) : if d then p.1 ≤ v.1 else v.1 ≤ p.1 := by
  obtain ⟨_,ext⟩ := (endpoint_spec ..).mp tip
  obtain ⟨⟨l,hl,le⟩,r,hr,ge⟩ := front_span front
  cases d with
  | true => exact (ext l (upperVertices_subset _ (mem_upperChain.mp hl))).trans le
  | false => exact ge.trans (ext r (upperVertices_subset _ (mem_upperChain.mp hr)))

/-- Walk the selected list following its actual order, certifying the two
alternating gaps at each record. The end procedures determine how to
close the streak at an ordinary crossing or at the outer end. -/
theorem tile_from {Q : Finset C} (maxim : PointCertificate.Maximal Q) (hi : Point)
    (p : C) (xs : List C) (member : p ∈ Q) (rest : ∀ c ∈ xs, c ∈ Q)
    (sort : (p::xs).Pairwise (fun a b => a.origin.1 < b.origin.1))
    (allBetween : ∀ c ∈ Q, p.origin.1 < c.origin.1 → c.origin.1 < hi.1 → c ∈ xs)
    (inside : ∀ v ∈ upperVertices S, v.1 ∈ Icc p.origin.1 hi.1 → v ∈ interior B)
    (below : ∀ c ∈ p::xs, c.origin.1 < hi.1)
    (finish : ∀ c ∈ p::xs, (∀ d ∈ Q, c.origin.1 < d.origin.1 → ¬d.origin.1 < hi.1) →
      c.right.1 ≤ hi.1 ∧ Nonempty (SlabWitness S T ∅ c.right hi)) :
    let cols := gapColumns p.right.1 hi.1 (xs.map Selected.ofCertificate)
    ColumnTiling p.right.1 hi.1 cols ∧ ∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=cols := by
  induction xs generalizing p with
  | nil =>
    obtain ⟨le,⟨w⟩⟩ := finish p List.mem_cons_self (fun d hd lt b => List.not_mem_nil (allBetween d hd lt b))
    exact ⟨.cons le (.nil _),[⟨_,_,w⟩],rfl⟩
  | cons q qs ih =>
    have pq := (List.pairwise_cons.mp sort).1 q List.mem_cons_self
    have qm := rest q List.mem_cons_self
    have ord : (SiteEnd.selected p).Ordered (.selected q) := ⟨pq,ordered_exits maxim member qm pq⟩
    have adj : SiteEnd.Consecutive Q (.selected p) (.selected q) := by
      intro c hc
      change c.origin.1 ≤ p.origin.1 ∨ q.origin.1 ≤ c.origin.1
      by_contra! no
      rcases List.mem_cons.mp (allBetween c hc no.1 (no.2.trans (below q (.tail _ List.mem_cons_self)))) with rfl | h
      · exact no.2.false
      · exact no.2.asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp sort).2).1 c h)
    obtain ⟨w⟩ := SiteEnd.gap_witness maxim (.selected p) (.selected q) ord
      (fun v hv h => inside v hv ⟨h.1,h.2.trans (below q (.tail _ List.mem_cons_self)).le⟩) adj
      (fun _ eq => SiteEnd.selected.inj eq ▸ member) (fun _ eq => SiteEnd.selected.inj eq ▸ qm)
    have after (c : C) (hc : c ∈ Q) (left : q.origin.1 < c.origin.1) (right : c.origin.1 < hi.1) :
        c ∈ qs := (List.mem_cons.mp (allBetween c hc (pq.trans left) right)).resolve_left (fun e => left.ne (congrArg (fun z : C => z.origin.1) e.symm))
    obtain ⟨tile,gs,hg⟩ := ih q qm (fun c h => rest c (.tail _ h)) (List.pairwise_cons.mp sort).2 after
      (fun v hv h => inside v hv ⟨pq.le.trans h.1,h.2⟩) (fun c h => below c (.tail _ h))
      (fun c h => finish c (.tail _ h))
    exact ⟨.cons (SiteEnd.gap_order _ _ ord) (.cons (q.origin_mem.1.trans q.origin_mem.2) tile),
      ⟨_,_,w⟩::⟨_,_,.point q⟩::gs,by simp [gapColumns,hg,Selected.ofCertificate,SiteEnd.toLeft,SiteEnd.toRight]⟩

theorem all_selected_inside {Q : Finset C} (maxim : PointCertificate.Maximal Q) {p : Point}
    (pv : p ∈ upperVertices S) (inside : p ∈ interior B) : Q.Nonempty := by
  obtain ⟨c,_⟩ := PointCertificate.exists_at pv inside
  obtain ⟨q,hq,_⟩ := maxim.2 c
  exact ⟨q,hq⟩

theorem enclosed_tiling (Q : List C) (maxim : PointCertificate.Maximal Q.toFinset)
    (order : Q.Pairwise (fun a b => a.origin.1 < b.origin.1))
    {l r : Point} (ltip : endpoint (UpperChain T) true=some l) (rtip : endpoint (UpperChain T) false=some r)
    {u v : Point} (left : endpoint (UpperChain S) true=some u) (right : endpoint (UpperChain S) false=some v)
    (inside : ∀ z ∈ upperVertices S, z ∈ interior B) :
    let cols := gapColumns l.1 r.1 (Q.map Selected.ofCertificate)
    ColumnTiling l.1 r.1 cols ∧ ∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=cols := by
  obtain ⟨uv,eu⟩ := (endpoint_spec ..).mp left
  obtain ⟨vv,ev⟩ := (endpoint_spec ..).mp right
  have nonempty := all_selected_inside maxim uv (inside _ uv)
  have lf := tip_front ((endpoint_spec ..).mp ltip).1
  have rf := tip_front ((endpoint_spec ..).mp rtip).1
  have strictR (c : C) : c.origin.1 < r.1 := by
    have cin : c.origin ∈ interior (upperClosure T) := by simpa [clippedRegion] using c.inside
    obtain ⟨_,⟨b,hb,bt⟩⟩ := (interior_iff_roof.mp cin).1
    exact bt.trans_le (((endpoint_spec ..).mp rtip).2 b (upperVertices_subset _ (mem_upperChain.mp hb)))
  cases Q with
  | nil => simp at nonempty
  | cons p xs =>
    have first (d : C) (mem : d ∈ (p::xs).toFinset) : p.origin.1 ≤ d.origin.1 := by
      rcases List.mem_cons.mp (List.mem_toFinset.mp mem) with rfl|h
      exacts [le_rfl,((List.pairwise_cons.mp order).1 d h).le]
    obtain ⟨sl⟩ := PointCertificate.first_slab maxim p (by simp) first uv eu (inside _ uv) l lf
    have end_ (c : C) (hc : c ∈ p::xs) (last : ∀ d ∈ (p::xs).toFinset, c.origin.1 < d.origin.1 → ¬d.origin.1 < r.1) :
        c.right.1 ≤ r.1 ∧ Nonempty (SlabWitness S T ∅ c.right r) := by
      have max_ (d : C) (hd : d ∈ (p::xs).toFinset) : d.origin.1 ≤ c.origin.1 :=
        le_of_not_gt fun lt => last d hd lt (strictR d)
      exact ⟨tip_bounds rtip c.rightExit,PointCertificate.last_slab maxim c (List.mem_toFinset.mpr hc) max_ vv ev (inside _ vv) r rf⟩
    obtain ⟨tile,gs,gg⟩ := tile_from maxim r p xs (by simp) (fun c h => List.mem_toFinset.mpr (.tail _ h)) order
      (fun c hc gt _ => (List.mem_cons.mp (List.mem_toFinset.mp hc)).resolve_left (fun e => gt.ne (congrArg (fun z : C => z.origin.1) e.symm)))
      (fun z hz _ => inside z hz) (fun c _ => strictR c) end_
    exact ⟨.cons (tip_bounds ltip p.leftExit) (.cons (p.origin_mem.1.trans p.origin_mem.2) tile),
      ⟨_,_,sl⟩::⟨_,_,.point p⟩::gs,by simp [gapColumns,gg,Selected.ofCertificate]⟩

end DCH.Merger.Exterior
