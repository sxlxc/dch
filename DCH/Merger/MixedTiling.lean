module

public import DCH.Merger.VirtualCrossings
import Mathlib.Tactic

/-! Mixed streaks use one actual outer tip and one real equality. Maximality
produces a selected witness on the correct side of the equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅
local notation "G" => MarkerGap S T ∅
local notation "B" => clippedRegion (upperClosure T) (∅ : Finset Shortcut)

def members (Q : List C) (l r : Point) := Q.filter (fun c => decide (l.1<c.origin.1 ∧ c.origin.1<r.1))

theorem members_map (Q : List C) (l r : Point) :
    (members Q l r).map Selected.ofCertificate=(Q.map Selected.ofCertificate).filter (inBand (l.1,r.1)) := by
  rw [List.filter_map]
  rfl

theorem members_mem {Q : List C} {l r c} : c ∈ members Q l r ↔ c ∈ Q.toFinset ∧ l.1<c.origin.1 ∧ c.origin.1<r.1 := by
  simp [members]

theorem resident_interior (c : C) {d : Bool} {l : Point} (tip : endpoint (UpperChain T) d=some l) :
    if d then l.1<c.origin.1 else c.origin.1<l.1 := by
  have h : c.origin ∈ interior (upperClosure T) := by simpa [clippedRegion] using c.inside
  obtain ⟨⟨a,ha,ac⟩,b,hb,cb⟩ := (interior_iff_roof.mp h).1
  obtain ⟨_,ext⟩ := (endpoint_spec ..).mp tip
  cases d with
  | true => exact (ext a (upperVertices_subset _ (mem_upperChain.mp ha))).trans_lt ac
  | false => exact cb.trans_le (ext b (upperVertices_subset _ (mem_upperChain.mp hb)))

theorem tiled_members (Q : List C) (maxim : PointCertificate.Maximal Q.toFinset) (order : Q.Pairwise (fun a b => a.origin.1<b.origin.1))
    (l r : Point) (exists_ : (members Q l r) ≠ []) (inside : ∀ v ∈ upperVertices S, v.1 ∈ Icc l.1 r.1 → v ∈ interior B)
    (start_ : ∀ p ∈ members Q l r, (∀ d ∈ members Q l r, p.origin.1 ≤ d.origin.1) →
      l.1 ≤ p.left.1 ∧ Nonempty (SlabWitness S T ∅ l p.left))
    (finish : ∀ c ∈ members Q l r, (∀ d ∈ Q.toFinset, c.origin.1<d.origin.1 → ¬ d.origin.1<r.1) →
      c.right.1 ≤ r.1 ∧ Nonempty (SlabWitness S T ∅ c.right r)) :
    let cols := gapColumns l.1 r.1 ((Q.map Selected.ofCertificate).filter (inBand (l.1,r.1)))
    ColumnTiling l.1 r.1 cols ∧ ∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=cols := by
  rw [←members_map]
  have sort : (members Q l r).Pairwise (fun a b => a.origin.1<b.origin.1) := order.filter _
  cases eq : members Q l r with
  | nil => contradiction
  | cons p ps =>
    rw [eq] at sort
    have pm : p ∈ members Q l r := eq ▸ List.mem_cons_self
    obtain ⟨pq,lp,pr⟩ := members_mem.mp pm
    have first (d : C) (hd : d ∈ members Q l r) : p.origin.1 ≤ d.origin.1 := by
      rw [eq] at hd
      rcases List.mem_cons.mp hd with rfl|m
      exacts [le_rfl,((List.pairwise_cons.mp sort).1 _ m).le]
    obtain ⟨le,⟨sl⟩⟩ := start_ p pm first
    have hmem (c : C) (m : c ∈ p::ps) := members_mem.mp (eq ▸ m)
    obtain ⟨tile,gs,gg⟩ := tile_from maxim r p ps pq (fun c m => (hmem c (.tail _ m)).1) sort
      (fun c cm pc cr => (List.mem_cons.mp (eq ▸ (members_mem.mpr ⟨cm,lp.trans pc,cr⟩) : c ∈ p::ps)).resolve_left
        (fun same => pc.ne (congrArg (fun j : C => j.origin.1) same.symm)))
      (fun v hv h => inside v hv ⟨lp.le.trans h.1,h.2⟩) (fun c h => (hmem c h).2.2)
      (fun c h => finish c (eq ▸ h))
    exact ⟨.cons le (.cons (p.origin_mem.1.trans p.origin_mem.2) tile),
      ⟨_,_,sl⟩::⟨_,_,.point p⟩::gs,by simp [gapColumns,gg,Selected.ofCertificate]⟩

theorem mixed_left (Q : List C) (maxim : PointCertificate.Maximal Q.toFinset) (order : Q.Pairwise (fun a b => a.origin.1<b.origin.1))
    {l u : Point} (ltip : endpoint (UpperChain T) true=some l) (utip : endpoint (UpperChain S) true=some u)
    (e : EdgeEquality S T ∅) (inside : ∀ v ∈ upperVertices S, v.1 ≤ e.point.1 → v ∈ interior B) :
    let V := (Q.map Selected.ofCertificate).filter (inBand (l.1,e.point.1))
    let cols := gapColumns l.1 e.point.1 V
    ColumnTiling l.1 e.point.1 cols ∧ ∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=cols := by
  obtain ⟨uv,ext⟩ := (endpoint_spec ..).mp utip
  have ue : u.1<e.point.1 := (ext e.l (upperVertices_subset _ e.edge.1)).trans_lt e.column.1
  obtain ⟨cand,eq⟩ := PointCertificate.exists_at uv (inside u uv ue.le)
  obtain ⟨d,hd,x,hx,xd⟩ := maxim.2 cand
  have de : d.origin.1<e.point.1 := by
    rcases lt_or_ge d.origin.1 e.point.1 with h|h
    · exact h
    · have lt := lt_of_le_of_ne h (e.no_vertex d.rays.vertex).symm
      exact (Set.disjoint_left.mp (cand.separated_by_equality d e.inner e.facing (eq ▸ ue) lt) hx xd).elim
  have present := members_mem.mpr ⟨hd,resident_interior d ltip,de⟩
  apply tiled_members Q maxim order l e.point (List.ne_nil_of_mem present) (fun v hv bound => inside v hv bound.2)
  · intro p hp minp
    obtain ⟨pq,_,pe⟩ := members_mem.mp hp
    have first (c : C) (hc : c ∈ Q.toFinset) : p.origin.1 ≤ c.origin.1 := by
      by_cases ce : c.origin.1<e.point.1
      · exact minp c (members_mem.mpr ⟨hc,resident_interior c ltip,ce⟩)
      · exact pe.le.trans (le_of_not_gt ce)
    exact ⟨tip_bounds ltip p.leftExit,PointCertificate.first_slab maxim p pq first uv ext (inside u uv ue.le)
      l (tip_front ((endpoint_spec ..).mp ltip).1)⟩
  · intro c hc last
    obtain ⟨cq,_,ce⟩ := members_mem.mp hc
    have ord : (SiteEnd.selected c).Ordered (.equality e) := ⟨ce,trivial⟩
    exact ⟨SiteEnd.gap_order _ _ ord,SiteEnd.gap_witness maxim _ _ ord (fun v hv r => inside v hv r.2)
      (fun d hd => (le_or_gt d.origin.1 c.origin.1).imp_right (fun h => le_of_not_gt (last d hd h)))
      (fun _ eq => SiteEnd.selected.inj eq ▸ cq) (by simp)⟩

theorem mixed_right (Q : List C) (maxim : PointCertificate.Maximal Q.toFinset) (order : Q.Pairwise (fun a b => a.origin.1<b.origin.1))
    {r u : Point} (rtip : endpoint (UpperChain T) false=some r) (utip : endpoint (UpperChain S) false=some u)
    (e : EdgeEquality S T ∅) (inside : ∀ v ∈ upperVertices S, e.point.1 ≤ v.1 → v ∈ interior B) :
    let V := (Q.map Selected.ofCertificate).filter (inBand (e.point.1,r.1))
    let cols := gapColumns e.point.1 r.1 V
    ColumnTiling e.point.1 r.1 cols ∧ ∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=cols := by
  obtain ⟨uv,ext⟩ := (endpoint_spec ..).mp utip
  have eu : e.point.1<u.1 := e.column.2.trans_le (ext e.r (upperVertices_subset _ e.edge.2.1))
  obtain ⟨cand,eq⟩ := PointCertificate.exists_at uv (inside u uv eu.le)
  obtain ⟨d,hd,x,hx,xd⟩ := maxim.2 cand
  have ed : e.point.1<d.origin.1 := by
    rcases lt_or_ge e.point.1 d.origin.1 with h|h
    · exact h
    · have lt := lt_of_le_of_ne h (e.no_vertex d.rays.vertex)
      exact (Set.disjoint_left.mp (d.separated_by_equality cand e.inner e.facing lt (eq ▸ eu)) xd hx).elim
  have present := members_mem.mpr ⟨hd,ed,resident_interior d rtip⟩
  apply tiled_members Q maxim order e.point r (List.ne_nil_of_mem present) (fun v hv bound => inside v hv bound.1)
  · intro p hp minp
    obtain ⟨pq,ep,_⟩ := members_mem.mp hp
    have ord : (SiteEnd.equality e).Ordered (.selected p) := ⟨ep,trivial⟩
    have adj : SiteEnd.Consecutive Q.toFinset (.equality e) (.selected p) := by
      intro d hd
      rcases le_or_gt d.origin.1 e.point.1 with le|lt
      · exact .inl le
      · exact .inr (minp d (members_mem.mpr ⟨hd,lt,resident_interior d rtip⟩))
    exact ⟨SiteEnd.gap_order _ _ ord,SiteEnd.gap_witness maxim _ _ ord (fun v hv b => inside v hv b.1) adj
      (by simp) (fun _ h => SiteEnd.selected.inj h ▸ pq)⟩
  · intro c hc last
    have cm := (members_mem.mp hc).1
    have all_ (d : C) (hd : d ∈ Q.toFinset) : d.origin.1 ≤ c.origin.1 :=
      le_of_not_gt (fun cd => last d hd cd (resident_interior d rtip))
    exact ⟨tip_bounds rtip c.rightExit,PointCertificate.last_slab maxim c cm all_ uv ext (inside u uv eu.le)
      r (tip_front ((endpoint_spec ..).mp rtip).1)⟩

end DCH.Merger.Exterior
