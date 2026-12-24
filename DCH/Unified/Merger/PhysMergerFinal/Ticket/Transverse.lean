module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardSlab
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Wire
import Mathlib.Tactic

/-! A reverse piece begins where the edited lane falls below the stationary lane. It ends where the stationary lane falls below the edited one. This fixes which chain supplies each bypass source. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open DCH.Merger Overlay Set
open DisjointCore PerturbCmp CrossingWire

variable {S T U : Finset Point} {H : Finset Shortcut} {d : Bool}
  {A : Inputs} {τ : Params} {q : Edges} {b : Bool} {l r : Loc}

def slopeOrder (d : Bool) (e : EdgeEquality S T H) (f : EdgeEquality T S ∅) :=
  if d then edgeSlope f.l f.r < edgeSlope e.l e.r else edgeSlope e.l e.r < edgeSlope f.l f.r

theorem edge_height (e : EdgeEquality S T H) :
    e.point.2 = edgeHeight e.l e.r e.point.1 :=
  e.height.trans (edge_roof e.edge (Ioo_subset_Icc_self e.column))

theorem transverse {a c : ℝ} (e : EdgeEquality S T H) (f : EdgeEquality T S ∅)
    (same : f.point = e.point)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (clip : upperClosure U = clippedRegion (upperClosure T) H)
    (width : a < c) (edge : e.point.1 = if d then a else c)
    (inv : ∀ x ∈ Ioo a c, roof (UpperChain U) x < roof (UpperChain S) x) :
    slopeOrder d e f := by
  have col := f.column
  have ht := edge_height f
  rw [same] at col ht
  have eq := (edge_height e).symm.trans ht
  have diff (x : ℝ) (p : x ∈ Ioo a c)
      (s : x ∈ Icc e.l.1 e.r.1) (t : x ∈ Icc f.l.1 f.r.1) :
      edgeHeight f.l f.r x < edgeHeight e.l e.r x := by
    apply lt_of_not_ge
    intro le
    have m : (x,edgeHeight e.l e.r x) ∈ upperClosure S :=
      (mem_upperClosure_over_edge e.edge s).mpr le_rfl
    have old := (clipped_classification cuts m).1.mpr
      ((mem_upperClosure_over_edge f.edge t).mpr le)
    rw [←clip] at old
    apply (inv _ p).not_ge
    rw [edge_roof e.edge s]
    exact (closure_iff_roof.mp old).2
  cases d
  · change e.point.1 = c at edge
    subst c
    obtain ⟨x,early,late⟩ := exists_between (max_lt width (max_lt e.column.1 col.1))
    obtain ⟨a,b,c⟩ := And.imp_right max_lt_iff.mp (max_lt_iff.mp early)
    have lt := diff x ⟨a,late⟩ ⟨b.le,(late.trans e.column.2).le⟩ ⟨c.le,(late.trans col.2).le⟩
    change edgeSlope e.l e.r < edgeSlope f.l f.r
    apply lt_of_not_ge
    intro bad
    unfold edgeHeight at eq lt
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr late.le)]
  change e.point.1 = a at edge
  subst a
  obtain ⟨x,early,late⟩ := exists_between (lt_min width (lt_min e.column.2 col.2))
  obtain ⟨a,b,c⟩ := And.imp_right lt_min_iff.mp (lt_min_iff.mp late)
  have lt := diff x ⟨early,a⟩ ⟨(e.column.1.trans early).le,b.le⟩ ⟨(col.1.trans early).le,c.le⟩
  change edgeSlope f.l f.r < edgeSlope e.l e.r
  apply lt_of_not_ge
  intro bad
  unfold edgeHeight at eq lt
  nlinarith [mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr early.le)]

theorem wire_canonical
    (e : EdgeEquality (A.side (!b)).toFinset (A.side b).toFinset H)
    (f : EdgeEquality (A.side b).toFinset (A.side (!b)).toFinset ∅)
    (same : f.point = e.point)
    (sa : q.a.side = !b) (sc : q.c.side = b)
    (lo : q.a.eval τ = e.l) (hi : q.b.eval τ = e.r)
    (adj : Adjacent (upperVertices (A.side b).toFinset) (q.c.eval τ) (q.d.eval τ))
    (mark : e.point ∈ segment ℝ (q.c.eval τ) (q.d.eval τ))
    (side : l.side = q.source.side) (other : r.side = !l.side)
    (left : (l.eval τ).1 < e.point.1) (right : e.point.1 < (r.eval τ).1)
    (order : slopeOrder q.east e f) (i : ℕ) :
    OwnerRec.canonical τ A ⟨i,l,r,q.source,q.target⟩ := by
  have ht := edge_height f
  have col := f.column
  rw [same] at col ht
  obtain ⟨cl,cr⟩ := Prod.mk.inj (matching_edges f adj (by rw [same];exact mark))
  refine ⟨other,?_⟩
  change BridgeEvent (A.side l.side).toFinset (A.side r.side).toFinset
    (l.eval τ) (r.eval τ) (q.source.eval τ) (q.target.eval τ)
  rw [other,side]
  cases eq : q.east <;> rw [eq] at order
  · rw [show q.source = q.a by simp [Edges.source,eq],
      show q.target = q.d by simp [Edges.target,eq],sa,Bool.not_not,lo,cr]
    exact .transverse _ _ _ e.edge f.edge e.column col (edge_height e) ht order ⟨left,right⟩
  rw [show q.source = q.c by simp [Edges.source,eq],
    show q.target = q.b by simp [Edges.target,eq],sc,cl,hi]
  exact .transverse _ _ _ f.edge e.edge col e.column ht (edge_height e) order ⟨left,right⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
