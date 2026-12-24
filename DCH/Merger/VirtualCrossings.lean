module

public import DCH.Merger.ExteriorCuts
import Mathlib.Tactic

/-! A finite crossing and an interior extreme of the inner chain determine
a mixed real/virtual streak. Its polarity follows from the first or last
crossing of the computed overlay. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay
open scoped Classical
variable {S T : Finset Point}

theorem extreme_gate_inside (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (d : Bool) {u : Point} (tip : endpoint (UpperChain S) d=some u) (inside : u ∈ interior (upperClosure T))
    {g : Gate} (gm : g ∈ gates (UpperChain S) (UpperChain T))
    (first : ∀ j ∈ gates (UpperChain S) (UpperChain T), if d then g.point.1 ≤ j.point.1 else j.point.1 ≤ g.point.1)
    (v : Point) (hv : v ∈ upperVertices S) (inb : if d then v.1 ≤ g.point.1 else g.point.1 ≤ v.1) :
    v ∈ interior (upperClosure T) := by
  obtain ⟨uv,ext⟩ := (endpoint_spec ..).mp tip
  obtain ⟨⟨e,eg⟩,sG,tG⟩ := gate_valid gp dis gm
  have ev : v.1 ≠ g.point.1 := by simpa only [eg] using e.no_vertex hv
  obtain ⟨⟨⟨l,hl,lu⟩,r,hr,ur⟩,ut⟩ := interior_iff_roof.mp inside
  have du : roof (UpperChain S) u.1 < roof (UpperChain T) u.1 := (RoofSite.vertex_height uv).symm.trans_lt ut
  have vs := (closure_iff_roof.mp hv.1).1
  have us := (closure_iff_roof.mp uv.1).1
  have excl (p : Point) (graphA : Graph (edges (UpperChain S)) p) (graphB : Graph (edges (UpperChain T)) p) :
      if d then g.point.1 ≤ p.1 else p.1 ≤ g.point.1 := by
    obtain ⟨j,hj,hp⟩ := (meetings_correct (upperChain_increasing S) (upperChain_increasing T) p).mpr ⟨graphA,graphB⟩
    have c : p.1=j.c.lo := (hp.1.2.trans_eq (meeting_single gp dis hj).symm).antisymm hp.1.1
    have f := first (.finite j) (gate_finite_mem.mpr hj)
    cases d <;> simpa only [Bool.false_eq_true,ite_false,ite_true,c,Gate.point,RoofContact.point] using f
  have roofGood (spanT : InnerSpan (UpperChain T) v.1) (good : roof (UpperChain S) v.1 < roof (UpperChain T) v.1) :=
    interior_iff_roof.mpr ⟨spanT,(RoofSite.vertex_height hv).trans_lt good⟩
  cases d with
  | true =>
    have ug := ext v (upperVertices_subset _ hv)
    have vg : v.1 < g.point.1 := lt_of_le_of_ne inb ev
    obtain ⟨r',hr',gr⟩ := tG.2
    apply roofGood ⟨⟨l,hl,lu.trans_le ug⟩,r',hr',vg.trans_le gr⟩
    by_contra! flip
    obtain ⟨p,bt,ya,yb⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T) ug (.inl ⟨du.le,flip⟩)
    obtain ⟨a,ha,au⟩ := us.1
    obtain ⟨b,hb,vb⟩ := vs.2
    exact (bt.2.trans_lt vg).not_ge (excl p
      ((graph_roof (upperChain_increasing S) _).mpr ⟨⟨⟨a,ha,au.trans bt.1⟩,b,hb,bt.2.trans vb⟩,ya⟩)
      ((graph_roof (upperChain_increasing T) _).mpr ⟨⟨⟨l,hl,lu.le.trans bt.1⟩,r',hr',bt.2.trans (vg.le.trans gr)⟩,yb⟩))
  | false =>
    have gu := ext v (upperVertices_subset _ hv)
    have gv : g.point.1 < v.1 := lt_of_le_of_ne inb ev.symm
    obtain ⟨l',hl',lg⟩ := tG.1
    apply roofGood ⟨⟨l',hl',lg.trans_lt gv⟩,r,hr,gu.trans_lt ur⟩
    by_contra! flip
    obtain ⟨p,bt,ya,yb⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T) gu (.inr ⟨flip,du.le⟩)
    obtain ⟨a,ha,av⟩ := vs.1
    obtain ⟨b,hb,ub⟩ := us.2
    exact (gv.trans_le bt.1).not_ge (excl p
      ((graph_roof (upperChain_increasing S) _).mpr ⟨⟨⟨a,ha,av.trans bt.1⟩,b,hb,bt.2.trans ub⟩,ya⟩)
      ((graph_roof (upperChain_increasing T) _).mpr ⟨⟨⟨l',hl',lg.trans (gv.le.trans bt.1)⟩,r,hr,bt.2.trans ur.le⟩,yb⟩))

theorem first_gate {A B : List Point} {g : Gate}
    (order : (gates A B).Pairwise (fun a b => a.point.1 ≤ b.point.1)) (head_ : (gates A B).head?=some g) :
    g ∈ gates A B ∧ ∀ x ∈ gates A B, g.point.1 ≤ x.point.1 := by
  generalize h : gates A B=L at *
  cases L with
  | nil => contradiction
  | cons p ps =>
    obtain rfl := Option.some.inj head_
    exact ⟨List.mem_cons_self,fun _ hx => (List.mem_cons.mp hx).elim (fun e => e ▸ le_rfl) (fun m => (List.pairwise_cons.mp order).1 _ m)⟩

theorem last_gate {A B : List Point} {g : Gate}
    (order : (gates A B).Pairwise (fun a b => a.point.1 ≤ b.point.1)) (last_ : (gates A B).getLast?=some g) :
    g ∈ gates A B ∧ ∀ x ∈ gates A B, x.point.1 ≤ g.point.1 := by
  generalize h : gates A B=L at *
  induction L using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs p _ =>
    have e : g=p := by simpa using last_.symm
    subst g
    refine ⟨by simp,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact (List.pairwise_append.mp order).2.2 _ m _ (by simp)
    · obtain rfl : x=p := by simpa using m
      exact le_rfl

end DCH.Merger.Exterior
