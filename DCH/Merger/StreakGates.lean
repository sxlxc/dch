module

public import DCH.Merger.EventStreams
import Mathlib.Tactic

/-! Finite endpoints of an inner streak, including a crossing of the inner
roof with the vertical side of the outer hull. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

inductive Gate where
  | finite (m : RoofContact)
  | side (d : Bool) (e : Tagged)

def Gate.point : Gate → Point
  | .finite m => m.point m.c.lo
  | .side _ e => e.point

def Gate.opens : Gate → Bool
  | .finite m => decide (edgeSlope m.a.l m.a.r < edgeSlope m.b.l m.b.r)
  | .side _ _ => true

def sideGate (A B : List Point) (d : Bool) := ((sideHit A B d).map (Gate.side d)).toList

def gates (A B : List Point) := sideGate A B true ++ (meetings A B).map Gate.finite ++ sideGate A B false

theorem mem_sideGate {A B d g} : g ∈ sideGate A B d ↔ ∃ z, sideHit A B d=some z ∧ g=.side d z := by
  cases h : sideHit A B d <;> simp [sideGate,h]

theorem gate_finite_mem {A B : List Point} {m : RoofContact} : Gate.finite m ∈ gates A B ↔ m ∈ meetings A B := by
  simp [gates,mem_sideGate]

theorem gate_side_mem {A B : List Point} {d : Bool} {e : Tagged} :
    Gate.side d e ∈ gates A B ↔ sideHit A B d=some e := by
  cases d <;> simp [gates,mem_sideGate]

theorem gate_valid {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {g : Gate} (mem : g ∈ gates (UpperChain S) (UpperChain T)) :
    (∃ e : EdgeEquality S T ∅, e.point=g.point) ∧ Spans (UpperChain S) g.point.1 ∧ Spans (UpperChain T) g.point.1 := by
  cases g with
  | finite m =>
    have hm := gate_finite_mem.mp mem
    have w := (intersect_bounds (record_info hm).2.2).2.1
    obtain ⟨a,b⟩ := RoofContact.on hm ⟨le_rfl,w⟩
    obtain ⟨ma,mb,_⟩ := record_info hm
    have ga : Graph (edges (UpperChain S)) _ := ⟨_,ma,a⟩
    have gb : Graph (edges (UpperChain T)) _ := ⟨_,mb,b⟩
    exact ⟨RoofContact.record hm ⟨le_rfl,w⟩ (proper_edge gp dis ma a ((upperHull_iff_graph_or_ray _).mpr (.inl gb))).2,
      ((graph_roof (upperChain_increasing S) _).mp ga).1,((graph_roof (upperChain_increasing T) _).mp gb).1⟩
  | side d z =>
    have s := (sideHit_spec.mp (gate_side_mem.mp mem)).2
    have contact := s.contact.2
    obtain ⟨tip,hd,⟨⟨l,hl,ll⟩,r,hr,rr⟩,_,col⟩ := s
    have hs : Spans (UpperChain S) z.point.1 := col ▸ ⟨⟨l,hl,ll.le⟩,r,hr,rr.le⟩
    have tv := ((endpoint_spec ..).mp hd).1
    have ht := (closure_iff_roof.mp tv.1).1
    have graph := (graph_roof (upperChain_increasing S) z.point).mpr ⟨hs,col ▸ rfl⟩
    obtain ⟨edge,me,on_⟩ := graph
    obtain ⟨adj,strict⟩ := proper_edge gp dis me on_ contact
    exact ⟨⟨⟨z.point,_,_,adj,openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight strict.1 strict.2 on_.2),
      strict,by simpa [clippedRegion,upperHull] using contact⟩,rfl⟩,hs,by simpa only [Gate.point,col] using ht⟩

theorem sideGate_order {A : List Point} {T : Finset Point} {d : Bool} {e : Gate}
    (mem : e ∈ sideGate A (UpperChain T) d) {x : ℝ} (span : Spans (UpperChain T) x) :
    if d then e.point.1 ≤ x else x ≤ e.point.1 := by
  obtain ⟨z,hit,rfl⟩ := mem_sideGate.mp mem
  obtain ⟨tip,atEnd,_,_,col⟩ := (sideHit_spec.mp hit).2
  obtain ⟨_,ext⟩ := (endpoint_spec ..).mp atEnd
  obtain ⟨⟨l,hl,left⟩,r,hr,right⟩ := span
  cases d with
  | true => simpa only [Gate.point,col,ite_true] using (ext l (upperVertices_subset _ (mem_upperChain.mp hl))).trans left
  | false => simpa only [Gate.point,col,Bool.false_eq_true,ite_false] using right.trans (ext r (upperVertices_subset _ (mem_upperChain.mp hr)))

theorem sideGate_single (A B : List Point) (d : Bool) {R : Gate → Gate → Prop} : (sideGate A B d).Pairwise R := by
  unfold sideGate
  cases sideHit A B d <;> simp

theorem gates_order {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    (gates (UpperChain S) (UpperChain T)).Pairwise (fun a b => a.point.1 ≤ b.point.1) := by
  let A := UpperChain S
  let B := UpperChain T
  have span (g : Gate) (h : g ∈ gates A B) := (gate_valid gp dis h).2.2
  have finite : ((meetings A B).map Gate.finite).Pairwise (fun a b => a.point.1 ≤ b.point.1) := by
    apply List.pairwise_map.mpr
    exact (meetings_ordered (upperChain_increasing S) (upperChain_increasing T)).imp_of_mem
      fun h _ before => ((intersect_bounds (record_info h).2.2).2.1).trans before
  change ((sideGate A B true ++ (meetings A B).map Gate.finite) ++ sideGate A B false).Pairwise _
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨sideGate_single ..,finite,?_⟩,sideGate_single ..,?_⟩
  · intro a ha b hb
    exact sideGate_order ha (span b (List.mem_append_left _ (List.mem_append_right _ hb)))
  · intro a ha b hb
    exact sideGate_order hb (span a (List.mem_append_left _ ha))

theorem no_gate_between {L : List Gate} {a b : Gate} (pair : (a,b) ∈ neighbors L)
    (ordered : L.Pairwise (fun a b => a.point.1 ≤ b.point.1)) {g : Gate} (mem : g ∈ L) :
    g.point.1 ∉ Ioo a.point.1 b.point.1 := by
  obtain ⟨l,r,rfl⟩ := neighbors_split pair
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp ordered
  rcases List.mem_append.mp mem with h|h
  · exact fun bt => bt.1.not_ge (cross _ h _ List.mem_cons_self)
  rcases List.mem_cons.mp h with rfl|h
  · exact fun bt => bt.1.false
  rcases List.mem_cons.mp h with rfl|h
  · exact fun bt => bt.2.false
  exact fun bt => bt.2.not_ge ((List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 _ h)

end DCH.Merger.Overlay
