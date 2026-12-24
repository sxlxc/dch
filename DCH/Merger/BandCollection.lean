module

public import DCH.Merger.EndBands
import Mathlib.Tactic

/-! Collect certified real and virtual intervals in their geometric order. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅

abbrev Span := Point × Point
def Span.cols (p : Span) : ColumnBand := (p.1.1,p.2.1)

def core (hits : List Gate) : List Span :=
  ((neighbors hits).filter (fun (a,b) => decide (a.point.1<b.point.1) && a.opens)).map (fun (a,b) => (a.point,b.point))

def collection (A B : List Point) : List Span :=
  let hits := gates A B
  if hits.isEmpty then (containedBand A B).toList else
    (endBand A B hits true).toList ++ core hits ++ (endBand A B hits false).toList

theorem core_cols (A B : List Point) : (core (gates A B)).map Span.cols=realBands A B := by
  simp only [core,realBands,List.map_map]
  rfl

theorem core_mem {hits : List Gate} {p : Span} : p ∈ core hits ↔
    ∃ a b, (a,b) ∈ neighbors hits ∧ a.point.1<b.point.1 ∧ a.opens=true ∧ p=(a.point,b.point) := by
  simp [core]
  grind

theorem endBand_info {A B hits d p} : endBand A B hits d=some p ↔ ∃ u l g,
    tipInside A B d=some u ∧ endpoint B d=some l ∧ firstLast hits d=some g ∧ p=(if d then (l,g.point) else (g.point,l)) := by
  simp [endBand,Option.bind_eq_some_iff]
  grind

theorem containedBand_info {A B p} : containedBand A B=some p ↔ ∃ u v,
    tipInside A B true=some u ∧ tipInside A B false=some v ∧ endpoint B true=some p.1 ∧ endpoint B false=some p.2 := by
  simp [containedBand,Option.bind_eq_some_iff]
  grind

theorem gate_contact {g : Gate} (mem : g ∈ gates (UpperChain S) (UpperChain T)) :
    g.point ∈ upperHull S ∧ g.point ∈ upperHull T := by
  cases g with
  | side d z => exact ((sideHit_spec.mp (gate_side_mem.mp mem)).2).contact
  | finite m =>
    have hm := gate_finite_mem.mp mem
    obtain ⟨a,b,i⟩ := record_info hm
    obtain ⟨onA,onB⟩ := RoofContact.on hm ⟨le_rfl,(intersect_bounds i).2.1⟩
    exact ⟨(upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,a,onA⟩),(upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,b,onB⟩)⟩

def Ends (S T : Finset Point) (p : Span) :=
  ((p.1 ∈ upperHull S ∧ p.1 ∈ upperHull T) ∨ endpoint (UpperChain T) true=some p.1) ∧
  ((p.2 ∈ upperHull S ∧ p.2 ∈ upperHull T) ∨ endpoint (UpperChain T) false=some p.2)

theorem collection_valid (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (Q : List C)
    (maxim : PointCertificate.Maximal Q.toFinset) (order : Q.Pairwise (fun a b => a.origin.1<b.origin.1))
    {p : Span} (mem : p ∈ collection (UpperChain S) (UpperChain T)) : Tiled Q p ∧ Ends S T p := by
  let A := UpperChain S
  let B := UpperChain T
  change p ∈ collection A B at mem
  by_cases nil : gates A B=[]
  · have yes : containedBand A B=some p := by simpa [collection,nil,A,B] using mem
    obtain ⟨_,_,_,_,l,r⟩ := containedBand_info.mp yes
    exact ⟨containedBand_tiled Q maxim order nil yes,.inr l,.inr r⟩
  · have rm : p ∈ (endBand A B (gates A B) true).toList ++ core (gates A B) ++ (endBand A B (gates A B) false).toList := by
      simpa only [collection,List.isEmpty_iff,ite_eq_right nil] using mem
    rcases List.mem_append.mp rm with left|right
    · rcases List.mem_append.mp left with left|inside
      · have got := Option.mem_toList.mp left
        obtain ⟨_,l,g,_,ext,edge,rfl⟩ := endBand_info.mp got
        exact ⟨endBand_tiled gp dis Q maxim order true _ got,.inr ext,.inl (gate_contact (first_gate (gates_order gp dis) edge).1)⟩
      · obtain ⟨a,b,nb,w,o,rfl⟩ := core_mem.mp inside
        obtain ⟨l,r,decomp⟩ := neighbors_split nb
        have ma : a ∈ gates A B := decomp ▸ List.mem_append_right _ List.mem_cons_self
        have mb : b ∈ gates A B := decomp ▸ List.mem_append_right _ (.tail _ List.mem_cons_self)
        obtain ⟨⟨e,ea⟩,_,_⟩ := gate_valid gp dis ma
        obtain ⟨⟨f,fb⟩,_,_⟩ := gate_valid gp dis mb
        obtain ⟨s,t,columns,_,inside'⟩ := gate_ordinary gp dis nb w o
        have loc : (SiteEnd.equality e).Inside (.equality f) := by
          intro v hv h
          apply inside' _ hv
          change v.1 ∈ Icc s.point.1 t.point.1
          change v.1 ∈ Icc e.point.1 f.point.1 at h
          rw [←(Prod.mk.inj columns).1,←(Prod.mk.inj columns).2]
          simpa only [ea,fb] using h
        have h := scan_streak maxim order e f (by simpa only [ea,fb] using w) loc
        rw [ea,fb] at h
        obtain ⟨tile,⟨gs,coords,_⟩,_⟩ := h
        have ac := gate_contact ma
        have bc := gate_contact mb
        exact ⟨⟨tile,⟨gs,coords⟩,ac.2,bc.2⟩,.inl ac,.inl bc⟩
    · have got := Option.mem_toList.mp right
      obtain ⟨_,l,g,_,ext,edge,rfl⟩ := endBand_info.mp got
      exact ⟨endBand_tiled gp dis Q maxim order false _ got,.inl (gate_contact (last_gate (gates_order gp dis) edge).1),.inr ext⟩

theorem collection_order (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    (collection (UpperChain S) (UpperChain T)).Pairwise (fun a b => a.2.1 ≤ b.1.1) := by
  let A := UpperChain S
  let B := UpperChain T
  let hits := gates A B
  have ord : hits.Pairwise (fun a b => a.point.1 ≤ b.point.1) := gates_order gp dis
  have single (o : Option Span) : o.toList.Pairwise (fun a b => a.2.1 ≤ b.1.1) := by cases o <;> simp
  have mid : (core hits).Pairwise (fun a b => a.2.1 ≤ b.1.1) :=
    List.pairwise_map.mp ((core_cols A B) ▸ realBands_order gp dis : ((core hits).map Span.cols).Pairwise (fun p q => p.2 ≤ q.1))
  change (if hits.isEmpty then (containedBand A B).toList else (endBand A B hits true).toList ++ core hits ++ (endBand A B hits false).toList).Pairwise _
  split
  · exact single _
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨single _,mid,?_⟩,single _,?_⟩
    · intro p hp q hq
      obtain ⟨_,_,a,_,_,ha,rfl⟩ := endBand_info.mp (Option.mem_toList.mp hp)
      obtain ⟨b,c,pair,_,_,rfl⟩ := core_mem.mp hq
      obtain ⟨x,y,eq⟩ := neighbors_split pair
      exact (first_gate ord ha).2 b (show b ∈ hits from eq ▸ List.mem_append_right _ List.mem_cons_self)
    · intro p hp q hq
      obtain ⟨_,_,c,_,_,hc,rfl⟩ := endBand_info.mp (Option.mem_toList.mp hq)
      have last := (last_gate ord hc).2
      rcases List.mem_append.mp hp with prior|inCore
      · obtain ⟨_,_,a,_,_,ha,rfl⟩ := endBand_info.mp (Option.mem_toList.mp prior)
        exact last a (first_gate ord ha).1
      · obtain ⟨a,b,pair,_,_,rfl⟩ := core_mem.mp inCore
        obtain ⟨x,y,eq⟩ := neighbors_split pair
        exact last b (show b ∈ hits from eq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self))

end DCH.Merger.Exterior
