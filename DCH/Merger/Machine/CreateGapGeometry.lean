module

public import DCH.Merger.Machine.BridgeGapAtlas
public import DCH.Merger.Machine.BridgeGapComplete

/-! A strict gap between the source domains determines the endpoint
cells and the two source-facing cells before any persistent room is
written. Degenerate one-point sources are included. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay Capture
open scoped Classical

structure Ends (I : Inputs) (xs : Bool→List Cell) (g : Bool) where
  left : Cell
  right : Cell
  last : Cell
  first : Cell
  leftMem : left∈xs g
  rightMem : right∈xs (!g)
  atLast : (xs g).getLast?=some last
  atFirst : (xs (!g)).head?=some first
  separated : last.point.1<first.point.1
  gap : gapPartner I (left.point,right.point)
  rows : GapRows I xs (left.point,right.point) g ⟨last,first,right⟩ ⟨first,last,left⟩

theorem ends_of_domains (I : Inputs) (xs : Bool→List Cell) (g : Bool) (ok : I.Legal) (pts : ∀b,(xs b).map Cell.point=I.side b)
    (occupied : (I.side g).toFinset.Nonempty) (other : (I.side (!g)).toFinset.Nonempty)
    (split : DCH.Merger.Separated (I.side g).toFinset (I.side (!g)).toFinset) : Nonempty (Ends I xs g) := by
  have live (b) (m : (I.side b).toFinset.Nonempty) : xs b≠[] := by
    intro eq;have miss : I.side b=[] := by rw [←pts b,eq];rfl
    simp [miss] at m
  let a := (xs g).getLast (live g occupied)
  let b := (xs (!g)).head (live (!g) other)
  have am : a∈xs g := List.getLast_mem _
  have bm : b∈xs (!g) := List.head_mem _
  have last : (xs g).getLast?=some a := List.getLast?_eq_some_getLast _
  have first : (xs (!g)).head?=some b := List.head?_eq_some_head _
  have canon (i : Bool) : (xs i).map Cell.point=UpperChain (I.side i).toFinset := (pts i).trans (ok.side_canonical i)
  obtain ⟨⟨av,max_⟩,bv,min_⟩ := ends_spec g (canon g) (canon (!g)) last first
  have order := split _ (upperVertices_subset _ av) _ (upperVertices_subset _ bv)
  obtain ⟨e,⟨adj,ml,mr⟩,_⟩ := separated_edge av bv max_ min_ order
  obtain ⟨x,mx,px⟩ := List.mem_map.mp ((pts g).symm ▸ List.mem_toFinset.mp ml)
  obtain ⟨y,my,py⟩ := List.mem_map.mp ((pts (!g)).symm ▸ List.mem_toFinset.mp mr)
  have edge : Adjacent (upperVertices I.points) e.1 e.2 := side_union I g ▸ adj
  have event : BridgeEvent (I.side g).toFinset (I.side (!g)).toFinset e.1 e.2 a.point b.point := .gap av bv order max_ min_
  have mixed := (gap_assigned I g max_ min_ order edge ml mr).2.2
  rw [←px,←py] at edge mixed event adj
  rw [←px] at ml;rw [←py] at mr
  exact ⟨⟨x,y,a,b,mx,my,last,first,order,⟨edge,mixed,g,a.point,b.point,event,max_,min_,order⟩,
    ⟨rfl,rfl,⟨mr,adj,event⟩,⟨ml,adj,event⟩,⟨am,bm,my⟩,⟨bm,am,mx⟩⟩⟩⟩

end DCH.Merger.Physical.PaperReplace.GapCreate
