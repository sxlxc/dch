module
public import DCH.Unified.Merger.DisjointCore.PlaceBoth
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

def write (g : Heap) (tab : IncidentTable) (o : OwnerRec) :=
  setOwners g (tab o.left) (tab o.right) (tab o.leftSrc) (tab o.rightSrc) o

def ends (x : Data) (o : OwnerRec) := o.left ∈ x.all ∧ o.right ∈ x.all ∧
  o.leftSrc ∈ x.all ∧ o.rightSrc ∈ x.all

variable {o : OwnerRec} {v : Loc} {i : ℕ} {r : Row}

theorem internal (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (m : i ∈ x.all.map Loc.node ∨ i ∈ x.both.flatMap SiteData.ids)
    (lk : h.lookup i = some r) : g.lookup i = some r := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  refine (a.keep _ (Finmap.mem_of_lookup_eq_some lk) ?_).trans lk
  intro w q
  have n := List.mem_toFinset.mp q
  have off (k) (l : k ∈ x.all.map Loc.addr ++ x.all.map Loc.cache) : i ≠ k := by
    rcases m with e|e
    · exact (nd.2.1.1.2.2 _ l _ e).symm
    exact (nd.2.2.2 _ (List.mem_append_left _ (List.mem_append_left _ l)) _ e).symm
  exact ⟨off _ (List.mem_append_left _ (List.mem_map_of_mem n)),
    off _ (List.mem_append_right _ (List.mem_map_of_mem n))⟩

theorem follow (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (sp : Split s.heap g f) (m : v ∈ x.all) : OwnerPath s.heap v (tab v) := by
  obtain ⟨⟨_,lk,p,c⟩,rd⟩ := a.indexed graph m (List.mem_toFinset.mpr m)
  refine ⟨⟨⟨_,sp.read lk,p,.inl c⟩,sp.read rd⟩,?_⟩
  obtain ⟨b,n⟩ : ∃ b, v ∈ x.lane b :=
    (List.mem_append.mp m).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp n
  open MergerReplace.Search in
    have len : j < (model ((x.lane b).map Loc.point)).length := by simp [model,hj]
    have node := (graph.lanes b).tagged.nodeRow j len
    rw [show atAddr ((x.lane b).map Loc.node) j = (x.lane b)[j].node by simp [atAddr,hj]] at node
    refine ⟨_,sp.read (internal graph a (.inl (List.mem_map_of_mem m)) node),?_⟩
    simp [TaggedBridgeSearch.taggedRow,atAddr,hj]

theorem assign (graph : Graph x root h) (a : Placement h g x.all.toFinset tab) (e : ends x o) :
    Placement h (write g tab o) x.all.toFinset (tab.assign o) := by
  have keep (k) (m : k ∈ h) : (write g tab o).lookup k = g.lookup k := by
    have diff (w) (n : w ∈ x.all) : (tab w).addr ≠ k :=
      fun eq => a.fresh w (List.mem_toFinset.mpr n) (eq.symm ▸ m)
    exact setOwners_away (diff _ e.1) (diff _ e.2.1) (diff _ e.2.2.1) (diff _ e.2.2.2)
  refine ⟨?_,a.fresh,a.inj,fun v m => setOwners_read (a.rows v m),?_,?_,?_⟩
  · simp only [write,setOwners,updField_keys];exact a.keys
  · exact fun v m _ lk => (keep _ (Finmap.mem_of_lookup_eq_some lk)).trans (a.loc v m _ lk)
  · exact fun v m => (keep _ (Finmap.mem_of_lookup_eq_some
      (graph.baseRows (List.mem_toFinset.mp m)).1)).trans (a.cache v m)
  exact fun i m d => (keep _ m).trans (a.keep i m d)

theorem frame (a : Placement h g x.all.toFinset tab) (e : ends x o) (sp : Split s.heap g f) :
    Split (write s.heap tab o) (write g tab o) f := by
  have keys (v) (m : v ∈ x.all) := Finmap.mem_of_lookup_eq_some (a.rows v (List.mem_toFinset.mpr m))
  exact (((sp.poke (n:=some (tab o.left).addr) (by rintro _ ⟨⟩;exact keys _ e.1) 0
    (.ptr o.addr)).poke (n:=some (tab o.right).addr)
    (by rintro _ ⟨⟩;simpa [← Finmap.mem_keys] using keys _ e.2.1) 1 (.ptr o.addr)).poke
    (n:=some (tab o.leftSrc).addr) (by rintro _ ⟨⟩;simpa [← Finmap.mem_keys] using keys _ e.2.2.1)
    2 (.ptr o.addr)).poke (n:=some (tab o.rightSrc).addr)
    (by rintro _ ⟨⟩;simpa [← Finmap.mem_keys] using keys _ e.2.2.2) 3 (.ptr o.addr)

end DCH.Unified.Merger.DisjointCore.Placement
