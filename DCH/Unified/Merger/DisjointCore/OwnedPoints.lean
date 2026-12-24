module
public import DCH.Unified.Merger.DisjointCore.UnlinkCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine
open scoped Classical
open TieBookWrapper (Heap)

variable {x : Data} {r : ℕ} {h g : Heap} {tab : IncidentTable}
  {v : Loc} {d : Bool} {c : Cut}

/-- No cut row can be the mutable cache of a lane vertex. -/
theorem Graph.cut_disjoint (a : Graph x r h) (mc : c ∈ x.cuts d) (mv : v ∈ x.all) :
    v.cache ∉ c.ids := by
  have nd := a.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  intro m
  exact nd.2.1.2.2 _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem mv))) _ (List.mem_flatMap.mpr ⟨_,Cut.both mc,m⟩) rfl

theorem LiveGraph.cut_points (a : LiveGraph x r h g tab) (m : c ∈ x.cuts d) :
    g.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    g.lookup c.right.cache = some (cutPointRow c.right.point) := by
  have mem (i) (n : i ∈ c.ids) : i ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨_,Cut.both m,n⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨l,u,_⟩ := (a.graph.lanes d).cut i hi
  exact ⟨a.cut_keep (mem _ (by simp [Cut.ids])) l,a.cut_keep (mem _ (by simp [Cut.ids])) u⟩

/-- Site-only heaps need not include the point rows. The enclosing live
graph supplies their exact contents for either descriptor slot. -/
theorem LiveGraph.stored_hit (a : LiveGraph x r h g tab) {b : BoundRec} {f : Heap}
    (st : b.stored x f) {l : Line} (ml : l ∈ b.line) (hit : v ∈ l.hitA ∨ v ∈ l.hitB) :
    g.lookup v.cache = some (cached v) ∨
      ∃ c ∈ x.cuts false ++ x.cuts true, (v = c.left ∨ v = c.right) ∧
        g.lookup v.cache = some (cutPointRow v.point) := by
  obtain ⟨_,_,_,ha,hb⟩ := st.2.2 l ml
  rcases hit.elim (ha.point v) (hb v) with m|⟨c,mc,eq⟩
  · exact .inl (a.placed.cache _ (List.mem_toFinset.mpr m))
  refine .inr ⟨_,mc,eq,?_⟩
  have pts := (List.mem_append.mp mc).elim (fun m => a.cut_points m) (fun m => a.cut_points m)
  rcases eq with rfl|rfl
  · exact pts.1
  exact pts.2

theorem Cut.released {k : Finset ℕ} (e : g.keys = c.eraseKeys k) :
    ∀ i ∈ c.ids, i ∉ g := by
  intro i m
  rw [← Finmap.mem_keys,e]
  simp [Cut.ids] at m
  rcases m with rfl|rfl|rfl <;> simp [Cut.eraseKeys]

end DCH.Unified.Merger.DisjointCore
