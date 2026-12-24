module
public import DCH.Unified.Merger.TwoPhaseEngine.RefineSplit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

variable {i : ℕ} {left right : ColumnRay.Shot}

theorem Branch.geometry (out : Branch z s' t g (i+1) left right)
    (free : query.colors.Uncolored (i+1)) (rows : SliceRows a.point d.point u.rows)
    (points : z.inner.map (Loc.eval τ) = u.rows.items.map SiteInput.p) :
    ∃ hi : i < u.rows.size, ∃ hj : i < z.inner.length,
      let v := u.rows.get i hi
      (left.bound true).vertex.cache = z.inner[i].cache ∧ z.inner[i].eval τ = v.p ∧
      v.p.1 ∈ Set.Ioo a.point.1 d.point.1 ∧ (¬siteRed a.redExit v ∧ ¬siteBlue d.blueExit v) ∧
      SliceRows a.point v.p (u.rows.left (i+1) hi) ∧
      SliceRows v.p d.point (u.rows.right (i+1) hi) ∧
      left.site.inner.map (Loc.eval τ) = (u.rows.left (i+1) hi).items.map SiteInput.p ∧
      right.site.inner.map (Loc.eval τ) = (u.rows.right (i+1) hi).items.map SiteInput.p := by
  have hi : i < u.rows.size := free.real.2
  have len := congrArg List.length points
  simp at len
  have hj : i < z.inner.length := by omega
  obtain ⟨e,_,first,cache⟩ := out.pivot
  have lookup : z.entries[i]? = some e := by simpa [List.head?_drop] using first
  have index := (List.getElem?_eq_some_iff.mp lookup)
  obtain ⟨bound,rfl⟩ := index
  let v := u.rows.get i hi
  have mem : v ∈ u.rows.items := by
    rw [show v = u.rows.items[i]'(by simpa using hi) from (u.rows.atIndex i hi).symm]
    exact List.getElem_mem ..
  have un := query.uncolored i hi free
  refine ⟨hi,hj,?_,?_,a.pivot_interior d v (rows.contained v mem) un.1 un.2,
    un,(rows.split hi).1,(rows.split hi).2,?_,?_⟩
  · simpa [SiteData.entries] using cache.symm
  · have eq := congrArg (fun ys => ys[i]?) points
    simpa [List.getElem?_map,List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show i < u.rows.items.length by simpa using hi),
      u.rows.atIndex i hi] using eq
  · rw [out.xl,List.map_take,points,OracleArray.Slice.left_items,List.map_take]
  rw [out.xr,List.map_drop,points,OracleArray.Slice.right_items,List.map_drop]

theorem pivot_unique (pivot : PayloadPivot query) (free : query.colors.Uncolored i)
    (one : query.colors.beforeBlue.val ≤ query.colors.redEnd.val + 1) : i = pivot.rank+1 := by
  have alt := pivot.free
  unfold ProtectedColoring.Uncolored at free alt
  omega

theorem free_not_unique :
    ∃ c : ProtectedColoring 2, c.Uncolored 1 ∧ c.Uncolored 2 := by
  exact ⟨⟨0,2⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
