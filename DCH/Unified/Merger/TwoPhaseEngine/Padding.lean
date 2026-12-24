module
public import DCH.Unified.Merger.TwoPhaseEngine.Source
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

open ColumnRay FingerTree24SplitJoin CertRefine.PerturbBridge
variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

theorem column_order {w l h : Word} {q : ℕ} {a : Heap} {vs : List Loc}
    (tree : ColumnTree w l h vs q a) : (vs.map key).Pairwise (· < ·) := by
  obtain ⟨items,model,eq,_⟩ := tree.unpack
  have ord : (items.map FingerTree24Mut.Item.key).Pairwise (· < ·) := by
    rcases model with ⟨_,rfl,_⟩ | ⟨_,_,_,_,_,_,_,sorted,_⟩
    · exact .nil
    exact sorted
  have keys := congrArg (List.map Prod.fst) eq
  simp only [entries,columns,List.map_map,Function.comp_def] at keys
  rwa [←keys]

/-- Every guard in an empty public lane stores the same raw coordinates.
Their evaluated positions are distinct. -/
theorem empty_lane_key {z : Loc} {lane : List Loc}
    (src : lane.map Loc.point = source ⟨[],[]⟩ ∅ true) (m : z ∈ lane) :
    key z = 0 := by
  have here := List.mem_map_of_mem (f:=Loc.point) m
  rw [src] at here
  simp [source,wrap] at here
  rcases here with e|e|e|e <;> rw [key,e] <;> rfl

abbrev deleted (D : Directory) (r : ℕ) (u : Name) (p : Point) (f : Heap) (s : Opening.Mem) :=
  ReachableScan D r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] f s

theorem duplicate_keys (scan : deleted D r u p f s) :
    ¬ (scan.patch.rows.map key).Pairwise (· < ·) := by
  have zero : ∀ z ∈ scan.patch.rows, key z = 0 := by
    intro z m
    apply empty_lane_key (scan.scan.paths true).1
    rw [scan.patch.contiguous]
    simp [m]
  have west := zero scan.patch.west (by simp [PatchRows.rows])
  have east := zero scan.patch.east (by simp [PatchRows.rows])
  intro ord
  rw [List.pairwise_map] at ord
  have lt := (List.pairwise_cons.mp ord).1 scan.patch.east (by simp)
  exact lt.ne (west.trans east.symm)

theorem no_patch_tree (scan : deleted D r u p f s) :
    ∀ w l h q a, ¬ ColumnTree w l h scan.patch.rows q a :=
  fun _ _ _ _ _ tree => duplicate_keys scan (column_order tree)

theorem no_raw_view (scan : deleted D r u p f s) (a : Slab τ (ofScan scan)) :
    scan.patch.rows.map (fun z => z.point.pt) ≠ a.view.patch := by
  intro eq
  have ord := a.fr.edit.patch_sorted
  rw [←eq,List.pairwise_map] at ord
  exact duplicate_keys scan (List.pairwise_map.mpr ord)

theorem reachable_padding_of_fixed (p : Point)
    (fixed : ∀ {d r k u h}, CoreRep d r (single p) ∅ u k h → ChordInput r h true) :
    ∃ D r u f s, ∃ (scan : deleted D r u p f s),
      (∀ᶠ τ in levels, Nonempty (Slab τ (ofScan scan))) ∧
      ∀ w l h q a, ¬ ColumnTree w l h scan.patch.rows q a := by
  obtain ⟨D,r,k,u,h,f,s,rep,sp,cur,root,dir,input⟩ := single_call p
  obtain ⟨scan⟩ := reachable_scan_runs rep (fixed rep) (single_delete p) sp cur root dir input
  exact ⟨D,r,u,f,s,scan,slab_exists scan,no_patch_tree scan⟩

end DCH.Unified.Merger.TwoPhaseEngine
