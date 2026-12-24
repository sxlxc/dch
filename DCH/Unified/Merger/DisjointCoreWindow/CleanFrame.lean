module
public import DCH.Unified.Merger.DisjointCoreWindow.CleanSplice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing
open DCH.JoinDelete.Physical (Directory)
open InitLane (Wide)

variable {D : Directory} {r i : ℕ} {b flip : Bool} {xs : List Point} {h g k w f : Heap}
  {x : Data} {a : Anchors} {lo hi : Loc} {base tab : IncidentTable} {dead : Finset ℕ}

def OutsideLane (x : Data) (i : ℕ) := i ∉ laneIds x

theorem LinkedRows.outside {y z : Wide} {u : IncidentRec}
    (joined : LinkedRows D b flip xs a lo hi u w f y z)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ core, Split z.heap core f ∧ ∀ i ∈ w, OutsideLane x i →
      (flip = true ∨ i ≠ u.addr) → core.lookup i = w.lookup i := by
  have sub : [lo,a.pivot,hi] ⊆ x.all := fun _ m => inAll (anchor_lane n m)
  have away {i} (off : OutsideLane x i) (v : Loc) (m : v ∈ [lo,a.pivot,hi]) :
      Avoids i (pins v) ∧ i ≠ v.cache := by
    have mv := sub m
    exact ⟨⟨fun e => off (e.symm ▸ List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem mv))),fun e => off (e.symm ▸ List.mem_append_right _
        (List.mem_map_of_mem mv))⟩,fun e => off (e.symm ▸ List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem mv)))⟩
  cases flip
  · have att : Attached D b xs lo hi (stripped a u w) f y z := joined.result
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,part,_,ends,sp⟩ := att.layout
    refine ⟨_,sp,fun j m off fresh => ?_⟩
    obtain ⟨⟨loc,node⟩,cache⟩ := away off a.pivot (by simp)
    change j ≠ a.pivot.addr at loc
    change j ≠ a.pivot.node at node
    have eq : (stripped a u w).lookup j = w.lookup j := by
      rw [stripped,Anchors.rest,Finmap.lookup_erase_ne loc,Finmap.lookup_erase_ne cache,
        Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne (fresh.resolve_left (by decide))]
    have old : j ∈ stripped a u w := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp m
    exact (attached_away ends (away off lo (by simp)).1 (away off hi (by simp)).1
      (fun hit => part.sep _ hit (Finmap.mem_union.mpr (.inl old)))).trans eq
  obtain ⟨_,_,_,sp,_⟩ := joined.result
  refine ⟨_,sp,fun j _ off _ => ?_⟩
  obtain ⟨⟨_,node⟩,cache⟩ := away off a.pivot (by simp)
  change j ≠ a.pivot.node at node
  rw [lowerRows,Finmap.lookup_insert_of_ne _ node,Finmap.lookup_insert_of_ne _ cache]

theorem tag_index_off (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (idx : tag x tab i ≠ none) : OutsideLane x i ∧ ¬ ArchiveKey x r i := by
  refine ⟨fun m => idx (tag_lane live log m),?_⟩
  rintro (rfl|m)
  · exact idx (root_tag live log)
  rw [both_eq] at m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact idx (tag_site live log (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids]⟩))

theorem tag_incident_inj (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    {v p : Loc} (mv : v ∈ x.all) (mp : p ∈ x.all) (diff : v ≠ p) :
    (tab v).addr ≠ (tab p).addr := by
  rw [(log.static _).1,(log.static _).1]
  exact fun eq => diff (live.placed.inj _ (List.mem_toFinset.mpr mv) _ (List.mem_toFinset.mpr mp) eq)

end DCH.Unified.Merger.DisjointCoreWindow
