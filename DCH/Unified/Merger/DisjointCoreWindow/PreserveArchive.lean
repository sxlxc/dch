module
public import DCH.Unified.Merger.DisjointCoreWindow.SpliceCleared
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

def ArchiveKey (x : Data) (r i : ℕ) := i = r ∨ i ∈ both (archives x)

variable {x : Data} {r i : ℕ} {h g k w : Heap} {base tab : IncidentTable} {dead : Finset ℕ}
  {s : Store R_win 10} {a : Anchors} {lo hi : Loc} {b : Bool}

theorem archive_off (graph : Graph x r h) (m : ArchiveKey x r i)
    {j} (n : j ∈ laneIds x) : i ≠ j := by
  obtain ⟨root,site⟩ := lane_away graph _ n
  exact fun e => m.elim (fun q => root (e.symm.trans q)) (fun q => site (e ▸ q))

theorem archive_old (graph : Graph x r h) (m : ArchiveKey x r i) : i ∈ h := by
  rcases m with rfl|q
  · exact Finmap.mem_of_lookup_eq_some graph.header
  rw [both_eq] at q
  obtain ⟨z,n,rfl⟩ := List.mem_map.mp q
  rw [← Finmap.mem_keys,graph.cover,List.mem_toFinset]
  exact .tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,n,by simp [SiteData.ids]⟩))

theorem archive_mem (det : Detached x r k w s) (live : LiveGraph x r h g base)
    (log : ReleaseLog x g base ∅ k tab dead) (m : ArchiveKey x r i) : i ∈ w := by
  rcases m with rfl|q
  · exact Finmap.mem_of_lookup_eq_some det.root
  rw [← Finmap.mem_keys,det.keys,Finmap.mem_keys]
  exact (of_log live log).mem q

theorem detached_strip (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (m : ArchiveKey x r i) (mp : a.pivot ∈ x.all) :
    (stripped a (tab a.pivot) w).lookup i = w.lookup i := by
  have fresh : i ≠ (tab a.pivot).addr := fun e => log.fresh live _ mp (e ▸ archive_old live.graph m)
  have off := @archive_off x r i h live.graph m
  rw [stripped,Anchors.rest,Finmap.lookup_erase_ne
    (off (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mp)))),
    Finmap.lookup_erase_ne (off (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mp)))),
    Finmap.lookup_erase_ne (off (List.mem_append_right _ (List.mem_map_of_mem mp))),
    Finmap.lookup_erase_ne fresh]

def Avoids (i : ℕ) (p : Pair) := i ≠ p.loc ∧ i ≠ p.node

theorem avoids_pins (graph : Graph x r h) (m : ArchiveKey x r i) {v} (n : v ∈ x.all) :
    Avoids i (pins v) :=
  ⟨archive_off graph m (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem n))),
    archive_off graph m (List.mem_append_right _ (List.mem_map_of_mem n))⟩

theorem join_away {a b : Pair} (h : Heap) (l : Avoids i a) (u : Avoids i b) :
    (joinPair h a b).lookup i = h.lookup i := by
  rw [joinPair,updField_lookup_ne _ _ (mt Option.some.inj u.2.symm),
    updField_lookup_ne _ _ (mt Option.some.inj l.2.symm),
    updField_lookup_ne _ _ (mt Option.some.inj u.1.symm),
    updField_lookup_ne _ _ (mt Option.some.inj l.1.symm)]

theorem attached_away {e ls ads} {t : Wide} (ends : Ends t w ls ads e)
    (l : Avoids i (pins lo)) (u : Avoids i (pins hi)) (out : i ∉ w) :
    (linked (w ∪ h) (pins lo) (pins hi) e).lookup i = h.lookup i := by
  cases ends with
  | empty => rw [linked,join_away _ l u,Finmap.lookup_union_right out]
  | @segment _ _ e _ ins =>
    have ne {j} (m : j ∈ w) : i ≠ j := fun eq => out (eq.symm ▸ m)
    rw [linked,join_away _ (show Avoids i e.stop from ⟨ne ins.2.1,ne ins.2.2.2⟩) u,
      join_away _ l (show Avoids i e.start from ⟨ne ins.1,ne ins.2.2.1⟩),
      Finmap.lookup_union_right out]

end DCH.Unified.Merger.DisjointCoreWindow
