module
public import DCH.Unified.Merger.SpineFront.EditDomain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
open Crossing Sweep
variable {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

def ownerLoss (x : Data) (lo p hi : Loc) (i : ℕ) :=
  ∃ z ∈ x.both, ∃ o ∈ z.owner, o ∈ damageOwners x lo p hi ∧ i ∈ z.ids

include live log
theorem StageLog.domain (snap : Snapshot x lo a.pivot hi root ws)
    (stock : ArchiveState x root dst (ids rows)) (i : ℕ) :
    i ∈ k ↔ i ∈ dst ∧ ¬ownerLoss x lo a.pivot hi i := by
  obtain ⟨w,y,_,_,bl,wash,ret,_⟩ := log.events
  obtain ⟨m,tr,er⟩ := ret.trace
  have top : root ∈ m := by
    obtain ⟨_,lk,_⟩ := stock.header
    rw [←Finmap.mem_keys,tr.keys,wash.keys,bl.keys,Finmap.mem_keys]
    exact Finmap.mem_of_lookup_eq_some lk
  have target : targets x (Crossing.slots.map ws) i ↔ ownerLoss x lo a.pivot hi i := by
    constructor
    · rintro ⟨z,mz,sel,n⟩
      obtain ⟨y,my,o,own,mo,e⟩ := ownerSites_iff.mp ((snap.image _).mp sel)
      have nd := ArchivePath.unique live.graph
      rw [both_eq] at nd
      obtain rfl := List.inj_on_of_nodup_map nd mz my e
      exact ⟨_,mz,_,own,mo,n⟩
    rintro ⟨z,mz,o,own,mo,n⟩
    exact ⟨_,mz,(snap.image _).mpr (ownerSites_iff.mpr ⟨_,mz,_,own,mo,rfl⟩),n⟩
  rw [←target]
  by_cases dead : targets x (Crossing.slots.map ws) i
  · simp [dead,ret.released _ dead]
  have mem : ∀ a b : Heap, a.lookup i = b.lookup i → (i ∈ a ↔ i ∈ b) := by
    intro a b eq;rw [Finmap.mem_iff,Finmap.mem_iff,eq]
  rw [and_iff_left dead,mem _ _ (er.other _ dead),←Finmap.mem_keys,
    keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr top),tr.keys,wash.keys,bl.keys,
    Finmap.mem_keys]

include post ov change
theorem PostSlab.domain_final (snap : Snapshot x lo a.pivot hi root ws)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ newKeys : Finset ℕ, newKeys.card = (if flip then 0 else 4*xs.length) ∧
      Disjoint newKeys ext.keys ∧
      ∀ i, i ∈ k ↔ i ∈ newKeys ∨ (i ∈ ext ∧ i ∉ cutLoss (obsolete x b a lo hi flip xs) ∧
        i ∉ pivotLoss a flip tab ∧ ¬ownerLoss x lo a.pivot hi i) := by
  obtain ⟨fresh,size,dis,keys⟩ := post.edit_domain change live ov edit
  refine ⟨fresh,size,dis,fun i => ?_⟩
  have safe (m : i ∈ fresh) : ¬ownerLoss x lo a.pivot hi i := by
    rintro ⟨z,mz,o,own,_,n⟩
    obtain ⟨_,frag,_⟩ := ((post.owner_box mz own).build (site_unique live.graph mz).1).parts
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((frag.mem _).mpr n)
    exact Finset.disjoint_left.mp dis m (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some
      (frag.read _ _ rd)))
  rw [log.domain live snap (post.archives_after change edit),keys]
  tauto

end DCH.Unified.Merger.SpineFront
