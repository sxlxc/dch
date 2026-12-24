module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TopRenew
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteCurrent
import Mathlib.Tactic

/-! Head fields are updated even when the new archive run is empty. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow ArchivePath
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace Previous
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

open Indexing DisjointCoreBack
variable {M : Indexing.Layout} {P : ℕ → Prop} {us vs : List Reindex.Update}

theorem link_root (run : Audit M P (splice root ns s) h j us)
    (miss : ¬ M.mutable root) (off : root ∉ s.map SiteData.addr ++ ns)
    (rd : h.lookup root = some r) :
    ((replaces (splice root ns s) us).result j h).lookup root =
      some (Function.update r j (front (s.map SiteData.addr ++ ns))) := by
  have rd₀ := ((run.only.keeps h).2 root miss).trans rd
  let e := (splice root ns s).ends
  have eq : optPtr e.left = front (s.map SiteData.addr ++ ns) := by cases s <;> rfl
  rw [←eq]
  apply updField_lookup_self
  change (updField (updField (updField (Reindex.apply h us) ns.head? 0 (optPtr e.right))
    (s.map SiteData.addr).head? 0 .nil) (s.map SiteData.addr).getLast? 1 (front ns)).lookup root = _
  rw [updField_lookup_ne _ _ (fun e => off (List.mem_append_left _ (List.mem_of_getLast? e))),
    updField_lookup_ne _ _ (fun e => off (List.mem_append_left _ (List.mem_of_head? e))),
    updField_lookup_ne _ _ (fun e => off (List.mem_append_right _ (List.mem_of_head? e)))]
  exact rd₀

theorem new_heads {head : Bool → List SiteData} {tail : Bool → List ℕ}
    (shape : ∀ d, (x.archive d).map SiteData.addr = (head d).map SiteData.addr ++ tail d)
    (run : Finished M P h (splice root (tail false) (head false)) (splice root (tail true) (head true)) us vs)
    (miss : ¬ M.mutable root) (off : root ∉ x.bodyIds) (rd : h.lookup root = some r) :
    let dst := siteHeap (replaces (splice root (tail false) (head false)) us)
      (replaces (splice root (tail true) (head true)) vs) h
    dst.lookup root = some (writeHeads r (ArchivePath.archives x)) := by
  have distinct (d) : root ∉ (head d).map SiteData.addr ++ tail d := by
    rw [←shape]
    intro n
    obtain ⟨z,mz,e⟩ := List.mem_map.mp n
    exact off (List.mem_append_right _ (GraphRows.site_key (Log.both mz) (e ▸ List.mem_cons_self)))
  have left := link_root run.west miss (distinct false) rd
  have right := link_root run.east miss (distinct true) left
  rw [←shape,←shape] at right
  exact right
end Previous

end DCH.Unified.Merger.PhysMergerFinal.Finish
