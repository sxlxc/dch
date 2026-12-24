module
public import DCH.Unified.Merger.SpineFront.WashRun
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

include post live ov change
theorem PostSlab.wash_paths {w : Heap} {ws}
    (bl : Blanked dst w (damageMask x a.pivot flip tab ws))
    (edit : PerturbedEdit I K b p xs J G flip) : LaneAccess x tab a.pivot flip w := by
  intro v mv ok
  obtain ⟨_,rd,key⟩ := post.current_cache change live ov edit mv ok
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have via := via_keep live bl mv (post.via change live ov edit mv
    (ok.imp_right fun ne => mt (nodeInj live.graph mv mp).mp ne))
  exact ⟨⟨_,(bl.same (fun _ hit => (writes_off live (reaches live.graph hit)).2.2.1
    (List.mem_map_of_mem mv))).trans rd,key⟩,via.loc,via.incident⟩

def drain (flip : Bool) := Routine.seq 0 (Sweep.run flip) removeOwners
def drainTime := 38400 + 1 + ownerTime

omit ov change in
theorem PostSlab.drain {w : Heap} {m : State} {ws : Port → Word}
    (snap : Snapshot x lo a.pivot hi root m.reg)
    (old : Snapshot x lo a.pivot hi root ws)
    (regs : Crossing.slots.map m.reg = Crossing.slots.map ws)
    (sp : Split m.heap w (owned ∪ f)) (sep : owned.Disjoint f)
    (state : ArchiveState x root w (ids rows)) (path : LaneAccess x tab a.pivot flip w)
    (nil : m.reg 0 = .nil) (cache : m.reg 4 = .ptr a.pivot.cache)
    (eq : sitePorts.map m.reg = Crossing.slots.map ws ++ words (ids rows) ++ [.nil,.nil]) :
    ∃ t k row y, (SpineFront.drain flip).Runs m t drainTime m.size ∧ Split t.heap k (owned ∪ f) ∧
      Log x tab a.pivot flip m.reg work w y ∧
      RemovedSites x root row y k (outside (archives x) (ids rows)) (Crossing.slots.map ws) ∧
      ∀ i, Word.ptr i ∈ sitePorts.map m.reg ↔ Want x lo a.pivot hi (ids rows) i := by
  obtain ⟨_,_,div⟩ := post.detached
  obtain ⟨part,dis⟩ := sp.swap sep
  obtain ⟨input,cover⟩ := Sweep.loaded old part dis div.queue (fun _ m => (post.plain _ m).1)
    div.closed state eq
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  obtain ⟨u,y,run,keep,cut,wash⟩ := run_exec live mp sp path nil cache input
  obtain ⟨sn,same⟩ := preserve keep snap
  obtain ⟨t,k,row,go,out,log⟩ := post.retire (wash.stock state live) sn cut
  rw [same,regs] at log
  exact ⟨_,_,_,_,(Routine.seq_runs 0 run go).mono le_rfl (max_le le_rfl run.output_size),
    out,wash,log,cover⟩

end DCH.Unified.Merger.SpineFront
