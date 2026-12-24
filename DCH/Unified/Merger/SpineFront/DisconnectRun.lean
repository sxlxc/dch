module
public import DCH.Unified.Merger.SpineFront.DisconnectedPins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)

def disconnectAndDispose (flip : Bool) := Routine.seq 0 ((disconnect flip).toRoutine 0) removeOwners
def disconnectCost := 361 + ownerTime

include post
theorem PostSlab.retire {v : State} {frame : Heap}
    (state : ArchiveState x root dst (ids rows)) (snap : Snapshot x lo a.pivot hi root v.reg)
    (sp : Split v.heap dst frame) :
    ∃ t k row, removeOwners.Runs v t ownerTime v.size ∧ Split t.heap k frame ∧
      RemovedSites x root row dst k (outside (archives x) (ids rows)) (Crossing.slots.map v.reg) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨chains,⟨q,hdr,lf,rt⟩,stock⟩ := state
  have sub : both (outside (archives x) (ids rows)) ⊆ both (archives x) := by
    intro i m
    obtain ⟨d,n⟩ := member_iff.mp m
    exact member_iff.mpr ⟨_,((Extract.exterior ..).mp n).1⟩
  obtain ⟨t,k,run,part,log⟩ := removeOwners_runs live.graph chains sub sp hdr lf rt snap.top (by
    intro j m
    rcases snap.inputs j m with nil|⟨i,ptr⟩
    · exact .inl nil
    obtain ⟨z,mz,o,own,_,rfl⟩ := ownerSites_iff.mp ((snap.image i).mp (List.mem_map.mpr ⟨j,m,ptr⟩))
    exact .inr ⟨_,mz,ptr,(post.owner_outside mz own).1,_,stock _ mz _ own⟩)
  exact ⟨_,_,_,run,part,log⟩


include change
theorem PostSlab.cleanup {v : State} {frame base g : Heap} {tab : IncidentTable}
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (edit : PerturbedEdit I K b p xs J G flip) (snap : Snapshot x lo a.pivot hi root v.reg)
    (sp : Split v.heap dst frame) :
    ∃ t k row w, (disconnectAndDispose flip).Runs v t disconnectCost v.size ∧ Split t.heap k frame ∧
      Blanked dst w (effects x a.pivot flip tab v.reg (Crossing.jobs Crossing.slots)) ∧
      RemovedSites x root row w k (outside (archives x) (ids rows)) (Crossing.slots.map v.reg) := by
  have stock := post.archives_after change edit
  have paths : Routes x a.pivot flip tab dst := fun _ m n => post.via change live ov edit m n
  obtain ⟨u,w,go,sn,part,bl,eq,_⟩ := disconnect_runs live stock paths snap sp
  obtain ⟨t,k,row,run,out,log⟩ := post.retire (stock_keep live bl stock) sn part
  rw [eq] at log
  exact ⟨t,k,row,w,(Routine.seq_runs 0 go run).mono le_rfl (max_le le_rfl go.output_size),out,bl,log⟩

end DCH.Unified.Merger.SpineFront
