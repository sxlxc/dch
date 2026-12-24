module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLocalProcess
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

namespace Restrict
variable {f q zone : Heap} {p s : Option ℕ} {word : Word}
  {left right : List Cut} {extraHeap : Heap} {D : ℕ → Prop}

theorem intact (p : Processed x (rinse h us) root d us dst g t gone)
    (off : Apart x root f) (sp : Split h q f) (sub : us ⊆ x.lane d) :
    Split (repinned job us g) (part f (repinned job us g)) f := by
  apply unframe
  intro i r rd
  have mi := Finmap.mem_of_lookup_eq_some rd
  have notLoc : i ∉ locKeys x := fun m => off i (.tail _ (locBody m)) mi
  apply column_eq (sp.eq ▸ TieBookWrapper.rightRead sp.sep rd)
  intro j
  apply p.column
  · refine ⟨fun m => off.clear d _ (.tail _ m) mi,?_,?_⟩
    · rintro rfl
      exact (off i List.mem_cons_self mi).elim
    intro m
    exact (notLoc (List.mem_append_left _ (List.mem_append_left _
      (List.map_subset _ (subAll sub) m)))).elim
  intro m
  exact (notLoc (List.mem_append_left _ (List.mem_append_right _
    (List.map_subset _ (subAll sub) m)))).elim

theorem retains (p : Processed x (rinse h us) root d us dst g t gone)
    (sp : Split h q f) (raw : Raw x root tab q) : Apart dst root f := by
  have aux : Inventory f f.keys.toList :=
    Inventory.from_keys (by simp) (Finset.nodup_toList _)
  have old := (inventory raw).join aux sp.sep
  rw [←sp.eq,Data.liveIds,List.append_assoc] at old
  have new_ := p.allocation (old.same (rinse_keys (vs:=us)))
  intro i n mem
  exact (List.nodup_append.mp new_.simple).2.2 _ n _ (List.mem_append_right _
    (Finset.mem_toList.mpr (Finmap.mem_keys.mpr mem))) rfl

theorem local_step (p : Processed x (rinse h us) root d us dst g t gone)
    (sp : Split h q f) (raw : Raw x root tab q) (sub : us ⊆ x.lane d) :
    Split (repinned job us g) (repinned job us (part f g)) f ∧
    Processed x (rinse q us) root d us dst (part f g) (memory f t) gone := by
  have off : Apart x root f := fun i n => sp.sep i (raw.live n)
  have split := intact (job:=job) p off sp sub
  rw [repinned,pin] at split
  have local_ := processed p off (retains p sp raw)
  rw [wash,eq sp] at local_
  exact ⟨split,local_⟩

end Restrict
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
