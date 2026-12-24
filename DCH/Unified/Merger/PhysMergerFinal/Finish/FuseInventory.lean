module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseHitIndex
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

theorem Removed.inventory (m : Removed root d h (x.cuts d) gone cs k)
    (old : Inventory h (x.ids root ++ extra)) :
    Inventory k ((discard x d cs).ids root ++ extra) := by
  let ids := (discard x d cs).ids root
  have perm : ((ids ++ extra) ++ gone.flatMap Cut.ids).Perm (x.ids root ++ extra) := by
    rw [List.append_assoc]
    exact ((List.Perm.append_left _ List.perm_append_comm).trans (by
      rw [←List.append_assoc]
      exact List.Perm.append_right extra m.ids))
  have ok := old.reorder perm.symm
  have good := List.nodup_append.mp ok.simple
  apply Inventory.from_keys _ good.1
  ext i
  rw [Finmap.mem_keys,m.domain,←Finmap.mem_keys,ok.keys,List.mem_toFinset,List.mem_append,
    List.mem_toFinset]
  exact ⟨fun ⟨val,no⟩ => val.resolve_right no,fun val => ⟨.inl val,fun bad => good.2.2 _ val _ bad rfl⟩⟩

theorem Model.allocation (m : Model x h root d l r vs gone cs k c g)
    (old : Inventory h (x.ids root ++ extra)) :
    Inventory g ((result x d cs c vs).ids root ++ extra) := by
  have stay := m.removed.inventory old
  obtain ⟨_,sp,block⟩ := m.out.split
  obtain ⟨keys,len⟩ := Chord.ids_eq (discard x d cs) c vs d root
  constructor
  · rw [sp.eq,Finmap.keys_union,placed_keys,block.inv.keys,stay.keys,result,
      List.toFinset_append,List.toFinset_append,keys]
    ext; simp only [Finset.mem_union];tauto
  rw [m.out.size,stay.count,result,List.length_append,List.length_append,len]
  simp only [Cut.ids,List.length_cons,List.length_nil];omega

theorem discard_same (x : Data) (d : Bool) : discard x d (x.cuts d) = x := by
  have eq : (fun b => if d = b then x.cuts d else x.cuts b) = x.cuts := by
    funext b
    split
    next e => rw [e]
    rfl
  unfold discard
  rw [eq]

theorem AdjacentRun.Processed.allocation (p : Processed x h root d us dst g t gone)
    (old : Inventory h (x.ids root ++ extra)) :
    Inventory g (dst.ids root ++ extra) := by
  rcases p.trace with ⟨_,_,rfl,rfl⟩|⟨cs,k,m,strip,install⟩
  · exact old
  have stay : Inventory (cleaned k us) ((cleared x d cs us).ids root ++ extra) := by
    rw [cleared_ids]
    exact (strip.removed.inventory old).same cleaned_keys
  rcases install.born with ⟨_,rfl,rfl⟩|⟨l,mid,r,c,_,_,_,model,rfl,_⟩
  · exact stay
  exact model.allocation stay

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
