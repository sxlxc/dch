module
public import DCH.Unified.Merger.SpineFront.BlankFields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath TaggedLane
open FingerTree24Mut (Step)
variable {x : Data} {base g h k f : Heap} {root : ℕ} {tab : IncidentTable}
  {p : Loc} {flip : Bool} {s : State} {ws : Port → Word} {ds : List Job} {d : Job}
  {o : OwnerRec} {z : SiteData} {v : Loc} {ys : List ℕ}

theorem Job.mem (d : Job) (graph : Graph x root base) (mo : o ∈ owners x) : d.vertex o ∈ x.all := by
  obtain ⟨l,r,a,b⟩ := Placement.ownerEnds graph o mo
  obtain ⟨_,c,_⟩ := d
  fin_cases c
  · exact l
  · exact r
  · exact a
  exact b

theorem Job.ptr (d : Job) (o : OwnerRec) (i) :
    ownerRow o i false (Fin.castAdd 6 d.col) = .ptr (d.vertex o).node := by
  obtain ⟨_,c,_⟩ := d
  fin_cases c <;> rfl

def Writes (x : Data) (tab : IncidentTable) (i : ℕ) (j : Fin 10) :=
  ∃ v ∈ x.all, (i = v.node ∧ (j = 5 ∨ j = 6)) ∨ (i = (tab v).addr ∧ j.val < 4)

theorem reaches (graph : Graph x root base)
    {i j} (hit : effects x p flip tab ws ds i j) : Writes x tab i j := by
  obtain ⟨d,_,z,mz,_,o,own,_,rfl,rfl⟩ := hit
  refine ⟨_,d.mem graph (List.mem_filterMap.mpr ⟨_,mz,own⟩),?_⟩
  unfold Job.dest Job.field
  split
  · left;exact ⟨rfl,by split <;> simp⟩
  exact .inr ⟨rfl,d.col.isLt⟩

variable (live : ViewGraph x root base g tab)

include live
theorem writes_off {i j} (hit : Writes x tab i j) :
    archiveOff x root i ∧ i ∉ cutKeys x ∧ i ∉ x.all.map Loc.cache ∧ i ∉ x.all.map Loc.addr := by
  obtain ⟨v,mv,⟨rfl,_⟩|⟨rfl,_⟩⟩ := hit
  · have nd := live.graph.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    have sep := nd.2.1.1.2.2
    exact ⟨archiveOff.old live.graph (List.mem_append_left _ (node_key mv)),
      fun n => nd.2.1.2.2 _ (node_key mv) _ n rfl,
      fun m => sep _ (List.mem_append_right _ m) _ (List.mem_map_of_mem mv) rfl,
      fun m => sep _ (List.mem_append_left _ m) _ (List.mem_map_of_mem mv) rfl⟩
  have off := index_off live mv
  simp only [Data.ids,List.mem_cons,List.mem_append,not_or] at off
  exact ⟨⟨off.1,off.2.2⟩,off.2.1.2,off.2.1.1.1.2,off.2.1.1.1.1⟩

theorem via_keep (bl : Blanked h k (effects x p flip tab ws ds)) (mv : v ∈ x.all)
    (old : Via h v (tab v).addr) : Via k v (tab v).addr := by
  obtain ⟨⟨_,lk,ptr⟩,⟨_,rd,idx⟩,mem⟩ := old
  obtain ⟨_,out,fields⟩ := bl.read _ _ lk
  refine ⟨⟨_,out,?_⟩,⟨_,(bl.same ?_).trans rd,idx⟩,?_⟩
  · rw [fields,ite_eq_right,ptr]
    intro hit
    obtain ⟨_,_,⟨_,e⟩|⟨_,e⟩⟩ := reaches live.graph hit
    · rcases e with e|e <;> contradiction
    contradiction
  · exact fun _ hit => (writes_off live (reaches live.graph hit)).2.2.2 (List.mem_map_of_mem mv)
  rw [←Finmap.mem_keys,bl.keys,Finmap.mem_keys];exact mem

theorem stock_keep (bl : Blanked h k (effects x p flip tab ws ds))
    (stock : ArchiveState x root h ys) : ArchiveState x root k ys := by
  apply stock.move live.graph
  intro i m row rd
  have fix : k.lookup i = h.lookup i := bl.same fun j hit =>
    let off := (writes_off live (reaches live.graph hit)).1
    m.elim off.1 off.2
  exact ⟨_,fix.trans rd,rfl,rfl,fun _ => rfl⟩

end Crossing

end DCH.Unified.Merger.SpineFront
