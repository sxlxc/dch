module
public import DCH.Unified.Merger.SpineFront.OwnerTrim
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
open ArchivePath CutList

structure RemovedSites (x : Data) (root : ℕ) (row : Row) (h k : Heap) (a : Lists)
    (ws : List Word) : Prop where
  trace : ∃ g, Trail h a g (prune a ws) ∧
    Erased (g.insert root (writeHeads row (prune a ws))) k (targets x ws)
  chains : Chains k (prune a ws)
  rootRow : k.lookup root = some (writeHeads row (prune a ws))
  released : ∀ i, targets x ws i → i ∉ k
  same : ∀ i, i ≠ root → i ∉ x.both.flatMap SiteData.ids → k.lookup i = h.lookup i
  original : h.lookup root = some row

variable {x : Data} {root : ℕ} {base h k g f : Heap} {s : State} {a : Lists} {row : Row}

theorem removeOwners_runs (graph : Graph x root base) (chains : Chains h a)
    (sub : both a ⊆ both (archives x)) (sp : Split s.heap h f)
    (header : h.lookup root = some row) (l : row 4 = front (a false)) (r : row 5 = front (a true))
    (cur : s.reg 31 = .ptr root)
    (input : ∀ j ∈ slots, s.reg j = .nil ∨
      ∃ z ∈ x.both, s.reg j = .ptr z.addr ∧ z.addr ∈ both a ∧ ∃ o, Box x z o h) :
    ∃ t k, removeOwners.Runs s t ownerTime s.size ∧ Split t.heap k f ∧
      RemovedSites x root row h k a (slots.map s.reg) := by
  have off : root ∉ both a := fun m => root_out graph (sub m)
  obtain ⟨v,g,first,mid,tr,nil,eq⟩ := trimOwners_runs chains sp header l r off cur (by
    intro j m
    exact (input j m).imp_right fun ⟨z,_,ptr,mem,_⟩ => ⟨_,mem,ptr⟩)
  let ws := slots.map s.reg
  have ready : ∀ i ∈ slots, v.reg i = .nil ∨ ∃ z ∈ x.both, v.reg i = .ptr z.addr ∧
      Ready z (g.insert root (writeHeads row (prune a ws))) := by
    intro i m
    have elem := List.mem_map_of_mem (f:=v.reg) m
    rw [eq] at elem
    obtain ⟨j,mj,e⟩ := List.mem_map.mp elem
    rw [←e]
    exact (input j mj).imp_right fun ⟨z,mz,ptr,_,o,box⟩ =>
      ⟨_,mz,ptr,(box.trim graph mz sub tr _).build (site_unique graph mz).1⟩
  obtain ⟨t,k,last,part,log,_⟩ := collect_runs graph mid nil (by decide) ready
  rw [eq] at log
  have away (i) (m : i ∉ x.both.flatMap SiteData.ids) : ¬ targets x ws i :=
    fun ⟨z,mz,_,n⟩ => m (List.mem_flatMap.mpr ⟨_,mz,n⟩)
  have no := away root (fun m => (List.nodup_cons.mp graph.unique).1 (List.mem_append_right _ m))
  have keep (d i) (m : i ∈ prune a ws d) : k.lookup i = g.lookup i := by
    obtain ⟨n,mw⟩ := List.mem_filter.mp m
    have old := sub (member_iff.mpr ⟨d,n⟩)
    have ne : i ≠ root := fun e => root_out graph (e ▸ old)
    rw [log.other,Finmap.lookup_insert_of_ne _ ne]
    rintro ⟨z,mz,hit,mem⟩
    rw [both_eq] at old
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp old
    by_cases e : z = y
    · subst y;exact of_decide_eq_true mw hit
    exact (site_unique graph mz).2 _ my e mem (by simp [SiteData.ids])
  have c := tr.chains chains
  refine ⟨t,k,(Routine.seq_runs 0 first last).mono le_rfl (max_le le_rfl first.output_size),
    part,⟨_,tr,log⟩,⟨fun d => ?_,c.unique⟩,(log.other root no).trans (Finmap.lookup_insert _),
    fun i m => (log.removed _ m).2,?_,header⟩
  · exact ⟨(c.path d).1.move fun i m _ lk => ⟨_,(keep d i m).trans lk,rfl⟩,
      (c.path d).2.move fun i m _ lk =>
        ⟨_,(keep d i (List.mem_reverse.mp m)).trans lk,rfl⟩⟩
  intro i ne m
  rw [log.other _ (away i m),Finmap.lookup_insert_of_ne _ ne]
  apply tr.same
  intro hit
  have old := sub hit
  rw [both_eq] at old
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp old
  exact m (List.mem_flatMap.mpr ⟨_,mz,by simp [SiteData.ids]⟩)

end Crossing

end DCH.Unified.Merger.SpineFront
