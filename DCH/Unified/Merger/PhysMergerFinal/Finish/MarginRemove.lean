module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginCollect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open ArchivePath SpineCore.Extract
open TieBookWrapper (Row)
open FingerTree24Mut (Step)
variable {x : Data} {h f k g : Heap} {root : ℕ} {l xs r : List ℕ} {s t : ArchivePath.State}

def drop (x : Data) (xs : List ℕ) : Data :=
  { x with archive := fun d => (x.archive d).filter fun z => decide (z.addr ∉ xs) }

theorem outside_eq :
    outside (archives x) xs = archives (drop x xs) := by
  funext d
  unfold outside prune archives drop
  rw [List.filter_map]
  apply congrArg (List.map SiteData.addr)
  apply List.filter_congr
  intro z _
  simp [words,List.mem_replicate]

structure Removed (x : Data) (root : ℕ) (h k : Heap) (l xs r : List ℕ) : Prop where
  log : ∃ g row, h.lookup root = some row ∧
    Trail (gap h l r) (archives x) g (outside (archives x) xs) ∧
      k = g.insert root (writeHeads row (outside (archives x) xs))
  heads : SpineFront.ExteriorArchives (drop x xs) k root
  path : line k (l ++ r)
  keys : k.keys = h.keys
  same : ∀ i, i ≠ root → i ∉ both (archives x) → k.lookup i = h.lookup i

theorem Present.subset (rd : Present x root h l xs r) :
    l ++ r ⊆ both (archives x) := by
  intro i m
  apply rd.sub
  simp only [List.mem_append] at m ⊢
  tauto

theorem Present.remove (rd : Present x root h l xs r) {row : Row}
    (hdr : h.lookup root = some row)
    (tr : Trail (gap h l r) (archives x) g (outside (archives x) xs)) :
    Removed x root h (g.insert root (writeHeads row (outside (archives x) xs))) l xs r := by
  have c := tr.chains (gap_chains rd.heads.1)
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hdr)
  have path := rd.walk
  have nd := rd.unique
  have cut := trail_line tr (cut_line path nd)
  have sub := rd.subset
  have save {ls : List ℕ} {j : Fin 10} (p : Walk g j ls) (s : ls ⊆ both (archives x)) (row : Row) :
      Walk (g.insert root row) j ls := by
    apply p.move
    intro i m _ lk
    exact ⟨_,(Finmap.lookup_insert_of_ne _ (show i ≠ root from fun e => rd.off (e ▸ s m))).trans lk,rfl⟩
  refine ⟨⟨g,row,hdr,tr,rfl⟩,?_,
    ⟨save cut.1 sub _,save cut.2 (fun _ m => sub (List.mem_reverse.mp m)) _⟩,?_,?_⟩
  · unfold SpineFront.ExteriorArchives
    rw [←outside_eq]
    refine ⟨⟨fun b => ?_,c.unique⟩,_,Finmap.lookup_insert _,by simp [writeHeads],by simp [writeHeads]⟩
    have inc : outside (archives x) xs b ⊆ both (archives x) :=
      fun _ m => tr.sub (member_iff.mpr ⟨b,m⟩)
    exact ⟨save (c.path b).1 inc _,save (c.path b).2 (fun _ m => inc (List.mem_reverse.mp m)) _⟩
  · rw [keys_insert_eq,tr.keys,gap,updField_keys,updField_keys,Finset.insert_eq_of_mem mem]
  exact fun i ne m => (Finmap.lookup_insert_of_ne _ ne).trans ((tr.same i m).trans (gap_same sub i m))


end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
