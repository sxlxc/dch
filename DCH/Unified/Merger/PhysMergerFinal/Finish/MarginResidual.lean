module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginFree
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

open TwoPhaseEngine

theorem off_read (free : Region g k xs) {i : ℕ} (off : i ∉ xs) :
    k.lookup i = g.lookup i := by
  by_cases m : i ∈ k
  · obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
    exact rd.trans (free.keep _ _ rd).symm
  rw [Finmap.lookup_eq_none.mpr m,Finmap.lookup_eq_none.mpr (by rw [free.domain];tauto)]

structure Detached (x : Data) (root : ℕ) (h k : Heap) (l xs r : List ℕ) : Prop where
  heads : SpineFront.ExteriorArchives (drop x xs) k root
  path : line k (l ++ r)
  rootRow : ∃ q, h.lookup root = some q ∧
    k.lookup root = some (writeHeads q (archives (drop x xs)))
  domain : ∀ i, i ∈ k ↔ i ∈ h ∧ i ∉ xs
  same : ∀ i, i ≠ root → i ∉ both (archives x) → k.lookup i = h.lookup i

theorem Removed.reduce (out : Removed x root h g l xs r) (rd : Present x root h l xs r)
    (free : Region g k xs) : Detached x root h k l xs r := by
  have move {j : Fin 10} {ys : List ℕ} (p : Walk g j ys) (off : ∀ i ∈ ys, i ∉ xs) :
      Walk k j ys :=
    p.move fun i m _ lk => ⟨_,(off_read free (off i m)).trans lk,rfl⟩
  have clear (i) (off : i ∉ both (archives x)) : i ∉ xs :=
    fun m => off (rd.sub (List.mem_append_right _ (List.mem_append_left _ m)))
  have path (i) (m : i ∈ l ++ r) : i ∉ xs := by
    obtain ⟨_,rest,sep⟩ := List.nodup_append.mp rd.unique
    rcases List.mem_append.mp m with a | b
    · exact fun n => sep i a i (List.mem_append_left _ n) rfl
    exact fun n => (List.nodup_append.mp rest).2.2 i n i b rfl
  have ch := out.heads.1
  obtain ⟨m,q,rd₀,_,eq⟩ := out.log
  have rootEq : k.lookup root = some (writeHeads q (archives (drop x xs))) := by
    rw [off_read free (clear root rd.off),eq,←outside_eq,Finmap.lookup_insert]
  refine ⟨⟨⟨fun d => ?_,ch.unique⟩,_,rootEq,by simp [writeHeads],by simp [writeHeads]⟩,
    ⟨move out.path.1 path,move out.path.2 (fun _ m => path _ (List.mem_reverse.mp m))⟩,
    ⟨_,rd₀,rootEq⟩,fun i => ?_,fun i ne no => (off_read free (clear i no)).trans (out.same i ne no)⟩
  · have no (i) (hit : i ∈ archives (drop x xs) d) : i ∉ xs := by
      rw [←outside_eq] at hit
      exact ((Extract.exterior ..).mp hit).2
    exact ⟨move (ch.path d).1 no,move (ch.path d).2 (fun _ m => no _ (List.mem_reverse.mp m))⟩
  rw [←Finmap.mem_keys (s:=h),←out.keys,Finmap.mem_keys,free.domain]
  have := free.free i
  tauto

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
