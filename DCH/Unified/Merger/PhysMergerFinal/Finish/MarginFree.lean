module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginPull
public import DCH.Unified.Merger.TwoPhaseEngine.Region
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

def freeBatch : List Port → Step 124 10
  | [] => .skip
  | j::js => .seq (.free j) (freeBatch js)

theorem freeBatch_exec {js : List Port} (sp : Split s.heap h f)
    (table : js.map s.reg = xs.map Word.ptr)
    (live : ∀ i ∈ xs, i ∈ h) (nd : xs.Nodup) :
    ∃ t k, (freeBatch js).exec s = some t ∧ t.reg = s.reg ∧ Split t.heap k f ∧ Region h k xs := by
  induction js generalizing s h xs with
  | nil =>
    obtain rfl : xs = [] := by simpa using table.symm
    exact ⟨s,h,rfl,rfl,sp,nd,by simp,by simp,fun _ _ => id⟩
  | cons j js ih =>
    cases xs with
    | nil => simp at table
    | cons i xs =>
      obtain ⟨ptr,rest⟩ := List.cons.inj table
      have pos := live _ List.mem_cons_self
      have full : i ∈ s.heap := by rw [sp.eq];exact Finmap.mem_union.mpr (.inl pos)
      let v : ArchivePath.State := ⟨s.reg,s.heap.erase i⟩
      have ev : (Step.free j).exec s = some v := by simp [Step.exec,ptr,full,v]
      obtain ⟨t,k,run,reg,part,rg⟩ := ih (s:=v) (xs:=xs) (sp.erase pos) rest (by
        intro a m
        rw [←Finmap.mem_keys,Finmap.keys_erase,Finset.mem_erase,Finmap.mem_keys]
        exact ⟨fun eq => (List.nodup_cons.mp nd).1 (eq ▸ m),live a (List.mem_cons_of_mem _ m)⟩)
        (List.nodup_cons.mp nd).2
      have no : i ∉ k := fun m => by
        have bad := (rg.domain i).mpr (.inr m)
        rw [←Finmap.mem_keys,Finmap.keys_erase,Finset.mem_erase] at bad
        exact bad.1 rfl
      refine ⟨t,k,?_,reg,part,nd,fun a m => ?_,fun a => ?_,?_⟩
      · rw [freeBatch,Step.exec,ev,Option.bind_some,run]
      · rcases List.mem_cons.mp m with rfl | mem
        · exact no
        exact rg.free _ mem
      · have dom := rg.domain a
        rw [←Finmap.mem_keys,Finmap.keys_erase,Finset.mem_erase,Finmap.mem_keys] at dom
        rw [List.mem_cons]
        by_cases eq : a = i
        · subst a; simp [pos]
        tauto
      · intro a r rd
        have ne : a ≠ i := fun eq => no (eq ▸ Finmap.mem_of_lookup_eq_some rd)
        have old := rg.keep _ _ rd
        rwa [Finmap.lookup_erase_ne ne] at old

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
