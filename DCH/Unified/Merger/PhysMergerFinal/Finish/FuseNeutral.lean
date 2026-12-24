module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLabels
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePricing
import Mathlib.Tactic

/-! Relabeling shortcuts leaves the selected origins and suspended splitter credit unchanged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
variable {dst : Data} {J : Inputs} {K : Finset Point} {name : TieBookWrapper.Name}
  {α β δ : ℕ} {D : Directory} {actual : Heap}
namespace Relabeled

theorem same_reserve (a : Relabeled x dst) : dst.reserve = x.reserve := by
  have same (d) : archiveReserve (dst.archive d) = archiveReserve (x.archive d) := by
    rw [a.archive,archiveReserve,archiveReserve,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun _ _ => by
      simp [siteReserve,Incident.site])
  rw [Data.reserve,Data.reserve,same,same]

theorem same_marks (a : Relabeled x dst) (τ : Params) : marks τ dst = marks τ x := by
  unfold marks
  rw [a.both]
  ext p
  simp only [Selection.marked_iff,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨_,⟨⟨z,mz,rfl⟩,no⟩,e,me,kind,val⟩
    refine ⟨z,⟨mz,by simpa [Incident.site] using no⟩,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at me
    rcases me with rfl|rfl
    · exact ⟨_,List.mem_cons_self,kind,val⟩
    exact ⟨_,.tail _ List.mem_cons_self,kind,val⟩
  rintro ⟨z,⟨mz,no⟩,e,me,kind,val⟩
  refine ⟨Incident.site a.tags z,⟨⟨z,mz,rfl⟩,by simpa [Incident.site] using no⟩,
    Incident.bound a.tags e,?_,kind,val⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at me
  rcases me with rfl|rfl
  · exact List.mem_cons_self
  exact .tail _ List.mem_cons_self

theorem balance (a : Relabeled x dst) :
    (Traversal.indexed α β).pricing.balance J K dst =
      (Traversal.indexed α β).pricing.balance J K x := by
  simp only [Traversal.indexed,Traversal.pricing,Traversal.balance,Traversal.deposits,
    Traversal.capital,Passage.capital,a.same_marks,a.same_reserve]

end Relabeled

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
