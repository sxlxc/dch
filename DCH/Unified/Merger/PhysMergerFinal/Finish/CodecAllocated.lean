module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPatchTable
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecKept
import Mathlib.Tactic

/-! The domain after replacing a deep vertex is exactly the updated list of physical rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane


open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}


variable {table : IncidentTable}
variable (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)
include w


theorem Linked.allocated (pt : PatchTable patch vs table)
    (l r : Option Refit) (stream : List Loc) :
    let ids := (candidate x y l r stream).liveIds root (mix vs tab table)
    ids.Nodup ∧ (laneHeap a (tab a.pivot) h patch lo hi e).keys = ids.toFinset := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  have old : h.keys = (x.liveIds root tab).toFinset := ov.keys.trans live.cover
  have perm := w.all_ids l r stream table
  have nd := List.nodup_append.mp (perm.nodup_iff.mpr (List.nodup_append.mpr
    ⟨live_nodup live,pt.nd,by
      rintro i m j n rfl
      exact w.fresh.1 _ (Finmap.mem_keys.mp (pt.cover.symm ▸ List.mem_toFinset.mpr n))
        (Finmap.mem_keys.mp (old.symm ▸ List.mem_toFinset.mpr m))⟩))
  refine ⟨nd.1,?_⟩
  rw [laneHeap,linked_keys]
  ext i
  have eq := perm.mem_iff (a:=i)
  rw [List.mem_append,List.mem_append] at eq
  have kept : i ∈ h ∧ i ∉ removed a.pivot tab ↔ i ∈ stripped a (tab a.pivot) h := by
    simp only [removed,List.mem_cons,List.not_mem_nil,or_false,
      stripped,Anchors.rest,Finmap.mem_erase]
    tauto
  have fresh : i ∈ patch → i ∉ removed a.pivot tab := by
    intro mem m
    have sub : removed a.pivot tab ⊆ x.liveIds root tab := by
      obtain ⟨pre,tail,prior,_⟩ := w.model.span
      have mv : a.pivot ∈ x.all := inAll (b:=b) (by simp [prior])
      intro j mj
      simp only [removed,List.mem_cons,List.not_mem_nil,or_false] at mj
      simp only [Data.liveIds,List.mem_append,Data.ids,List.mem_cons,List.mem_map]
      rcases mj with rfl|rfl|rfl|rfl <;> grind
    exact w.fresh.1 _ mem (Finmap.mem_keys.mp (old.symm ▸ List.mem_toFinset.mpr (sub m)))
  rw [←List.mem_toFinset (l:=x.liveIds root tab),←old,Finmap.mem_keys] at eq
  rw [←List.mem_toFinset (l:=blocks vs table),←pt.cover,Finmap.mem_keys] at eq
  rw [Finmap.mem_keys,Finmap.mem_union,←kept,List.mem_toFinset]
  have sep := fun m n => nd.2.2 i m i n rfl
  tauto

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
