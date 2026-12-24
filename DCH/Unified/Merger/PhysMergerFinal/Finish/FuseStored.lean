module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseNeutral
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePreserved
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStored
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardRenew
import Mathlib.Tactic

/-! An output with restored spacing satisfies the guarded, funded, compressed invariant. -/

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


/-- Relabeling an incident owner preserves the splitter root and its payload. -/
theorem firm (a : Relabeled x dst) (old : FirmTrees x) : FirmTrees dst := by
  intro z mz
  rw [Data.both,a.archive,a.archive,← List.map_append] at mz
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
  exact old w mw

theorem guards (a : Relabeled x dst) (old : Stamp.GuardedArchive x J K) :
    Stamp.GuardedArchive dst J K := by
  filter_upwards [old] with τ support
  intro d z mz no T H
  rw [a.archive] at mz
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
  exact GuardLift.relabel a.tags (support d w mw (by simpa [Incident.site] using no) T H)

theorem toStored (a : Relabeled x dst) (ready : Ready J K name root dst g)
    (spacing : ∀ᶠ t in levels, SpacingAt t (painted t J K) dst)
    (mask : Compressed dst g actual)
    (old : Stamp.GuardedArchive x J K) (solid : FirmTrees x)
    (bases : ∀ v ∈ x.all, ∀ i ∈ v.base, v.point.pt ∈ J.points ∧ i = D.base v.point.pt)
    (nextDir : DirStored10 D f J.points) (sep : actual.Disjoint f) :
    Codec.Stored (Fuse.indexed α β δ) D root J K name
      ((Fuse.indexed α β δ).pricing.balance J K dst) actual := by
  obtain ⟨base,outer,tab,live,ov⟩ := ready.graph
  have newBases : Bases D J dst outer := by
    refine ⟨?_,nextDir.2,?_⟩
    · intro p mp hit
      rw [←ov.keys,←mask.keys,Finmap.mem_keys] at hit
      obtain ⟨_,rd,_⟩ := nextDir.1 _ mp
      exact sep _ hit (Finmap.mem_of_lookup_eq_some rd)
    intro v mv
    rw [a.all] at mv
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    exact bases u mu
  have paid : FundedAt (Fuse.indexed α β δ) D root J K name
      ((Fuse.indexed α β δ).pricing.balance J K dst) g dst :=
    ⟨⟨base,tab,outer,live,ready.logic.complete spacing,newBases,rfl,ov,ready.top⟩,
      ⟨ready.tips⟩,⟨⟨a.guards old,ready.tags,ready.tips⟩,ready.free,ready.empty,ready.bounds,a.firm solid⟩,rfl⟩
  exact ⟨dst,g,paid,paid.layout,ready.tags,mask⟩

end Relabeled

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
