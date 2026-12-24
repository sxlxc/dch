module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginResidual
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

open TwoPhaseEngine DisjointCoreTwoPhase
variable {base archive more frame : Heap} {ns ms : List ℕ}

theorem except (sp : Split h g f) (chg : Region h base xs)
    (sub : ∀ i ∈ xs, i ∈ g) :
    ∃ k, Region g k xs ∧ Split base k f := by
  have keep : CertRefine.Seed.Contains f base := by
    intro i row lk
    have no : i ∉ xs := fun m => sp.sep i (sub i m) (Finmap.mem_of_lookup_eq_some lk)
    exact (off_read chg no).trans ((swapSplit sp).read lk)
  obtain ⟨k,part,_⟩ := DisjointCoreFront.separate keep
  refine ⟨k,⟨chg.unique,fun i m mk => chg.free _ m (by
    rw [part.eq];exact Finmap.mem_union.mpr (.inr mk)),?_,?_⟩,swapSplit part⟩
  · intro i
    have dom := chg.domain i
    rw [sp.eq,part.eq,Finmap.mem_union,Finmap.mem_union] at dom
    have := sp.sep i
    have := part.sep i
    specialize sub i
    tauto
  intro i r rd
  have eq := chg.keep _ _ ((swapSplit part).read rd)
  rw [sp.eq,Finmap.lookup_union_left] at eq
  · exact eq
  have m := Finmap.mem_of_lookup_eq_some eq
  rw [Finmap.mem_union] at m
  exact m.resolve_right (fun n => part.sep i n (Finmap.mem_of_lookup_eq_some rd))

theorem replace (old : Split h archive (g ∪ f)) (sep : g.Disjoint f)
    (keys : archive.keys = ms.toFinset)
    (gone : Region h base (xs ++ ms)) (fresh : Region k base ns)
    (sub : ∀ i ∈ xs, i ∈ g) :
    ∃ core next, Region g core xs ∧ Split k core (next ∪ f) ∧ next.Disjoint f ∧
      next.keys = ns.toFinset := by
  have perm : ms.Perm archive.keys.toList := by
    rw [keys]
    exact (List.toFinset_toList (List.nodup_append.mp gone.unique).2.1).symm
  have part := (gone.perm ((List.perm_append_comm ..).trans
    (perm.append_right xs))).pop old
  obtain ⟨core,rg,split⟩ := except (show Split (g ∪ f) g f from ⟨rfl,sep⟩) part sub
  obtain ⟨next,current,eq⟩ := fresh.split
  rw [split.eq] at current
  obtain ⟨ok,free⟩ := current.swap split.sep
  exact ⟨_,_,rg,ok,free,eq⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
