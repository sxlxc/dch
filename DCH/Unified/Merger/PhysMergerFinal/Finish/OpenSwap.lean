module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPassBook
import Mathlib.Tactic

/-! Replacements of disjoint regions can be applied sequentially even with address reuse. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

variable {ls le lm rs re rm : List SiteData}

variable {old next us vs : List ℕ} {k : Heap}

def Swap (h g : Heap) (old next : List ℕ) :=
  ∃ base, Region h base old ∧ Region g base next

namespace Swap
theorem none (h : Heap) (old : List ℕ) (live : ∀ i ∈ old, i ∈ h) (nd : old.Nodup) :
    Swap h h old old := by
  obtain ⟨f,reg⟩ := EnclosedSpan.SweepEdges.isolate nd live
  exact ⟨_,reg,reg⟩

theorem back (a : Swap h g old next) (frame : Region h f (old ++ vs)) :
    Region g f (next ++ vs) := by
  obtain ⟨k,one,two⟩ := a
  obtain ⟨s,init,tail⟩ := frame.partition
  obtain rfl := one.unique_base init
  exact two.compose tail

theorem keep (a : Swap h g old next) (i : ℕ) (off : i ∉ old)
    (m : i ∈ h) : g.lookup i = h.lookup i := by
  obtain ⟨k,one,two⟩ := a
  have mem := ((one.domain _).mp m).resolve_left off
  exact (Refine.projected two _ mem).symm.trans (Refine.projected one _ mem)

theorem perm (a : Swap h f old next) (l : old.Perm us) (r : next.Perm vs) :
    Swap h f us vs := by
  obtain ⟨k,one,two⟩ := a
  exact ⟨k,one.perm l,two.perm r⟩

theorem together (a : Swap h f old next) (b : Swap f g us vs) (off : List.Disjoint old us)
    (live : ∀ i ∈ us, i ∈ h) :
    Swap h g (old ++ us) (next ++ vs) ∧ ∀ i ∈ next, g.lookup i = f.lookup i := by

  obtain ⟨k,one,two⟩ := a
  have ready i (mi : i ∈ us) := ((one.domain i).mp (live i mi)).resolve_left (fun v => off v mi)
  obtain ⟨base,reg⟩ := EnclosedSpan.SweepEdges.isolate b.choose_spec.1.unique ready
  refine ⟨⟨base,one.compose reg,(b.back (two.compose reg).move).move⟩,?_⟩
  exact fun i m => b.keep _ (fun hit => two.free _ m (ready _ hit)) ((two.domain i).mpr (.inl m))

theorem reuse (a : Swap h f old next) (b : Swap f g next us) : Swap h g old us := by
  obtain ⟨k,one,two⟩ := a
  obtain ⟨l,three,four⟩ := b
  obtain rfl := two.unique_base three
  exact ⟨k,one,four⟩

theorem stitch (a : Swap h f old ((xs ++ ys).flatMap SiteData.ids)) (b : Joined f g xs ys zs) :
    Swap h g old ((xs ++ ys).flatMap SiteData.ids) := by
  obtain ⟨k,one,two⟩ := a
  exact ⟨k,one,b.restore two⟩

end Swap

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
