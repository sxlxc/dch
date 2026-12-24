module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverCases
import Mathlib.Tactic

/-! A block with q leaves costs at most 50q minus 24. That saving pays for the containing digit link of each block. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

theorem high_member {a : Block Ptr n} (cov : Covers xs (a.values false)) :
    member xs a.hi :=
  cov _ (List.mem_of_getLast? (a.last_eq false))

theorem down (h : Storage) (a : Block Ptr n) (cov : Covers xs (a.values false)) :
    ∃k w t,Made xs h (.down a) k w t ∧ t+24≤50*(a.values false).length := by
  induction n generalizing h with
  | zero =>
    have leaf : Made xs h .end_ h .nil 1 := end_case _ (fun _ => rfl)
    obtain ⟨k,w,run⟩ := fork_case (b:=.down a) (g:=true) (fun _ => rfl) (high_member cov) leaf leaf
    exact ⟨k,w,_,run,by rw [Block.width];decide⟩
  | succ n ih =>
    rw [Block.values] at cov ⊢
    obtain ⟨lc,rc⟩ := cov.parts
    obtain ⟨j,u,s,left,x⟩ := ih h _ lc
    obtain ⟨o,v,t,right,y⟩ := ih j _ rc
    obtain ⟨k,w,run⟩ := fork_case (b:=.down a) (g:=false) (fun _ => rfl) (high_member lc) left right
    refine ⟨k,w,_,run,?_⟩
    rw [List.length_append]
    omega

theorem stripe (h : Storage) (ls : List (Block Ptr n))
    (cov : Covers xs (ls.flatMap (Block.values false))) :
    ∃k w t,Made xs h (.strip ls) k w t ∧ t≤50*(ls.flatMap (Block.values false)).length+1 := by
  induction ls generalizing h with
  | nil => exact ⟨_,_,_,end_case _ (fun _ => rfl),by simp⟩
  | cons a ls ih =>
    rw [List.flatMap_cons] at cov ⊢
    obtain ⟨lc,rc⟩ := cov.parts
    obtain ⟨j,u,s,left,x⟩ := down h _ lc
    obtain ⟨o,v,t,right,y⟩ := ih j rc
    obtain ⟨k,w,run⟩ := fork_case (b:=.strip (a::ls)) (g:=false) (fun _ => rfl)
      (high_member lc) left right
    refine ⟨k,w,_,run,?_⟩
    rw [List.length_append]
    omega

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
