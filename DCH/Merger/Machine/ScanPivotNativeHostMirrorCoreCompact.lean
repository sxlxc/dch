module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFirst
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardBook
import Mathlib.Tactic

/-! Resolve coincident guard columns in linear order without sorting or revisiting earlier sites. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Guide
open Historical GuardIndex
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Line" => GuardSeek.Row S V G
variable {a b : SiteEnd S V G} {ss : Sites table a b} {g : Bool}

/-- Keep the last site at a tied guard column. The pass reads the
current and next record once each and compares one column. -/
def compact {α : Type} (f : α → ℝ) : List α → List α
  | [] => []
  | [x] => [x]
  | x::y::zs =>
    if f x=f y then compact f (y::zs)
    else x::compact f (y::zs)

theorem compact_spec {α : Type} (f : α → ℝ) (xs : List α)
    (ord : xs.Pairwise fun x y => f y≤f x) :
    (compact f xs).Sublist xs ∧ (compact f xs).Pairwise (fun x y => f y<f x) ∧
      ∀x∈xs,∃y∈compact f xs,f x=f y := by
  induction xs with
  | nil => simp [compact]
  | cons x xs ih =>
    cases xs with
    | nil => simp [compact]
    | cons y ys =>
      obtain ⟨early,rest⟩ := List.pairwise_cons.mp ord
      obtain ⟨sub,lt,cover⟩ := ih rest
      rw [compact]
      split
      · rename_i eq
        refine ⟨sub.cons _,lt,?_⟩
        intro z m
        rcases List.mem_cons.mp m with rfl|later
        · obtain ⟨w,mw,val⟩ := cover y List.mem_cons_self
          exact ⟨w,mw,eq.trans val⟩
        exact cover z later
      rename_i ne
      have step := (early y List.mem_cons_self).lt_of_ne (Ne.symm ne)
      refine ⟨sub.cons_cons _,List.pairwise_cons.mpr ⟨?_,lt⟩,?_⟩
      · intro w mem
        rcases List.mem_cons.mp (sub.subset mem) with rfl|in_
        · exact step
        exact ((List.pairwise_cons.mp rest).1 _ in_).trans_lt step
      intro z m
      rcases List.mem_cons.mp m with rfl|later
      · exact ⟨_,List.mem_cons_self,rfl⟩
      obtain ⟨w,mw,val⟩ := cover z later
      exact ⟨w,.tail _ mw,val⟩

def faceKey (g : Bool) (p : End) := key g (face g p).1
def orderedSites (g : Bool) (ss : Sites table a b) :=
  if g then a::ss.records else (a::ss.records).reverse

theorem width (z : End) : z.toLeft.1≤z.toRight.1 := by
  cases z with
  | equality => exact le_rfl
  | selected c => exact c.origin_mem.1.trans c.origin_mem.2

theorem sorted (g : Bool) (ss : Sites table a b) :
    (orderedSites g ss).Pairwise (fun p q => faceKey g q≤faceKey g p) := by
  cases g
  · apply List.pairwise_reverse.mpr
    apply ss.sorted_entries.imp
    intro p q lt
    exact (p.exits_ordered q lt).trans (width q)
  apply ss.sorted_entries.imp
  intro p q lt
  exact neg_le_neg ((width p).trans (p.exits_ordered q lt))

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
