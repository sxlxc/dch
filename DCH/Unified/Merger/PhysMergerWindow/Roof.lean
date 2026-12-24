module

public import DCH.Unified.Merger.PhysMergerImpl.Roof
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicApply

namespace Roof

def dead (c : Update.Cache) (xs : List Patch.Entry) :=
  retireCenterAddr c.center (centerSurvived c.left c.center c.right xs)

/-- Address-independent effect of retiring the old roof and the obsolete owner. -/
def residual (h : Rows 10) (c : Update.Cache) (xs : List Patch.Entry) :=
  Arena.clearedRows (retireCenterHeap c.center
    (centerSurvived c.left c.center c.right xs) h) c.roof

theorem residual_keys (h : Rows 10) (c : Update.Cache) (xs : List Patch.Entry) :
    (residual h c xs).keys = (h.keys \ (dead c xs).toList.toFinset) \ c.roof.toFinset := by
  rw [residual,Arena.clearedRows_keys,retireCenterHeap_keys,dead]

private theorem mark_outside (c : Update.Cache) (h : Rows 10) (xs : List Patch.Entry)
    (i : ℕ) (m : i ∉ xs.map Prod.fst) :
    (patchMarkedHeap c.left c.center c.right h xs).lookup i = h.lookup i := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at m
    unfold patchMarkedHeap at *
    rw [List.foldl_cons,ih _ m.2]
    cases h.lookup x.1 with
    | none => rfl
    | some => exact Finmap.lookup_insert_of_ne _ m.1

private theorem clip_outside (h : Rows 10) (xs : List Patch.Entry)
    (i : ℕ) (m : i ∉ xs.map Prod.fst) :
    (clipPatchListHeap h xs).lookup i = h.lookup i := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,p⟩
    simp only [List.map_cons,List.mem_cons,not_or] at m
    cases xs with
    | nil =>
      rw [clipPatchListHeap]
      cases h.lookup a with
      | none => rfl
      | some => exact Finmap.lookup_insert_of_ne _ m.1
    | cons y ys =>
      rcases y with ⟨b,q⟩
      rw [clipPatchListHeap,ih _ m.2]
      cases h.lookup a <;> cases h.lookup b <;> first | rfl | exact Finmap.lookup_insert_of_ne _ m.1

variable {c : Update.Cache} {xs : List Patch.Entry} {h g : Rows 10} {w : Word}

theorem outside (detached : c.header = none) (i : ℕ) (m : i ∉ xs.map Prod.fst) :
    ((c.edit xs).heap h).lookup i = (residual h c xs).lookup i := by
  simp only [Update.Edit.heap,Update.Cache.edit,applyResultHeap,clipRoofHeap,detached,
    updateRoofHeaderHeap,clip_outside _ _ _ m,residual,Arena.clearedRows_lookup]
  have eq := mark_outside c h xs i m
  generalize centerSurvived c.left c.center c.right xs = alive
  generalize c.center = mid at *
  cases mid with
  | none => simp [retireCenterHeap,eq]
  | some x =>
    cases alive <;> simp [retireCenterHeap,eq]
    by_cases ne : i = x.1
    · subst i; simp
    simp [Finmap.lookup_erase_ne ne,eq]

theorem swept (detached : c.header = none) (chain : Patch.Chain g w xs)
    (sep : g.Disjoint h) :
    Arena.clearedRows ((c.edit xs).heap (g ∪ h)) (xs.map Prod.fst) = residual h c xs := by
  apply Finmap.ext_lookup
  intro i
  rw [Arena.clearedRows_lookup]
  have small : (residual h c xs).keys ⊆ h.keys := by
    rw [residual_keys]
    exact Finset.sdiff_subset.trans Finset.sdiff_subset
  split
  · rename_i m
    symm
    apply Finmap.lookup_eq_none.mpr
    exact fun z => sep i (by rw [← Finmap.mem_keys,chain.keys];simpa using m)
      (Finmap.mem_keys.mp (small (Finmap.mem_keys.mpr z)))
  rename_i m
  rw [outside detached i m]
  have ne : i ∉ g := by rw [← Finmap.mem_keys,chain.keys];simpa using m
  simp only [residual,Arena.clearedRows_lookup]
  generalize centerSurvived c.left c.center c.right xs = alive
  generalize c.center = mid
  cases mid with
  | none => simp [retireCenterHeap,Finmap.lookup_union_right ne]
  | some x =>
    cases alive <;> simp [retireCenterHeap,Finmap.lookup_union_right ne]
    by_cases e : i = x.1
    · subst i; simp
    simp [Finmap.lookup_erase_ne e,Finmap.lookup_union_right ne]

end Roof

end DCH.Unified.Merger.PhysMergerWindow
