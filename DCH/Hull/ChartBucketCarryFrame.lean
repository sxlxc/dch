module

public import DCH.Hull.ChartBucketCarryLevel
import Mathlib.Tactic

/-! Move the closest suspended parent from the caller's frame into
the local heap. The next iteration is then a genuine execution in
that heap with the same address map and a smaller caller frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

variable {h f m p q : Rows 6} {a : ℕ}

theorem subset (sep : Anchor.Together h f q) : Preserves h q := by
  intro i row hit
  have r := sep.localRow _ _ hit
  rw [Anchor.row_refl] at r
  exact r

theorem no_frame (sep : Anchor.Together h ∅ q) : q=h := by
  apply Finmap.ext_lookup
  intro i
  by_cases mem : i∈h
  · obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    exact (subset sep _ _ hit).trans hit.symm
  · have ne : i∉q.keys := by rw [Anchor.keys sep];simpa [Finmap.mem_keys] using mem
    rw [Finmap.lookup_eq_none.mpr mem,Finmap.lookup_eq_none.mpr ne]

theorem fuse (current : Anchor.Together h p q) (back : Anchor.Together f m p) :
    Anchor.Together h f (h∪f) ∧ Anchor.Together (h∪f) m q := by
  have disjoint (i) (hi : i∈h.keys) (mem : i∈f.keys) : False := current.separate i hi (back.member mem)
  have fromH : Preserves h (h∪f) := by
    intro i row hit
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit)];exact hit
  have fromF : Preserves f (h∪f) := by
    intro i row hit
    rw [Finmap.lookup_union_right (show i∉h from fun m => disjoint i m (Finmap.mem_of_lookup_eq_some hit))]
    exact hit
  have fromBoth : Preserves (h∪f) q := by
    intro i row hit
    by_cases live : i∈h
    · rw [Finmap.lookup_union_left live] at hit
      exact subset current _ _ hit
    · rw [Finmap.lookup_union_right live] at hit
      exact current.callerRow _ _ (subset back _ _ hit)
  refine ⟨⟨?_,disjoint,?_,fromF⟩,?_,?_,?_,fun i row hit => current.callerRow _ _ (back.callerRow i row hit)⟩
  · rw [Finmap.keys_union,show (Function.Embedding.refl ℕ : ℕ→ℕ)=id by rfl,Finset.image_id,Finset.union_comm]
  · intro i row hit;rw [Anchor.row_refl];exact fromH i row hit
  · rw [Anchor.keys current,Anchor.keys back,Finmap.keys_union,
      show (Function.Embedding.refl ℕ : ℕ→ℕ)=id by rfl,Finset.image_id]
    ext i
    simp only [Finset.mem_union]
    tauto
  · intro i mem
    rw [Finmap.keys_union] at mem
    rcases Finset.mem_union.mp mem with live|live
    · exact fun hit => current.separate i live (back.external hit)
    · exact back.separate i live
  · intro i row hit;rw [Anchor.row_refl];exact fromBoth i row hit

def Unlinked (a : ℕ) (f : Rows 6) := ∀i row,f.lookup i=some row → Anchor.Free a row

theorem join (live : Anchor.Held a h) (safe : Unlinked a f) : Anchor.Held a (h∪f) := by
  refine ⟨?_,?_⟩
  · rw [Finmap.keys_union];exact Finset.mem_union_left _ live.live
  intro i row hit
  by_cases mem : i∈h
  · rw [Finmap.lookup_union_left mem] at hit;exact live.free _ _ hit
  · rw [Finmap.lookup_union_right mem] at hit;exact safe _ _ hit

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
