module

public import DCH.Hull.ChartSlotCompanionOuter
import Mathlib.Tactic

/-! Recover the lower hull and cache for recursive moves, as well as the caller links required for cache publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

def Counted (H : Rows 9) (l : ℕ) := ∃x,FingerTree.Code.read H l 2=some (.scalar x)

theorem child_off (count : Counted H l) : child∉q.gone := by
  obtain ⟨x,rd⟩ := count
  have header : PublicHeader K child := by
    exact ⟨⟨(q.fork.lower.length : ℝ),Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩⟩,
      .inr ⟨l,x,Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩,
        Merger.Physical.SourceSplice.Extends.read q.extends_ rd⟩⟩
  exact fun inside => header.disjoint q.currentImage.upperCache (q.gone_subset inside)

theorem lower_off (mem : c∈q.fork.lower) : c.addr∉q.gone := by
  intro inside
  exact q.fork.cacheApart (List.mem_append_right _ (q.gone_subset inside))
    (List.mem_map_of_mem (List.mem_append_left _ mem))

theorem kept_lower (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))
    (count : Counted H l) :
    JoinLevel.Root (q.kept m) child q.fork.childDir l r q.fork.lower ∧
    JoinVisibility.HullList d (q.kept m) (S∪T) q.fork.lower := by
  have th := q.kept_thread ext own q.lowerLevel.level q.currentImage.lowerHull
    (q.child_off count) (by
      intro i hi
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
      exact q.lower_off hc)
  refine ⟨⟨?_,th⟩,th.cells,q.fork.lowerHull.points,q.fork.lowerHull.handles⟩
  have diff : child≠root := by
    have := q.fork.ownsNodes.1
    simp at this
    exact Ne.symm this.1.1
  have off : child∉q.fork.upper.map Cell.addr := by
    intro mem
    exact q.fork.headerApart (show child∈[root,child,leaf] by simp) (by rw [List.map_append];exact List.mem_append_right _ mem)
  have eq (f) : FingerTree.Code.read (q.kept m) child f=
      some (JoinLevel.header q.fork.childDir l r q.fork.lower f) := by
    rw [q.kept_read ext (q.child_off count)]
    simp [off,diff,FingerTree.Code.read,ext _ _ q.lowerLevel.data]
  obtain ⟨r,lk,_⟩ := Option.map_eq_some_iff.mp (eq 0)
  rw [lk]
  exact congrArg some (by funext f;simpa [FingerTree.Code.read,lk] using eq f)

theorem kept_directory (ext : Extends K m.heap) (inputs : ∀x∈A++B,x.base∈H.keys) :
    let x := q.fork.lowerCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨x.regs,q.kept m⟩
      (inputsAt false S T) q.fork.childDir x.l x.r x.a x.b x.entries := by
  refine ready_read q.lower_ready ?_ ?_
  · intro i hi f a b c
    have off : i∉q.gone := fun e => q.fork.cacheSeparate hi (q.gone_subset e)
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (q.lower_live hi)
    rw [Wire.word,q.kept_read ext off]
    simp [a,b,c,FingerTree.Code.read,ext _ _ rd,rd]
  intro c hc f _
  have mem := List.mem_map_of_mem (f:=Cell.base) hc
  rw [q.fork.lowerCopy] at mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (inputs x hx)
  rw [←eq]
  simp only [Wire.word,FingerTree.Code.read,q.kept_old ext _ _ rd,q.extends_ _ _ rd]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
