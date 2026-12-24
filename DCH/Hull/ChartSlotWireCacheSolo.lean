module

public import DCH.Hull.ChartSlotWireCacheTarget
import Mathlib.Tactic

/-! Verify the side test for arbitrary sibling chains on either side of an actual newly allocated singleton, including empty sibling blocks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

variable {S T : Finset Point} {l r child leaf root dir : ℕ} {p : Point}

theorem singleton_leaf (cell : Singleton.Ready H l (d.base p) i p) :
    Vertical H (d.base p) l i 0 := by
  obtain ⟨n,path⟩ := singleton_vertical cell ⟨i,d.base p,p⟩ List.mem_cons_self
  change Vertical H (d.base p) l i n at path
  have off : FingerTree.Code.read H i 5=some .nil := Option.map_eq_some_iff.mpr ⟨_,cell.occurrence,rfl⟩
  cases n
  · exact path
  · cases path with
    | push _ _ link _ _ => rw [off] at link;cases link

theorem other_source (rhs : JoinVisibility.HullList d H T B) (outside : p∉T) :
    ∀v∈B,v.point≠p := by
  intro v hv same
  have seen : v.point∈UpperChain T := rhs.points ▸ List.mem_map_of_mem hv
  exact outside (same ▸ upperVertices_subset _ (mem_upperChain.mp seen))

theorem separate_header (cell : Singleton.Ready H l (d.base p) i p) (other : Thread H r B)
    (rhs : JoinVisibility.HullList d H T B) (outside : p∉T) : l≠r := by
  intro eq
  subst r
  have same := Option.some.inj ((thread_head cell.thread).symm.trans (thread_head other))
  cases B with
  | nil => cases same
  | cons y ys =>
    have addr : i=y.addr := Word.ptr.inj same
    have src : FingerTree.Code.read H i 0=some (.ptr (d.base p)) :=
      Option.map_eq_some_iff.mpr ⟨_,cell.occurrence,rfl⟩
    rw [addr] at src
    have ptr := (Merger.Physical.SourceSplice.Chain.hasPayload other.cells List.mem_cons_self).1
    have base := Word.ptr.inj (Option.some.inj (ptr.symm.trans src))
    exact other_source rhs outside _ List.mem_cons_self (equal_point other.cells cell.thread.cells base)

theorem Solo.left (cell : Singleton.Ready H l (d.base p) i p) (other : Thread H r B)
    (rhs : JoinVisibility.HullList d H T B) (outside : p∉T) :
    Solo H d [⟨i,d.base p,p⟩] B l r p false := by
  refine ⟨separate_header cell other rhs outside,?_⟩
  intro k z hz pt
  cases k
  · obtain rfl := List.mem_singleton.mp hz
    exact ⟨rfl,singleton_leaf cell⟩
  · exact (other_source rhs outside _ hz pt).elim

theorem Solo.right (cell : Singleton.Ready H r (d.base p) i p) (other : Thread H l A)
    (lhs : JoinVisibility.HullList d H S A) (outside : p∉S) :
    Solo H d A [⟨i,d.base p,p⟩] l r p true := by
  refine ⟨(separate_header cell other lhs outside).symm,?_⟩
  intro k z hz pt
  cases k
  · exact (other_source lhs outside _ hz pt).elim
  · obtain rfl := List.mem_singleton.mp hz
    exact ⟨rfl,singleton_leaf cell⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
