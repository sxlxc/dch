module

public import DCH.Hull.ChartSlotWireMountedTrim
public import DCH.Hull.ChartSlotWireMountedTables
import Mathlib.Tactic

/-! An earlier paired join remains addressable after arbitrary growth and a physical rank publication. -/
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

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Epoch.Group.Native (Over)
open Lift (FrameChange Shield trim trim_lookup trim_keys)
variable {m k_ : Rows 6} {U D : Rows 9}

namespace Mounted
variable (q : Mounted H K d S T A B l r child leaf root)

theorem owned_live (i) (hi : i∈q.issued.ownedRows) : i∈K.keys := by
  simp only [Image.ownedRows,List.mem_append,List.map_append] at hi
  rcases hi with (header|cache)|occ
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at header
    rcases header with rfl|rfl|rfl
    · exact Finmap.mem_of_lookup_eq_some q.parent.data
    · exact Finmap.mem_of_lookup_eq_some q.lowerLevel.data
    · exact Finmap.mem_of_lookup_eq_some q.extractor.header
  · exact cache.elim q.lower_live q.upper_live
  · exact occ.elim (q.lowerLevel.level.cells.live i) (q.parent.level.cells.live i)

theorem spare (rank : Over m H) (more : Extends K J) (held : FrameChange m k_ J U)
    (i) (hi : i∈q.issued.ownedRows) : i∉k_ ∧ U.lookup i=K.lookup i := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (q.owned_live i hi)
  have notRank : i∉m := by
    intro hit
    obtain ⟨v,read⟩ := Finmap.mem_iff.mp hit
    obtain ⟨_,here,_⟩ := rank.lookup read
    exact q.fresh_ _ hi (Finmap.mem_of_lookup_eq_some here)
  obtain ⟨off,same⟩ := held.away i (Finmap.mem_of_lookup_eq_some (more _ _ rd)) notRank
  exact ⟨off,same.trans ((more _ _ rd).trans rd.symm)⟩

/-- Current join contents after the rank allocator commits the new payload.
The retained Create image remains attached to the very same root. -/
def ranked (rank : Over m H) (more : Extends K J) (held : FrameChange m k_ J U)
    (safe : Shield J U) :
    Mounted (workspace H U k_) U d S T A B l r child leaf root := by
  refine ⟨q.before,q.after_,q.issued,workspace_ext _ _ _,?_,?_,?_⟩
  · intro i hi hit
    rw [workspace,trim_keys] at hit
    exact (Finset.mem_union.mp (Finset.mem_inter.mp hit).2).elim
      (q.fresh_ _ hi) (q.spare rank more held _ hi).1
  · intro i hi
    exact (q.spare rank more held _ hi).2.trans (q.read _ hi)
  · intro i x y hx hy
    obtain ⟨v,rd,first⟩ := Option.map_eq_some_iff.mp (q.coords _ _ _ hx hy).1
    have second : v 1=.scalar y := by simpa [word,FingerTree.Code.read,rd] using (q.coords _ _ _ hx hy).2
    obtain ⟨row,look,xx,yy⟩ := safe.base _ _ (more _ _ rd) (fun h => h _ first)
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,look,xx.trans first⟩,
      Option.map_eq_some_iff.mpr ⟨_,look,yy.trans second⟩⟩

end Mounted


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
