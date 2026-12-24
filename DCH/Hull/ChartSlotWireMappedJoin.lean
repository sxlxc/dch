module

public import DCH.Hull.ChartSlotWireMappedReady
public import DCH.Hull.ChartSlotWireImageIssued
public import DCH.Hull.ChartSlotReportNames
import Mathlib.Tactic

/-! All fields of both counted headers survive packing, including the two extreme pointers. -/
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


open Merger.Physical.SharedHandle
open Merger.Physical.SharedHandle.Alignment
open Merger.Physical.SharedHandle.Creation (headers markWord)
open Lift (moved renamed_read renamed_thread)
variable {g : Names} {es : List Item} {I : Merger.Inputs} {p : Point}
  {regs : FingerTree.Code.Registers}

open Merger.Physical (head)
open Merger.Physical.SourceSplice (ptr lastAddr)

theorem rename_header (g : Names) :
    HeapFrame.row g (JoinLevel.header dir l r A)=
      JoinLevel.header (g dir) (g l) (g r) (A.map (moved g)) := by
  have front_ : HeapFrame.word g (head A)=head (A.map (moved g)) := by cases A <;> rfl
  have last : HeapFrame.word g (ptr (lastAddr A))=ptr (lastAddr (A.map (moved g))) := by
    rw [lastAddr,lastAddr,List.getLast?_map]
    cases A.getLast? <;> rfl
  funext f
  rw [row_apply,JoinLevel.header,JoinLevel.header,List.length_map]
  fin_cases f <;> first | exact front_ | exact last | rfl

theorem rename_level (emb : Embeds g ∅ H K)
    (old : JoinLevel.Root H node dir l r A) :
    JoinLevel.Root K (g node) (g dir) (g l) (g r) (A.map (moved g)) :=
  ⟨by rw [emb.localRow _ _ old.data,rename_header],renamed_thread emb old.level⟩

theorem rename_extractor (emb : Embeds g ∅ H K)
    (old : JoinFork.EmptyLeaf H leaf) : JoinFork.EmptyLeaf K (g leaf) := by
  constructor
  rw [emb.localRow _ _ old.header]
  apply congrArg some
  funext f
  rw [row_apply]
  fin_cases f <;> rfl

theorem rename_hull (emb : Embeds g ∅ H K) (old : JoinVisibility.HullList d H S A) :
    JoinVisibility.HullList (Lift.directory g d) K S (A.map (moved g)) := by
  refine ⟨Lift.renamed_chain emb old.chain,?_,?_⟩
  · rw [List.map_map];exact old.points
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact congrArg g (old.handles _ hx)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
