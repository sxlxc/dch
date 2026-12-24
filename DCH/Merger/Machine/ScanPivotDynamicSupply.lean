module

public import DCH.Merger.Machine.ScanPivotDynamicBoot
public import DCH.Merger.Machine.ScanPivotHistory
import Mathlib.Tactic

/-! The two roots share one heap. Turning the archive only exchanges descriptors. Both directional sweeps get their address tapes from the merger's actual source lists. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Ordinary
open Exchange EqualityIndex.Pivot.Shared.Incremental

theorem Installed.inverse {S T : Finset Point} {G : Finset Shortcut}
    {heap : Storage} {loc : Point → ℕ} {table : CandidateTable S}
    {rs : List (Exchange.Record table T G)} {b : List Descriptor} {n : ℕ}
    (old : Installed heap loc table (rs.map Exchange.Record.active) b n) :
    Installed heap loc table rs b n := by
  induction rs generalizing b n with
  | nil => exact old
  | cons x xs ih =>
    rw [List.map_cons] at old
    cases old with
    | cons win ready tail =>
      refine .cons win ?_ (ih tail)
      cases ready with
      | suspended ok => exact .suspended ok
      | boundary eq ok => exact .boundary eq ok

variable {I : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {z : Model I (!d) (I.side d).toFinset} {f g : List Descriptor} {u v t m n : ℕ}

def Front (w : Model I d X) (f : List Descriptor) (u : ℕ) :=
  Installed w.source.heap w.loc w.table (inside w.arc.main) f u

def Back (w : Model I d X) (g : List Descriptor) (v : ℕ) :=
  Installed w.source.heap w.loc w.other (outside w.arc.rev) g v

theorem toggle (turn : Model.Turn I d w z t) :
    (Front w f u ∧ Back w g v) ↔ (Front z g v ∧ Back z f u) := by
  cases turn with
  | roots a l sw =>
    unfold Front Back
    constructor
    · rintro ⟨left,right⟩
      exact exchanged sw.toSwapped left right
    · rintro ⟨right,left⟩
      change Installed a.source.heap a.loc a.other (inside l.main) _ _ at right
      change Installed a.source.heap a.loc a.table (outside l.rev) _ _ at left
      rw [sw.forward] at right
      rw [sw.reverse] at left
      exact ⟨left,right.inverse⟩

structure Supplied (w : Model I d X) (f : List Descriptor) (m u : ℕ) : Prop where
  run : Sweep w.source.heap w.loc (source w.source.heap (layout w (!d))) w.table w.arc.main
    (row (layout w (!d)) 1) (row (layout w (!d)) 1) f m u
  front : Front w f u
  cost : m+u≤4040200*(1+I.left.length+I.right.length)

theorem supply (ok : w.Valid) (queue : SeedQueue w.table (inside w.arc.main) n)
    (cost : n≤202*(1+I.left.length+I.right.length)) :
    ∃f m u,Supplied w f m u := by
  obtain ⟨f,k,v,run,available,total⟩ := provision (Junction.stored ok).1 queue
  refine ⟨_,_,_,run,available,?_⟩
  have card := ok.table_length
  have bound := ok.volume
  unfold ArchiveSpace.volume at bound
  omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
