module

public import DCH.Merger.Machine.ReplaceDirectInterpretation

import Mathlib.Tactic

/-! Recover the entry invariants from the resident fields. A directory on a separate heap witnesses a consistent naming of sites. All runtime reads are on the original heap or on the two lanes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

variable {witness : Interpretation v}
local notation "slab_" => Interpretation.slab witness
local notation "data_" => Interpretation.storage witness
local notation "path_" => Interpretation.guide witness
local notation "interprets_" => Interpretation.Valid witness

theorem Model.Valid.interpret (ok : v.Valid) (gp : GeneralPosition I.points)
    (ex : exclusive I) : ∃witness : Interpretation v,witness.Valid := by
  obtain ⟨t,at_,tape⟩ := ok.panel.tape
  obtain ⟨dir,_,made⟩ := Switch.Panel.Directory.write ok.panel gp ex
  have book := made.cabinet gp ex tape
  have proof := IndexedArchive.Guarded.lookup book
  have line := book.shelled.stationed
  obtain ⟨thread,rows,fingers⟩ := line.fingers gp ex
  obtain ⟨ms,get,mark,marks,hit⟩ := line.ported.tapes.base.main.views
  obtain ⟨pos,rank⟩ := Spine.ranks S
  let guide := dir.arc.guide d dir.selected dir.book.ret v.moving.ports dir.guides.ret
  let witness : Interpretation v := ⟨pos,dir.faces,guide,t,⟨ms,get,mark,thread⟩⟩
  have names : ∀e : EdgeEquality S V v.G,witness.slab.nameAt (.equality e)=(dir.faces e.point).addr :=
    fun _ => rfl
  have fields := Spine.project_fields ok.ready ok.live ok.seen ok.indexed rank line.line names v.loc
  refine ⟨witness,rank,rfl,at_,rows,fields,ok.bridge,ok.eqs,marks,hit,?_,ok.ready,
    proof,ok.live,ok.pins,ok.seen,ok.indexed,fields.valid,rfl,fingers,tape⟩
  exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr ok.moving.tags)

end Direct

end DCH.Merger.Physical.PaperReplace
