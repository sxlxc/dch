module

public import DCH.Merger.Machine.ScanPivotSpace
import Mathlib.Tactic

/-! The creation sweep reads the complete fixed chain starting at its header. Each candidate locator is fetched through field two of that very source record. Its mathematical name is never used for a lookup. -/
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


open EqualityIndex.Pivot.Shared.Incremental


inductive ReadNames (h : Storage) : Word → List ℕ → ℕ → Prop
  | done : ReadNames h .nil [] 1
  | next {u id_ v tail k}
      (value : FingerTree.Code.read h u 2=some (.ptr id_))
      (link : FingerTree.Code.read h u 1=some v)
      (rest : ReadNames h v tail k) : ReadNames h (.ptr u) (id_::tail) (k+4)

theorem read_names {h : Storage} {src : List Cell} {loc : Point → ℕ} {room : Point → ℕ}
    (path : Chain h 1 src) (names : ∀c∈src,Routing h loc room c) :
    ReadNames h (Physical.head src) ((src.map Cell.point).map loc) (4*src.length+1) := by
  induction src with
  | nil => exact .done
  | cons c tail ih =>
    obtain ⟨row,lookup,_,link,_,rest⟩ := path
    rw [List.length_cons,show 4*(tail.length+1)+1=4*tail.length+1+4 by omega]
    exact .next (names c List.mem_cons_self).backlink
      (by simp [FingerTree.Code.read,lookup,link]) (ih rest (fun a m => names a (.tail _ m)))

def Model.InputNames (w : Model I d X) (work : ℕ) :=
  ∃start k,FingerTree.Code.read w.source.heap (headers w.source.l w.source.r (!d)) 1=some start ∧
    ReadNames w.source.heap start ((w.table.data.toList.map SiteInput.p).map w.loc) k ∧ work=k+2

theorem Model.Valid.names (ok : w.Valid) :
    w.InputNames (4*w.table.data.size+3) := by
  obtain ⟨_,rep⟩ := ok.bridge.ready
  let src := cells (!d) w.source.A w.source.B
  have path : Thread w.source.heap (headers w.source.l w.source.r (!d)) src := by
    unfold src
    cases bit : !d
    · exact rep.roots.leftSource
    · exact rep.roots.rightSource
  have tags : ∀c∈src,Routing w.source.heap w.loc (fun z => w.source.room z true) c := by
    intro c m
    exact ok.bridge.route (Reclaim.in_body (g:=!d) m)
  have points : src.map Cell.point=w.table.data.toList.map SiteInput.p := by
    rw [w.table.points,ok.fixedSet,←ok.legal.side_canonical]
    exact rep.side_points _
  have call := read_names path.cells tags
  have length : src.length=w.table.data.size := by simpa using congrArg List.length points
  rw [points,length] at call
  refine ⟨Physical.head src,_,?_,call,rfl⟩
  have link := path.forward.1
  have align (cs : List Cell) : Physical.head cs=nextAt (cs.map Cell.addr) .nil := by cases cs <;> rfl
  rw [align]
  exact link

end Direct
end DCH.Merger.Physical.PaperReplace
