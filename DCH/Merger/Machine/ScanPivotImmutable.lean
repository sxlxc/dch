module

public import DCH.Merger.Machine.ScanPivotCreated
import Mathlib.Tactic

/-! Across successive calls in one direction the fixed table and all leaf payloads survive. Only archived search frames move. Charge temporary records in the same units as the direct merger. -/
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


variable {before after work : ℕ} {Z : Inputs} {out : CallResult (Model Z d X)}

theorem LinkedStep.unchanged (exec : LinkedStep I d handle L reuse csp before w out work after)
    (ok : w.Valid) (res : Returned w L csp out) :
    out.state.table=w.table ∧ stored w.table out.state.loc=stored w.table w.loc := by
  refine ⟨by cases exec <;> rfl,stored_equal ?_⟩
  intro q hq
  exact res.preserved q (source_point (ok.fixedSet ▸ hq)) (source_point (res.valid.fixedSet ▸ hq))

def linkedRate (csp : ℕ) := 6000*stepRate csp

def linkedPeak (csp : ℕ) :=
  stepSpace csp+284+16*(linkedEndowment csp+2*linkedRate csp)

private theorem peakSum {O W F P A B G H C D R U M N Q : ℕ} (cap : P≤C*(1+M+N+Q))
    (a : A≤142*(1+M+N)) (b : B≤142*(1+G+H)) (sz : G+H≤M+N+Q) (rep : O≤G+H)
    (step : W+F≤U+R*(1+Q+O)) (fund : U≤D*(M+N)) :
    P+A+B+16*W ≤ (C+284+16*(D+2*R))*(1+M+N+Q) := by
  have first := fund.trans (Nat.mul_le_mul_left D (show M+N≤1+M+N+Q by omega))
  have second := Nat.mul_le_mul_left R (show 1+Q+O≤2*(1+M+N+Q) by omega)
  rw [Nat.mul_left_comm R] at second
  rw [Nat.add_mul (C+284),Nat.add_mul C,Nat.mul_assoc 16,Nat.add_mul D,Nat.mul_assoc 2]
  omega

variable {ans : CallResult (Model (I.replace d p L) d X)}

theorem Returned.linked_peak (res : Returned w L csp ans)
    (ok : w.Valid) (held : w.Indexed before)
    (step : work+ans.state.linkedPhi csp after ≤
      w.linkedPhi csp before+linkedRate csp*(1+L.length+ans.output.length)) :
    ans.peak+w.linkedSize+ans.state.linkedSize+16*work ≤
      linkedPeak csp*(1+I.left.length+I.right.length+L.length) := by
  have stop : ans.output.length≤(J).visible.length := by
    rw [res.report,List.length_map,Inputs.report]
    apply List.length_filter_le
  exact peakSum res.scratch ok.linked_size res.valid.linked_size (result_count I d p L)
    (stop.trans (visible_length _)) step (ok.linked_funds held csp)

structure LinkedReturn (w : Model I d X) (p : Point) (L : List Point) (reuse : Point → Option ℕ)
    (csp before : ℕ) (ans : CallResult (Model (I.replace d p L) d X)) (work after : ℕ) : Prop where
  run : LinkedStep I d (w.loc p) L reuse csp before w ans work after
  correct : Returned w L csp ans
  ready : ans.state.Indexed after
  table : ans.state.table=w.table
  frame : stored w.table ans.state.loc=stored w.table w.loc
  time : work+ans.state.linkedPhi csp after ≤
    w.linkedPhi csp before+linkedRate csp*(1+L.length+ans.output.length)
  scratch : ans.peak+w.linkedSize+ans.state.linkedSize+16*work ≤
    linkedPeak csp*(1+I.left.length+I.right.length+L.length)
  size : ans.state.linkedSize≤142*(1+(I.replace d p L).left.length+(I.replace d p L).right.length)

theorem Model.Valid.advance (ok : w.Valid) (held : w.Indexed before) (legal : changes_)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : w.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (bases_).owns I q i) (large : 125≤csp) :
    ∃ans work after, LinkedReturn w p L reuse csp before ans work after := by
  obtain ⟨r,k,n,exec,res,ready,fee⟩ := ok.linked held legal gp gp' ex ex' inside policy large
  obtain ⟨same,frame⟩ := exec.unchanged ok res
  exact ⟨r,k,n,exec,res,ready,same,frame,fee,res.linked_peak ok held fee,res.valid.linked_size⟩

end Direct
end DCH.Merger.Physical.PaperReplace
