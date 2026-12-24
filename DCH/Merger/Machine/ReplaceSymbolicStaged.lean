module

public import DCH.Merger.Machine.ReplaceSymbolicStageQueue
import Mathlib.Tactic

/-! Use the packet queue on the recorded finite, ray and gap phases. The queue has one row per actual search, and at most five rows beyond the finite ticket count. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}


variable {j : Journal} {loc : Point → ℕ} {chain : Bool → List Cell} {d : Bool} {L : List Point}

private theorem finite_count {qs : List Ticket} {os : List (Option ExecutedSearch)}
    (run : History C Y h k qs os) : os.length=qs.length := by
  induction run with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

private theorem ray_count {now : Ray → Option RayRow} {is : List Ray}
    {os : List (Option ExecutedSearch)} (run : Results C I Y p now h k is os) :
    os.length=is.length := by
  induction run with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Journal.Logged.packet_count (log : j.Logged I Y p loc chain h) :
    (landings (j.finite_++j.rays++[j.gap])).length ≤ j.tickets.length+5 := by
  have few : (landings (j.finite_++j.rays++[j.gap])).length ≤
      (j.finite_++j.rays++[j.gap]).length := List.length_filterMap_le ..
  refine few.trans ?_
  rw [List.length_append,List.length_append,finite_count log.served,ray_count log.sided]
  exact le_rfl

theorem Journal.staged {s : Specialized.Setting} {D : Finset Tie.Payload} {m z : Heap} {k : ℕ}
    (history : j.Logged I Y p loc chain h) (eligible : Eligible j I Y p d)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉Y.points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition Y.points)
    (ex : exclusive I) (ex' : exclusive Y) (effect : Y=I.replace d p L)
    (batch : Performed Y j.C.toWorld s D j.start m (j.finite_++j.rays++[j.gap]) k z) :
    ∃out n,Native.Staged j.start (Native.start j.start) m z out n k ∧
      n≤j.native ∧ out.map (contacts s z)=landings (j.finite_++j.rays++[j.gap]) ∧
      n+k+2+10*out.length≤j.native+2*k ∧ out.length≤j.tickets.length+5 := by
  obtain ⟨out,n,run,fee,correct⟩ := automatic history eligible ok legal gone gp gp' ex ex' effect batch
  refine ⟨out,n,run.stage,fee,correct,run.stage.bound.1.trans (Nat.add_le_add_right fee _),?_⟩
  rw [←List.length_map (f:=contacts s z),correct]
  exact history.packet_count

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
