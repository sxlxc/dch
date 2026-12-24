module

public import DCH.Merger.Machine.ReplaceSymbolicDriven
public import DCH.Merger.Machine.ReplaceSymbolicRayControl
public import DCH.Merger.Machine.ReplaceSymbolicGapControl
import Mathlib.Tactic

/-! The native register file determines all branch decisions and search arguments. The only extra clock is that of the charged symbolic walks on the same requests. The result contains exactly their landing contacts. -/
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

theorem Journal.decisions (history : j.Logged I Y p loc chain h) (eligible : Eligible j I Y p d)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉Y.points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition Y.points)
    (ex : exclusive I) (ex' : exclusive Y) (effect : Y=I.replace d p L) :
    ∃n,Native.Decisions j.start (Native.start j.start)
      ((j.finite_++j.rays++[j.gap]).map Option.isSome) n ∧ n≤j.native := by
  subst Y
  have pre := ready history.opened
  obtain ⟨before,cut,lo⟩ := eligible.split
  obtain ⟨dir,old,phys,requests_,earlier,pivot⟩ := eligible.source
  obtain ⟨l,gap,last⟩ := Native.Decisions.last legal gone cut lo eligible.high pre
    history.opened.scene.points history.final_
  obtain ⟨b,ray,second⟩ := Native.Decisions.append_rays pre history.opened ok legal.result legal.exposed
    gp gp' ex ex' phys earlier eligible.current pivot requests_ history.sided gap
  obtain ⟨n,decisions,first⟩ := Native.Decisions.append_finite pre eligible.queue.valid
    eligible.queue.links history.served ray
  refine ⟨n,?_,?_⟩
  · rw [Native.start,eligible.queue.head_,List.map_append,List.map_append,List.append_assoc]
    exact decisions
  · unfold Journal.native replacementTime RepairBatch.time
    omega

theorem Journal.automatic {s : Specialized.Setting} {D : Finset Tie.Payload} {m z : Heap} {k : ℕ}
    (history : j.Logged I Y p loc chain h) (eligible : Eligible j I Y p d)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉Y.points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition Y.points)
    (ex : exclusive I) (ex' : exclusive Y) (effect : Y=I.replace d p L)
    (batch : Performed Y j.C.toWorld s D j.start m (j.finite_++j.rays++[j.gap]) k z) :
    ∃out n,Native.Automatic j.start (Native.start j.start) m z out n k ∧
      n≤j.native ∧ out.map (contacts s z)=landings (j.finite_++j.rays++[j.gap]) := by
  obtain ⟨n,control,price⟩ := decisions history eligible ok legal gone gp gp' ex ex' effect
  obtain ⟨out,_,routed,_,contacts⟩ := route history eligible ex' batch
  exact ⟨out,n,Native.driven control routed,price,contacts⟩

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
