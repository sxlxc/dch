module

public import DCH.Merger.Machine.ReplaceSymbolicExtract
public import DCH.Merger.Machine.ReplaceSymbolicTickets
public import DCH.Merger.Machine.ReplaceSymbolicRayPorts
public import DCH.Merger.Machine.ReplaceSymbolicGapPorts
import Mathlib.Tactic

/-! Each FindBridge input packet is obtained from the native request queue, ray cache or source headers. The cost of these reads and register assignments is included in the native replacement clock. -/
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

namespace Native

def Feed (v : Mem) (ps : List (Option Args)) (n : ℕ) :=
  ∃xs ys z i j k, ps=xs++ys++[z] ∧
    Tickets v (v.reg 36) xs i ∧ Rays v allRays ys j ∧ Load v v gapCode z k ∧ n=i+j+k

private theorem partition {fs rs : List (Option ExecutedSearch)} {ps : List (Option Args)}
    (ports : List.Forall₂ (Fits Y W) (fs++rs) ps) :
    ∃xs ys,ps=xs++ys ∧ List.Forall₂ (Fits Y W) fs xs ∧ List.Forall₂ (Fits Y W) rs ys := by
  induction fs generalizing ps with
  | nil => exact ⟨[],ps,rfl,.nil,ports⟩
  | cons f fs ih =>
    cases ports with
    | @cons _ a _ _ fit rest =>
      obtain ⟨xs,ys,rfl,first,last⟩ := ih rest
      exact ⟨a::xs,ys,rfl,.cons fit first,last⟩

end Native

variable {j : Journal} {loc : Point → ℕ} {chain : Bool → List Cell} {d : Bool}
  {ps : List (Option Args)}

theorem Journal.arguments (history : j.Logged I Y p loc chain h) (eligible : Eligible j I Y p d)
    (dis : exclusive Y)
    (ports : List.Forall₂ (Fits Y j.C.toWorld) (j.finite_++j.rays++[j.gap]) ps) :
    ∃k,Native.Feed j.start ps k ∧ k≤j.native := by
  obtain ⟨front,back,rfl,part,last⟩ := Native.partition ports
  obtain ⟨xs,ys,rfl,left,right⟩ := Native.partition part
  cases last with
  | @cons _ a _ _ fit rest =>
    cases rest
    have pre := ready history.opened
    have pts : Complete Y j.C.toWorld := history.opened.scene.points
    obtain ⟨dir,old,phys⟩ := eligible.rays
    obtain ⟨u,tickets,one⟩ := Native.tickets pts dis pre.zero eligible.queue.valid
      eligible.queue.links history.served left
    obtain ⟨v,rays,two⟩ := Native.rays pre pts dis phys.port phys.cache history.sided right
    obtain ⟨w,gap,three⟩ := Native.gap pre pts dis history.final_ fit
    refine ⟨u+v+w,⟨xs,ys,a,u,v,w,rfl,?_,rays,gap,rfl⟩,?_⟩
    · rw [eligible.queue.head_]
      exact tickets
    · unfold Journal.native replacementTime RepairBatch.time
      omega

theorem Journal.supplied_batch {s : Specialized.Setting} {D : Finset Tie.Payload}
    {m z : Heap} {k : ℕ} (history : j.Logged I Y p loc chain h) (eligible : Eligible j I Y p d)
    (dis : exclusive Y)
    (batch : Performed Y j.C.toWorld s D j.start m (j.finite_++j.rays++[j.gap]) k z) :
    ∃ps out n,Native.Feed j.start ps n ∧ n≤j.native ∧
      List.Forall₂ (Fits Y j.C.toWorld) (j.finite_++j.rays++[j.gap]) ps ∧
      Batch j.start.reg m ps z out k ∧ out.map (contacts s z)=landings (j.finite_++j.rays++[j.gap]) := by
  obtain ⟨ps,out,ports,trace,answers⟩ := batch.run
  obtain ⟨n,loaded,price⟩ := arguments history eligible dis ports
  exact ⟨ps,out,n,loaded,price,ports,trace,answers⟩

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
