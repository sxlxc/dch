module

public import DCH.Unified.Merger.GuardWindowBridge.Plan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

open MergerCharges Billing
variable {I : Inputs} {side : Bool} {v : SpliceView} {L : List Point}
    {d : Directory} {dir phi : ℕ} {loc : LocatorTable} {owned : Rows 10}
    {scratch : ℕ} {p : Plan I side v L}
local notation "J" => I.replace side v.old L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)
local notation "M" => 1 + List.length (Inputs.left I) + List.length (Inputs.right I) + List.length L

theorem Plan.Execution.budget {t qs rs next ads} (reserve : ℕ)
    (inv : p.Inventory) (run : p.Execution d loc t qs rs next ads) :
    p.output.first.w.size+p.output.second.w.size ≤ 432*(1+L.length) ∧
    p.price rs + priced extra J p.archive.new reserve ≤ priced extra I p.archive.old reserve +
      (Billing.fixed+81+81*(unitPrice+extra))*(N) := by
  obtain ⟨_,_,_,done,_⟩ := run.stages
  obtain ⟨_,out⟩ := done.result
  obtain ⟨_,tape⟩ := done.rows
  obtain ⟨family⟩ := run.family
  have len := done.events.count p.edit.legal p.edit.edit p.edit.gp p.edit.gp' p.edit.dis p.edit.dis'
  obtain ⟨_,a,b⟩ := inv.first.sizes p.fit
  obtain ⟨_,c,e⟩ := inv.second.sizes p.fit
  have sizes : p.output.first.w.size+p.output.second.w.size ≤ 432*(1+L.length) := by
    change p.job.left.window.size+p.job.right.window.size ≤ _
    omega
  have spent : p.output.first.spent.keys.card+p.output.second.spent.keys.card ≤ 4*(L.length+26) := by
    change p.output.x.spent.keys.card+p.output.y.spent.keys.card ≤ _
    omega
  have patch : p.ids.length ≤ L.length+2 := by rw [Plan.ids,List.length_map];exact p.patch.length
  exact ⟨sizes,Billing.paid p.edit p.archive family tape out.hits len sizes spent patch⟩

/-- Both bounds use the same results written by the queue drain.
The tree reserve is unchanged by these routines. -/
theorem certified_from_tiling {t qs rs next ads} (frame : Rows 10) (reserve : ℕ)
    (rep : MergerRep d dir I loc phi owned)
    (start : p.s.size ≤ owned.keys.card+scratch*(M)+frame.keys.card)
    (inv : p.Inventory) (run : p.Execution d loc t qs rs next ads) :
    p.peak ≤ spaceRate 656 14 (scratch+64)*(M)+frame.keys.card ∧
    p.price rs + priced extra J p.archive.new reserve ≤ priced extra I p.archive.old reserve +
      (Billing.fixed+81+81*(unitPrice+extra))*(N) := by
  obtain ⟨_,_,_,done,_⟩ := run.stages
  obtain ⟨_,out⟩ := done.result
  obtain ⟨_,tape⟩ := done.rows
  obtain ⟨family⟩ := run.family
  obtain ⟨sizes,bill⟩ := run.budget reserve inv
  exact ⟨Billing.space frame rep start p.edit family tape out.hits sizes,bill⟩

def guardWindowBridgeRoutine := Finish.program

/-- The guard locator, incident scan, clipping, ticket production,
search, both renewals, roof release and hull publication in one run. -/
theorem certified_end_to_end (frame : Rows 10) (reserve : ℕ)
    (rep : MergerRep d dir I loc phi owned)
    (start : p.s.size ≤ owned.keys.card+scratch*(M)+frame.keys.card)
    (inv : p.Inventory) (ready : p.Ready d loc) :
    ∃ t qs rs next ads, guardWindowBridgeRoutine.Runs p.initial t (p.price rs) p.peak ∧
      p.Execution d loc t qs rs next ads ∧ p.Balance t.heap ads ∧ qs.length ≤ 2*L.length+12 ∧
      Queue.Events I J qs (p.job.label ∘ Queue.Ticket.slot) p.job.moved ∧
      ReportPacket10 d t.heap next (t.reg 0) (I.report J) ads ∧
      (∀ q ∈ I.visible, q ∈ (J).visible → next.locate q = loc.locate q) ∧
      p.peak ≤ spaceRate 656 14 (scratch+64)*(M)+frame.keys.card ∧
      p.price rs + priced extra J p.archive.new reserve ≤ priced extra I p.archive.old reserve +
        (Billing.fixed+81+81*(unitPrice+extra))*(N) := by
  obtain ⟨t,qs,rs,next,ads,run,done,len⟩ := p.execute inv ready
  obtain ⟨_,_,_,info,_⟩ := done.stages
  exact ⟨t,qs,rs,next,ads,run,done,done.reclaimed,len,info.events,done.result.packet,done.result.stable,
    certified_from_tiling frame reserve rep start inv done⟩

end DCH.Unified.Merger.GuardWindowBridge
