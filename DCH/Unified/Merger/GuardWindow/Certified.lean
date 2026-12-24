module

public import DCH.Unified.Merger.GuardWindow.Contacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Window
open MergerCharges
variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} {x : Window d I loc side p L} {rs : List SearchResult}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

local notation "M" => 1 + List.length (Inputs.left I) + List.length (Inputs.right I) + List.length L

/-- The charge, space and publication guarantees on the same machine run.
The crossing labels connect the physical tickets to the equality change.
The ledger only pays once per distinct potential drop. -/
theorem certified {k f c o fee trees reserve post scratch dir phi : ℕ}
    {frame owned : Rows 10} {crossing : Queue.Ticket → Point} {moved : Finset Point}
    (rep : MergerRep d dir I loc phi owned) (legal : I.Legal) (edit : LegalReplace I side p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (dis : Disjoint I.left.toFinset I.right.toFinset)
    (dis' : Disjoint (J).left.toFinset (J).right.toFinset)
    (events : Queue.Events I J x.batch.qs crossing moved)
    (slots : ∀ q ∈ x.batch.qs, q.slot ∈ x.pub.frame)
    (data : Match x old new k f) (tree : TreeBill reserve post trees fee)
    (start : x.batch.heap.keys.card ≤ owned.keys.card+scratch*(M)+frame.keys.card)
    (locality : ∀ results, List.Forall₂ Queue.Sound x.batch.qs results →
      x.residual results old new ≤ c*(N) ∧ x.retired+fee ≤ o*((N)+x.volume results)) :
    ∃ t rs ads, bridgeQueueAndRenewRoutine.Runs x.start t (x.price rs) x.peak ∧
      x.Result t rs ads ∧ ReportPacket10 d t.heap x.pub.next (t.reg 0) (I.report J) ads ∧
      (∀ q ∈ I.visible, q ∈ (J).visible → x.pub.next.locate q = loc.locate q) ∧
      List.Forall₂ (fun q r => Queue.Sound q r ∧ t.heap.lookup q.slot = some (Queue.contact q r) ∧
        (x.batch.after rs).lookup q.addr = none) x.batch.qs rs ∧
      x.batch.qs.length ≤ 2*L.length+12 ∧
      x.peak ≤ spaceRate (baseCost k f c) (perDrop k) scratch*(M)+frame.keys.card ∧
      x.price rs + trees + priced (premium o (perDrop k)) J new post ≤
        priced (premium o (perDrop k)) I old reserve + linear o (baseCost k f c) (perDrop k)*(N) := by
  obtain ⟨t,rs,ads,run,result,packet,stable⟩ := bridgeQueueAndRenewRoutine_runs x
  obtain ⟨small,bill⟩ := locality _ result.contacts
  have count := events.count legal edit gp gp' dis dis'
  exact ⟨t,rs,ads,run,result,packet,stable,result.contacts_stored slots,count,
    space frame rep legal edit data result.contacts small start,
    amortized legal edit data result.contacts count small tree bill⟩

end Window

end DCH.Unified.Merger.GuardWindow
