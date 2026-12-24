module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Next
import Mathlib.Tactic

/-! Restart the scan with the next pair of active fingers. The physical
frame is charged one extra row per unprocessed probe. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

open TieBookWrapper (Row)
variable {ds : List Span} {ids : List ℕ} {frame : Heap} {inv : Bool}

variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {out : Triple} {after_ cost : ℕ}
  {q : PayloadQuery j.state j.a j.d} {pending : List SiteData} {later : List Event} {input : Triple}

open Decode (Op link)
variable {new : List Event} {op : Op} {move : Move} {parent : Heap} {old : Word}

theorem Advance.restart (step : Advance x sd τ h base W js old events input cost more pending later
    frame new ids op)
    (stack : Managed parent base xs z (d::ds))
    (log : Contact.Log parent events)
    (cap : peak frame (occupancy more []) + 10 * probes more + 11 ≤ limit) :
    ∃ v z' g core,
      (adjust.toRoutine jump).Runs (input.extend (record z xs move)) (v.extend z') 15 (input.size+1) ∧
      Projection x sd h parent core old v new ids op pending ∧
      Managed core g xs z' (move.children d ++ ds) ∧ z' 0 = z 0 ∧
      peak g (occupancy more []) + 10 * probes more + 10 ≤ limit ∧
      ScanFrame g v more [] later ∧ PresentJobs x sd τ h (primaryState v) more ∧
      Contact.Log core later ∧ v.reg (primary (slot (Emit.source 3))) = headE later := by
  obtain ⟨ks,region,top,cells,lead⟩ := stack
  obtain ⟨core,physical,virt⟩ := step.project region
  have st : Managed core frame xs z (d::ds) := by
    refine ⟨ks,physical,top,cells.move ?_,lead⟩
    intro i m
    exact (projected step.grows _ ((region.domain _).mpr (.inl m))).symm
  have current := virt.log log step.next.2.2 step.eventsEq physical
  have zero : input.reg (primary (slot (arg 9))) = .nil := by
    obtain ⟨⟨s,a,b,bot,rfl,lay⟩,_⟩ := step.next
    rw [packScan.get]
    exact lay.2.2.2.2.2.1
  obtain ⟨v,z',g,run,ch,managed,kept⟩ := adjust_runs zero st step.next.region move
  obtain ⟨_,reg,_⟩ := id managed
  obtain ⟨init,present⟩ := ch.scan step.next step.present (current.mono reg.keep)
  refine ⟨v,z',g,core,run,?_,managed,kept,?_,init,present,current,by rw [ch.same,step.head]⟩
  · exact ⟨virt.grows,virt.length,virt.clean,virt.dividers,virt.parked,virt.here,virt.row,
      by rw [Decode.link,ch.same];exact virt.ptr,virt.aux,virt.live⟩
  have := ch.size
  unfold peak at cap ⊢
  omega

def body : Code := .seq jump round (adjust.toRoutine jump)
def program : Code := repeatWhileNeq (main (primary (port 0))) zero jump body

theorem body_runs {mid : Triple} {z' a : Aux}
    (pos : 1 ≤ limit) (turn : round.Runs (u.extend z) (mid.extend a) k (limit-1))
    (next : (adjust.toRoutine jump).Runs (mid.extend a) (v.extend z') 15 (mid.size+1)) :
    body.Runs (u.extend z) (v.extend z') (k+1+15) limit := by
  have := turn.output_size
  change mid.size ≤ _ at this
  exact (Routine.seq_runs _ turn next).mono le_rfl (by omega)

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
