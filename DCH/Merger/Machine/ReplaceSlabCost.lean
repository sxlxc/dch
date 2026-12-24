module

public import DCH.Merger.Machine.ReplaceSlabRun

/-! Work and peak space from entry, including the packet, the pivot read and the extent writes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

theorem RepairTrace.Runs.cost (h : r.Runs handle lo hi reuse) :
    r.prefix≤prefixAllowance d L.length := by
  exact Nat.add_le_add_left h.refresh.2.1 _

theorem RepairTrace.Runs.peak (h : r.Runs handle lo hi reuse)
    (body : r.res.peak≤x.v.size+interiorScale csp*(1+I.left.length+I.right.length+L.length)) :
    r.out.peak≤s.heap.keys.card+slabPeak csp*(1+I.left.length+I.right.length+L.length) := by
  let total := 1+I.left.length+I.right.length+L.length
  have base := h.init.source.size
  have cost : r.prefix≤prefixScale*total :=
    h.cost.trans ((prefix_paid d _).trans (Nat.mul_le_mul_left _ (by unfold total; omega)))
  change r.prefix+max (openPeak s.heap L.length) r.res.peak≤s.heap.keys.card+slabPeak csp*total
  unfold slabPeak
  rw [Nat.add_mul,Nat.add_mul]
  unfold total openPeak at *
  omega

theorem RepairTrace.Runs.paid (h : r.Runs handle lo hi reuse)
    (body : prefixAllowance d L.length+r.res.time+r.potential csp≤
      u.potential csp+slabConstant csp*(1+L.length+r.res.output.length)) :
    r.out.time+r.potential csp≤u.potential csp+slabConstant csp*(1+L.length+r.out.output.length) :=
  (Nat.add_le_add_right (Nat.add_le_add_right h.cost _) _).trans body

end DCH.Merger.Physical.PaperReplace
