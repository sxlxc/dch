module

public import DCH.Merger.Machine.ReplaceMeter

/-! Dispatch on a borrowed input list. One payload comparison detects a retained pivot. Otherwise the program installs the packet and executes the chosen interior branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}

namespace Cabinet
variable {f : Cabinet I d X}

/-- Dereference the handle and compare two scalar coordinates with the head.
A null packet immediately takes the deletion branch. -/
def test (f : Cabinet I d X) (handle : ℕ) (L : List Point) : TimeM ℕ Bool := do
  TimeM.tick 1
  match L with
  | [] => pure false
  | q::_ =>
    TimeM.tick 9
    pure (decide (f.readAt handle=some q))

theorem test_cost (f : Cabinet I d X) (handle : ℕ) (L : List Point) :
    (f.test handle L).time≤10 := by
  cases L
  · exact Nat.le_succ_of_le (show 1≤9 from by decide)
  · exact le_rfl

theorem Valid.legal (ok : f.Valid) : I.Legal := by
  obtain ⟨_,rep⟩ := ok.shelled.stationed.ported.tapes.base.main.housed.links.ready
  exact rep.legal

theorem Valid.test (ok : f.Valid) (legal : LegalReplace I d p L) :
    (f.test (f.locateAt p) L).ret=decide (p∈L) := by
  have point := ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  by_cases kept : p∈L
  · rw [Solo.retain_one ok.legal legal kept]
    simp [Cabinet.test,point]
  cases L with
  | nil => simp [Cabinet.test]
  | cons q qs =>
    have different : p≠q := fun eq => kept (eq ▸ List.mem_cons_self)
    simp [Cabinet.test,point,kept,different]

def keepResult (f : Cabinet I d X) (handle : ℕ) (L : List Point) : CallResult (Cabinet I d X) :=
  ⟨f,[],(f.test handle L).time+1,f.image.heap.keys.card⟩

def installed (f : Cabinet I d X) (handle : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    {Y : Inputs} (out : CallResult (Cabinet Y d X)) : CallResult (Cabinet Y d X) :=
  let setup := (f.test handle L).time+(Metered.entry f.image.heap d handle L reuse).time
  ⟨out.state,out.output,out.time+setup,out.peak+setup⟩

/-- `Y` indexes the returned proof data. The operational inputs are the saved
state, locator, list and the choice of existing bases. -/
inductive Step (f : Cabinet I d X) (handle : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    (csp : ℕ) : {Y : Inputs} → CallResult (Cabinet Y d X) → Prop where
  | keep (same : (f.test handle L).ret=true) : Step f handle L reuse csp (f.keepResult handle L)
  | splice {p lo hi : Point} {out : CallResult (Cabinet (I.replace d p L) d X)}
      (pivot : f.readAt handle=some p) (diff : (f.test handle L).ret=false)
      (install : (Metered.entry f.image.heap d handle L reuse).ret=
        entryStore (sourceEntry d) (sourceState f.image.heap d) handle L reuse)
      (run : Branch I d p L handle lo hi reuse csp f out) :
      Step f handle L reuse csp (f.installed handle L reuse out)

end Cabinet

end DCH.Merger.Physical.PaperReplace
