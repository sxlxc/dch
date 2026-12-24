module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceRimHistory

/-! A checked history retains the actual result of each execution.
Every next call starts at the resulting state, with the pivot read
through the locator table of that state. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Seeding Rim Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Extended
variable {f : Rim.Frame} {R X : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

variable {w : Reclaim.Depot (Rim.Frame.pad f I) d X}

variable {cs : List Request} {z : Reclaim.Depot (Rim.Frame.pad f Y) d X} {n : ℕ}

inductive Walk (f : Rim.Frame) (d : Bool) (X : Finset Point) :
    {I : Inputs} → Reclaim.Depot (f.pad I) d X → List Request →
    {Y : Inputs} → Reclaim.Depot (f.pad Y) d X → ℕ → Prop where
  | stop {I : Inputs} (s : Reclaim.Depot (f.pad I) d X) : Walk f d X s [] s 0
  | step {I Y : Inputs} {p : Point} {L : List Point} {cs : List Request} {n : ℕ} {s : Reclaim.Depot (f.pad I) d X} {z : Reclaim.Depot (f.pad Y) d X}
      (out : CallResult (Reclaim.Depot (f.pad (I.replace d p L)) d X))
      (read : s.loc.deref (s.loc.locate p)=some p)
      (run : Reclaim.Run s (s.loc.locate p) L (fun _ => none) 125 out)
      (post : Returned I (I.replace d p L) s L out)
      (tail : Walk f d X out.state cs z n) :
      Walk f d X s (⟨d,p,L⟩::cs) z (out.time+n)

theorem Walk.paid (trace : Walk f d X w cs z n) :
    n+z.phi 125≤w.phi 125+Reclaim.rate 125*budget I cs := by
  induction trace with
  | stop => rw [budget,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  | step out _ _ post _ ih => exact telescope post.work ih

theorem walk (h : f.Suitable R) (old : Domain R I) (ready : Valid f I w)
    (safe : Safe I cs) (sub : targets I cs⊆R) (side : SameSide d cs) :
    ∃z : Reclaim.Depot (f.pad (finish I cs)) d X,∃n,Walk f d X w cs z n ∧
      Valid f (finish I cs) z ∧ z.loc.Valid (finish I cs) := by
  induction cs generalizing I with
  | nil => exact ⟨w,0,.stop w,ready,old.read h ready.1.valid.valid_locators⟩
  | cons c cs ih =>
    rcases c with ⟨g,p,L⟩
    obtain ⟨same,rest⟩ := List.forall_mem_cons.mp side
    change g=d at same
    subst g
    obtain ⟨new_,later,points⟩ := next safe sub
    have legal : LegalReplace I d p L := safe.1.1
    have read := old.read h ready.1.valid.valid_locators
    obtain ⟨out,run,post⟩ := replace h ready old legal new_
    obtain ⟨z,n,more,valid,loc⟩ := ih new_ post.valid later points rest
    exact ⟨z,out.time+n,.step out (read p legal.exposed) run post more,valid,loc⟩

end Extended

end DCH.Merger.Physical.PaperReplace
