module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceMixedCall

/-! An arbitrary sequence of actual calls on the same represented merger. The cost of every physical side change appears in the accumulated bound. -/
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

namespace Mixed
open Threaded (Model)
variable {g : Bool} {U : Finset Point} {cs : List Request} {n : ℕ}

variable {w : Mounted f I} {z : Mounted f Y} {c : Request}

def turns : Bool → Inputs → List Request → ℕ
  | _,_,[] => 0
  | d,I,c::cs => change d c.side I+turns c.side (c.apply I) cs

theorem fixed (side : SameSide d cs) : turns d I cs=0 := by
  induction cs generalizing I with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨here,more⟩ := List.forall_mem_cons.mp side
    rw [turns,here,ih more,change,ite_eq_left rfl,Nat.add_zero]

inductive Walk (f : Rim.Frame) :
    {I : Inputs} → Mounted f I → List Request → {Y : Inputs} → Mounted f Y → ℕ → Prop where
  | stop {I : Inputs} (s : Mounted f I) : Walk f s [] s 0
  | step {I Y : Inputs} {c : Request} {cs : List Request} {n : ℕ} {s : Mounted f I} {z : Mounted f Y}
      (out : CallResult (Mounted f (c.apply I)))
      (read : s.loc.deref (s.loc.locate c.pivot)=some c.pivot)
      (run : Runs s c.side (s.loc.locate c.pivot) c.fresh out)
      (post : Post s c out) (tail : Walk f out.state cs z n) :
      Walk f s (c::cs) z (out.time+n)

theorem Walk.paid (trace : Walk f w cs z n) :
    n+z.phi≤w.phi+Model.fee 125*budget I cs+fee*turns w.side I cs := by
  induction trace with
  | stop => rw [budget,turns,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  | step out _ _ post _ ih =>
    have one := post.work
    rw [post.side] at ih
    rw [budget,turns,Nat.mul_add,Nat.mul_add]
    omega

theorem walk (h : f.Suitable R) (old : Domain R I) (ready : w.Ready)
    (safe : Safe I cs) (sub : targets I cs⊆R) :
    ∃ (z : Mounted f (finish I cs)) (n : ℕ),Walk f w cs z n ∧
      z.Ready ∧ z.loc.Valid (finish I cs) := by
  induction cs generalizing I with
  | nil => exact ⟨w,0,.stop w,ready,old.read h ready.base.valid.valid_locators⟩
  | cons c cs ih =>
    obtain ⟨later,more,points⟩ := next safe sub
    have legal := safe.1.1
    have read := old.read h ready.base.valid.valid_locators
    obtain ⟨out,run,post⟩ := call (c:=c) h ready old legal later
    obtain ⟨z,n,rest,valid,loc⟩ := ih later post.ready more points
    exact ⟨z,out.time+n,.step out (read _ legal.exposed) run post rest,valid,loc⟩

end Mixed

end Extended

end DCH.Merger.Physical.PaperReplace
