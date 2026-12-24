module

public import DCH.Merger.Machine.ScanPivotBorderSpace
public import DCH.Merger.Machine.ReplaceRimHistory
import Mathlib.Tactic

/-! For any finite legal history on either fixed side, use a single pair of border indices, a single initial balance and the actual result of every call. The history stores each public cost, locator read, report, space bound and next descriptor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))


open EqualityIndex.Pivot.Shared.Incremental


namespace Bordered
open Seeding Rim
open PaperReplace.Extended (Domain within_pad lift_bound)
open PaperReplace.Extended.Adapter
variable {f : Rim.Frame} {R : Finset Point} {U : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length
variable {old_ : State f} {loc : LocatorTable} {r : CallResult (State f)}
  {before after k : ℕ}

open PaperReplace.Extended (Request budget targets Safe SameSide)
variable {cs : List Request} {stop : State f} {last : LocatorTable} {n : ℕ}

inductive LinkedWalk (f : Rim.Frame) (d : Bool) :
    Inputs → State f → LocatorTable → ℕ → List Request → State f → LocatorTable → ℕ → ℕ → Prop
  | stop {I : Inputs} {w : State f} {loc : LocatorTable} {n : ℕ}
      (init : Supplied w I loc d n) :
      LinkedWalk f d I w loc n [] w loc n 0
  | step {I : Inputs} {p : Point} {L : List Point} {cs : List Request}
      {w z : State f} {loc next last : LocatorTable} {before after n k m : ℕ}
      (r : CallResult (State f)) (read : (ops f).read w (loc.locate p)=some p)
      (run : Linked w d (loc.locate p) L before r k after)
      (post : Returned w I (I.replace d p L) loc L r next)
      (time : k+linkedBalance r.state after ≤ linkedBalance w before+6000*rate*(1+L.length+r.output.length))
      (scratch : r.peak+capacity I+capacity (I.replace d p L)+16*k≤
        replacePeak*(1+I.left.length+I.right.length+L.length))
      (rest : LinkedWalk f d (I.replace d p L) r.state next after cs z last n m) :
      LinkedWalk f d I w loc before (⟨d,p,L⟩::cs) z last n (k+m)

private theorem linkTwo {a b c x y t u h : ℕ} (one : a+y≤x+h*t) (two : b+c≤y+h*u) :
    a+b+c≤x+h*(t+u) := by rw [Nat.mul_add]; omega

theorem LinkedWalk.cost (run : LinkedWalk f d I old_ loc before cs stop last n k) :
    k+linkedBalance stop n≤linkedBalance old_ before+6000*rate*budget I cs := by
  induction run with
  | stop => simp only [budget,Nat.mul_zero,Nat.add_zero,Nat.zero_add,le_rfl]
  | step _ _ _ res paid _ _ ih =>
    rw [res.ordered,List.length_map] at paid
    exact linkTwo paid ih

theorem linked_walk (h : f.Suitable R) (old : Domain R I) (ready : Supplied old_ I loc d before)
    (safe : Safe I cs) (sub : targets I cs⊆R) (side : SameSide d cs) :
    ∃z last n k,LinkedWalk f d I old_ loc before cs z last n k ∧
      Supplied z (Extended.finish I cs) last d n := by
  induction cs generalizing I old_ loc before with
  | nil => exact ⟨_,_,_,_,.stop ready,ready⟩
  | cons c cs ih =>
    rcases c with ⟨g,p,L⟩
    obtain ⟨same,rest⟩ := List.forall_mem_cons.mp side
    change g=d at same
    subst g
    obtain ⟨new_,later,points⟩ := Extended.next safe sub
    have legal : LegalReplace I d p L := safe.1.1
    have hit := (locators ready.1).2 p legal.exposed
    obtain ⟨r,k,n,next,exec,res,proceed,paid,peak⟩ := served h ready old legal new_
    obtain ⟨z,last,b,m,more,valid⟩ := ih new_ proceed later points rest
    exact ⟨z,last,b,k+m,.step r hit exec res paid peak more,valid⟩

private theorem initialSum {i k u v m b c h : ℕ}
    (init : i+k≤c*m) (trace : u+v≤k+h*b) : i+u+v≤c*m+h*b := by omega

theorem linked_sequence (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (safe : Safe I cs) (side : SameSide d cs) :
    ∃(f : Rim.Frame) (start : CallResult (State f)) (loc : LocatorTable) (z : State f) (last : LocatorTable) (t m k n : ℕ),
      Loaded f I start t m ∧ start.output=I.visible.map loc.locate ∧
      start.peak+capacity I+16*t≤setupPeak*(1+I.left.length+I.right.length) ∧
      LinkedWalk f d I start.state loc m cs z last n k ∧
      Supplied z (Extended.finish I cs) last d n ∧ last.Valid (Extended.finish I cs) ∧
      t+k+linkedBalance z n≤linkedStartRate*(1+I.left.length+I.right.length)+6000*rate*budget I cs := by
  obtain ⟨f,h⟩ := Rim.Frame.choose (targets I cs)
  have ok : Domain (targets I cs) I := ⟨Extended.initial I cs,legal,gp,ex⟩
  obtain ⟨r,t,m,loc,build,ready,order,paid,peak⟩ := provisioned h ok
  obtain ⟨z,last,n,k,run,left⟩ := linked_walk h ok (ready d) safe (Finset.Subset.refl _) side
  exact ⟨f,r,loc,z,last,t,m,k,n,build,order,peak,run,left,(locators left.1).1,initialSum paid run.cost⟩

end Bordered

end Direct
end DCH.Merger.Physical.PaperReplace
