module

public import DCH.Merger.Machine.ScanPivotBorderCreate
import Mathlib.Tactic

/-! The public size bound reserves room for the two linked source indices and both archive banks. Temporary storage counts the full public peak, both resident images and sixteen additional cells per linked tick. -/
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

def capacity (I : Inputs) := 2556*(1+I.left.length+I.right.length)
def creditLimit := linkedStartRate+linkedEndowment 125*9
def setupPeak := rate+2556+16*linkedStartRate
def replacePeak := rate+2*2556+16*(creditLimit+2*(6000*rate))

theorem pair_size {b : Builder (f.pad I) false} {z t i j} (built : PairBuild b z t i j) :
    b.model.linkedSize+z.linkedSize≤capacity I :=
  built.resident.trans (lift_bound f I 284)

theorem size_one (ok : rep old_ I loc) : old_.store.model.linkedSize≤capacity I := by
  obtain ⟨rfl,ready,_⟩ := ok
  have bound := (Model.Valid.linked_size ready).trans (lift_bound f old_.inputs 142)
  unfold capacity
  omega

def Supplied (w : State f) (I : Inputs) (loc : LocatorTable) (d : Bool) (n : ℕ) :=
  rep w I loc ∧ w.store.Available d n ∧ linkedBalance w n≤creditLimit*(1+I.left.length+I.right.length)

theorem replenish (ok : rep old_ I loc) (ready : old_.store.Holds d before) :
    Supplied old_ I loc d before := by
  refine ⟨ok,ready.available,?_⟩
  obtain ⟨rfl,rep_,_⟩ := ok
  have init := Model.Valid.linked_funds rep_ ready.2 125
  have upper := init.trans (Nat.mul_le_mul_left (linkedEndowment 125)
    (show (f.pad old_.inputs).left.length+(f.pad old_.inputs).right.length≤
      1+(f.pad old_.inputs).left.length+(f.pad old_.inputs).right.length by omega))
  exact (upper.trans (lift_bound f old_.inputs _)).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ linkedStartRate))

private theorem initialSpace {r t p a n k u : ℕ} (bill : k+a≤u*n) (peak : p≤t*n) (space : r=2556*n) :
    p+r+16*k≤(t+2556+16*u)*n := by
  rw [Nat.add_mul (t+2556),Nat.add_mul t,Nat.mul_assoc 16]
  omega

theorem provisioned (h : f.Suitable R) (ok : Domain R I) :
    ∃r k after loc, Loaded f I r k after ∧ (∀d,Supplied r.state I loc d after) ∧
      r.output=I.visible.map loc.locate ∧
      k+linkedBalance r.state after ≤ linkedStartRate*(1+I.left.length+I.right.length) ∧
      r.peak+capacity I+16*k≤setupPeak*(1+I.left.length+I.right.length) := by
  obtain ⟨r,k,n,loc,exec,rep_,ordered,paid,peak⟩ := linked_create h ok
  exact ⟨r,k,n,loc,exec,fun d => ⟨rep_,exec.available d,
    ((Nat.le_add_left _ k).trans paid).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩,
    ordered,paid,initialSpace paid peak rfl⟩

private theorem scratchSum {work a b x y i j l out v t u e : ℕ}
    (base : e≤t*(1+x+y+l)) (short : out ≤ i+j) (total : i+j≤x+y+l)
    (bill : work+a≤b+v*(1+l+out)) (cap : b≤u*(1+x+y)) :
    e+2556*(1+x+y)+2556*(1+i+j)+16*work≤(t+2*2556+16*(u+2*v))*(1+x+y+l) := by
  have first := cap.trans (Nat.mul_le_mul_left u (show 1+x+y≤1+x+y+l by omega))
  have second := Nat.mul_le_mul_left v (show 1+l+out≤2*(1+x+y+l) by omega)
  rw [Nat.mul_left_comm v] at second
  rw [Nat.add_mul (t+_),Nat.add_mul t,Nat.mul_assoc 16,Nat.add_mul u,Nat.mul_assoc 2 v]
  omega

theorem served (h : f.Suitable R) (ok : Supplied old_ I loc d before) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) :
    ∃r k after next,Linked old_ d (loc.locate p) L before r k after ∧
      Returned old_ I (J) loc L r next ∧ Supplied r.state (J) next d after ∧
      k+linkedBalance r.state after ≤ linkedBalance old_ before+6000*rate*(1+L.length+r.output.length) ∧
      r.peak+capacity I+capacity (J)+16*k≤replacePeak*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨r,k,n,next,exec,res,ready,paid⟩ := linked_replace h ok.1 old ok.2.1 legal new_
  have len : r.output.length≤(J).visible.length := by
    rw [res.ordered,List.length_map,Inputs.report]
    apply List.length_filter_le
  exact ⟨r,k,n,next,exec,res,replenish res.valid ready,paid,
    scratchSum res.peak (len.trans (Creation.visible_length _)) (result_count I d p L) paid ok.2.2⟩

end Bordered

end Direct
end DCH.Merger.Physical.PaperReplace
