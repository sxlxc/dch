module

public import DCH.Merger.Machine.ScanPivotAlternate
import Mathlib.Tactic

/-! The double construction reserves both search descriptors. The source heap and direct-merger potential are counted once. Selecting either input consumes at most seventeen additional steps. -/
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

open Startup.Source Startup.Install
open Startup.Catalog
variable {legal : I.Legal} {lay : Layout} {res : Startup.Source.Result}
  {arc : Startup.Archive I d legal} {addr : Tagged → ℕ}
  {cs : List Layout.Crossing} {rs : List Startup.Catalog.Record}
  {g : ReversePatch.Links.Store} {book : Spine.PinTables} {ids : Spine.Markers} {cache : Spine.Cache}
  {ticks : ℕ}
local notation "publicHeap_" => Prod.fst (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "crossed_" => Prod.snd (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "forward_" => Seeding.Prepared.front (Startup.Archive.view arc)
local notation "back_" => Seeding.Prepared.back (Startup.Archive.view arc)
local notation "size_" => I.left.length+I.right.length

open Exchange Seeding
variable {b : Builder I d} {ans : CallResult (Active I)}


open EqualityIndex.Pivot.Shared.Incremental


variable {z : Model I (!d) (I.side d).toFinset} {time f g : ℕ}

def pairRate (csp : ℕ) := assembleRate+2*1212123+linkedEndowment csp

def pairPeak := createPeak+284+16*(2*1212123)

structure PairBuild (b : Builder I d) (z : Model I (!d) (I.side d).toFinset)
    (time f g : ℕ) : Prop where
  run : b.Runs
  valid : b.Checked
  opposite : Model.Turn I d b.model z 16
  plans : ∃i j,b.model.BuildIndex i f ∧ z.BuildIndex j g ∧ time=b.time+i+j
  main : b.model.Indexed f
  other : z.Indexed g
  output : b.res.output=I.visible.map b.model.loc
  work : ∀csp,time+b.model.linkedPhi csp (f+g) ≤ pairRate csp*(1+I.left.length+I.right.length)
  resident : b.model.linkedSize+z.linkedSize≤284*(1+I.left.length+I.right.length)
  peak : b.result.peak+b.model.linkedSize+z.linkedSize+16*(time-b.time) ≤
    pairPeak*(1+I.left.length+I.right.length)

private theorem pairCosts {x t n i j h k u v : ℕ} (orig : x≤u*n)
    (left : i+h≤1212123*n) (right : j+k≤1212123*n) (cap : t+h≤v*n) :
    x+i+j+(t+(h+k)) ≤ (u+2*1212123+v)*n := by
  rw [Nat.add_mul (u+_),Nat.add_mul u]
  omega

private theorem pairScratch {x t p n i j h k u : ℕ} (orig : x≤u*n)
    (left : i+h≤1212123*n) (right : j+k≤1212123*n) (cap : t+p≤284*n) :
    x+t+p+16*(i+j) ≤ (u+284+16*(2*1212123))*n := by
  rw [Nat.add_mul (u+_),Nat.add_mul u]
  omega

theorem Builder.paired (exec : b.Runs) (ok : b.Checked) :
    ∃z time f g, PairBuild b z time f g := by
  obtain ⟨i,m,front,ready,base⟩ := Builder.index exec ok
  obtain ⟨z,j,n,turn,back,other,rev⟩ := Builder.alternate exec ok
  have size : b.model.linkedSize+z.linkedSize≤284*(1+I.left.length+I.right.length) := by
    have first := ok.valid.linked_size
    have second := (turn.correct ok.valid).1.linked_size
    omega
  refine ⟨z,b.time+i+j,m,n,exec,ok,turn,⟨i,j,front,back,rfl⟩,ready,other,ok.source.source.handles,?_,size,?_⟩
  · intro csp
    have cap := (ok.valid.linked_funds ready csp).trans (Nat.mul_le_mul_left (linkedEndowment csp)
      (show I.left.length+I.right.length≤1+I.left.length+I.right.length by omega))
    exact pairCosts ok.cost base rev cap
  · have bound := (Create.correct (.run b exec ok)).peak
    rw [Nat.add_assoc b.time,Nat.add_sub_cancel_left]
    exact pairScratch bound base rev size

variable (d) in
theorem create_pair (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) : ∃b : Builder I d,∃z time f g, PairBuild b z time f g := by
  obtain ⟨b,exec,checked⟩ := Builder.build d legal gp ex crossed
  exact ⟨b,Builder.paired exec checked⟩

end Direct
end DCH.Merger.Physical.PaperReplace
