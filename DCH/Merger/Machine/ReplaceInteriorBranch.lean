module

public import DCH.Merger.Machine.ReplaceBlankTrace

/-! Both outcomes of the clipped-edge test share a single time bound and potential. All results refer to the same execution. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs ClipAccess Stations
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi

variable {store : CutStore} {fixed tags : Point → EdgeNames} {idx : Seeds} {data : GuideFields}
  {img : SourceImage (I.replace d p L)}
local notation "before_" => IndexedArchive.Guarded (d:=d) (Slab.archive u edge) store s (Slab.start u)
  (Slab.selected u) tags fixed ports front (Slab.sta u) idx (Slab.book u) data
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "Home" edit:max => Housed img d (SourceFace.Blank.sites edit (Slab.whole u))
  (Slab.start u) (Slab.rows u) (Slab.selected u) (Slab.owners u) (Slab.faces u)

namespace Cabinet
variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}

def interiorConstant (csp : ℕ) := guardConstant csp+(blankRate csp+691)
def interiorPeak (csp : ℕ) := guardPeak csp+720

inductive Branch (I : Inputs) (d : Bool) (p : Point) (L : List Point) (handle : ℕ)
    (lo hi : Point) (reuse : Point → Option ℕ) (csp : ℕ) :
    {X : Finset Point} → Cabinet I d X → CallResult (Cabinet (I.replace d p L) d X) → Prop where
  | contact {X : Finset Point} {f : Cabinet I d X} {out : CallResult (Cabinet (I.replace d p L) d X)}
      (exec : Executes I d p L handle lo hi reuse csp f out) :
      Branch I d p L handle lo hi reuse csp f out
  | blank {f : Cabinet I d (I.side (!d)).toFinset} (t : BlankTrace f p L lo hi)
      (runs : t.Runs handle reuse) : Branch I d p L handle lo hi reuse csp f t.result

structure Finished (f : Cabinet I d X) (p : Point) (L : List Point) (csp : ℕ)
    (out : CallResult (Cabinet (J) d X)) : Prop where
  valid : out.state.Valid
  read : out.state.locators.Valid (J)
  report : out.output=(I.report (J)).map out.state.locateAt
  preserved : ∀q∈I.points,q∈(J).points → out.state.locateAt q=f.locateAt q
  work : out.time+out.state.phi csp≤f.phi csp+interiorConstant csp*(1+L.length+out.output.length)
  peak : out.peak≤f.image.heap.keys.card+interiorPeak csp*(1+I.left.length+I.right.length+L.length)
  volume : out.state.arc.volume≤12*((J).left.length+(J).right.length)

theorem Returned.finish {out : CallResult (Cabinet (I.replace d p L) d X)} (ret : Returned f p L csp out) :
    Finished f p L csp out :=
  ⟨ret.valid,ret.read,ret.report,ret.preserved,
    ret.work.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _),
    ret.peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _),ret.volume⟩

theorem Valid.volume (valid : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    f.arc.volume≤12*(I.left.length+I.right.length) := by
  have h := valid.source
  subst X
  obtain ⟨_,resident,_⟩ := valid.readable gp ex
  exact resident.memory gp ex

theorem blank_finished_cost {n m before after cost extra : ℕ}
    (paid : cost+after≤before+blankRate csp*(1+n+m)) (fees : extra≤33*n+691) :
    cost+extra+after≤before+interiorConstant csp*(1+n+m) := by
  unfold interiorConstant
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem blank_finished_peak {n a b space peak extra : ℕ}
    (bound : peak≤max (space+5*n+4) (space+5*n+4+4+(a+b+n)))
    (fees : extra≤33*n+691) :
    peak+extra≤space+interiorPeak csp*(1+a+b+n) := by
  unfold interiorPeak
  rw [Nat.add_mul]
  omega

end Cabinet

end DCH.Merger.Physical.PaperReplace
