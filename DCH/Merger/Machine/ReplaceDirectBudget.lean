module

public import DCH.Merger.Machine.ReplaceDirectReverse
public import DCH.Merger.SearchSpineBraced
public import DCH.Merger.Machine.ReplaceSlabRun
import Mathlib.Tactic

/-! An amortized bill for the direct publication path. Forty copies of the list credit cover all traversals of the retired and newly spliced intervals. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}


variable {start : ℕ} {priorRows : List SiteRow} {selected : Point→ℕ} {owners : Point→OwnerPair} {faces : Point→EndRow}
variable {tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch} {h : Storage}
local notation "traced_" => RecordTrace.Valid tr post v start priorRows selected owners faces room dir addr h
local notation "trOwners" => publishedPairs I owners (RecordTrace.items tr)
local notation "trFaces" => WindowPlan.nextFaces (RecordTrace.plan tr)
local notation "trPublic" => publicEvent trOwners
local notation "trGuards" => guardOf d selected trOwners


open ReversePatch
open Cslib.Algorithms.Lean

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {g : Links.Store} {ids : Spine.Markers}
  {view : SpliceView} {lo hi : Point}
local notation "inner_" => EqualityIndex.interior patch.window.live
local notation "replies_" => List.map (fun q => Binding.out (RecordTrace.items tr q)) inner_
local notation "inputs_" => List.map (fun q => shells (RecordTrace.edges tr q)) inner_

variable {route outer : Router} {src : SourceStream} {image : Point → Proposal}
  {res : CallResult (StreamState d)}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {work : ℕ}
local notation "guard_" => guardOf d selected owners
local notation "faces_" => endPort guard_ (publicEvent owners) faces
local notation "ref_" edges_:max => sourceRef guard_ (publicEvent owners) faces edges_
  (Prod.fst (SiteEnd.point (ArchivePatch.low patch))) (Prod.fst (SiteEnd.point (ArchivePatch.high patch)))
local notation "original" edges_:max st:max => packetStream (ref_ edges_) (PhaseStream.margins st) (PhaseStream.raw st)


open Reestablish
variable {fields : Spine.Leads} {marks : List MarkedVertex} {labels : List EdgeNames}
  {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
  {mov : EdgeTape (UpperChain (discretize ((I.replace d p L).side d).toFinset G)) EdgeLabels}
  {basis : ColumnArray (UpperChain (I.side (!d)).toFinset)}
  {valid : ∀x,basis.Valid x} {origins : Array ℕ}
local notation "ports_" => endPort (guardOf d selected owners) (publicEvent owners) faces
local notation "valid_" => GuardedArray arr (Prod.fst (SiteEnd.point c)) (Prod.fst (SiteEnd.point e))
local notation "start_" => Spine.address b.point c
local notation "stop_" => Spine.address b.point e
local notation "load_" => Spine.Leads.load fields g d origins start_ stop_ lo hi
local notation "geo_" => WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch

def directScale (scale : ℕ) := scale+900000

def directRate (csp scale : ℕ) := replacementConstant csp (directScale scale)+165000000

def directPotential (I : Inputs) (d : Bool) (u w : Finset Point) (x y csp scale credit : ℕ) :=
  dualPotential I d u w x y csp (directScale scale)+40*credit

theorem direct_charge {previous scale init effort read_ forward reverse time publish dispatch n
    m z length out prior after cost cost' x y retired fresh : ℕ}
    (paid : previous≤scale*(init+1+length))
    (readFee : read_≤452)
    (one : forward≤60*effort+init+9956)
    (written : n≤effort+168)
    (two : reverse+58*y≤466*effort+58*x+179*length+85710)
    (held : time+after≤prior+48*z+22368*effort+8592*length+4114144)
    (links : 5*retired+14*fresh≤time)
    (limit : cost'≤z)
    (work : dispatch≤publish+12*n+6000*cost'+190*retired+151*fresh+983)
    (extra : cost≤time) :
    previous+read_+forward+reverse+time+dispatch+cost+58*y+40*after≤
      publish+directScale scale*prefixVolume init effort m z length+
        58*x+40*prior+165000000*(1+length+out) := by
  have bound := paid.trans (Nat.mul_le_mul_left scale
    (show init+1+length≤prefixVolume init effort m z length from by unfold prefixVolume;omega))
  unfold directScale
  rw [Nat.add_mul]
  unfold prefixVolume at *
  omega

theorem direct_amortize {previous scale init effort read_ forward reverse time publish dispatch n
    m z length out prior after cost cost' x y retired fresh a b c e csp : ℕ}
    (paid : previous≤scale*(init+1+length))
    (readFee : read_≤452)
    (one : forward≤60*effort+init+9956)
    (written : n≤effort+168)
    (two : reverse+58*y≤466*effort+58*x+179*length+85710)
    (held : time+after≤prior+48*z+22368*effort+8592*length+4114144)
    (links : 5*retired+14*fresh≤time)
    (limit : cost'≤z)
    (work : dispatch≤publish+12*n+6000*cost'+190*retired+151*fresh+983)
    (extra : cost≤time)
    (charge : init+effort+207*m+213*z+214*b ≤
      214*a+214*(phaseFee csp length+6*((csp+3)*length))+26*207+170*213)
    (repair : publish+e≤c+repairConstant csp*(1+length+out)) :
    previous+read_+forward+reverse+time+dispatch+cost+(e+(directScale scale+1)*(214*b)+58*y+40*after)≤
      c+(directScale scale+1)*(214*a)+58*x+40*prior+directRate csp scale*(1+length+out) := by
  have bound := direct_charge (out:=out) (m:=m) paid readFee one written two held links limit work extra
  let prefix_ := directScale scale*prefixVolume init effort m z length
  have bridge : prefix_+publish+e≤prefix_+1+(headCost+finishCost m z)+c+repairConstant csp*(1+length+out) := by omega
  have settled := settle_publication charge (Nat.le_refl prefix_) bridge
  unfold directRate
  rw [Nat.add_mul _ 165000000]
  unfold prefix_ at settled
  omega

end DCH.Merger.Physical.PaperReplace
