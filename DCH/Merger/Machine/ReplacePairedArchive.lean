module

public import DCH.Merger.ReverseJobCrossings
public import DCH.Merger.CreateRetainReverse

public import DCH.Merger.Machine.ReplaceReverseBudget

/-! The represented pair of archives shares the same public source image and both lists of shortcut extents, with all marker spacing and crossing lookups. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

variable {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y} {K : Finset Shortcut}
  {t : CandidateTable (I.side d).toFinset} {selected : Point → ℕ} {start : ℕ}

noncomputable def IndexedArchive.paired (I : Inputs) (d : Bool) (a : IndexedArchive table other K) (csp : ℕ) :=
  pairedPotential I d a.forward.selected (a.reverse.selections.image PointCertificate.origin)
    a.forward.energy a.reverse.energy csp

structure IndexedArchive.PairedRep (a : IndexedArchive table t K) (store : CutStore) (s : SourceImage I)
    (start : ℕ) (selected : Point→ℕ) : Prop where
  main : a.Rep (d:=d) s start selected
  back : store.Rep X K
  localCut : ∀k∈K,k.Local (upperClosure (I.side d).toFinset) (upperClosure X)
  reverse : SpliceView.SpacedOn X K (fields a.reverse.selections a.reverse.crossings)
    (reverseZone X (I.side d).toFinset a.G)
  crossings : ∀e : EdgeEquality X (I.side d).toFinset a.G,e.point.1∈Set.Icc a.low.point.1 a.high.point.1
  accounted : ∀z∈fields a.reverse.selections a.reverse.crossings,
    z∈MarkerGap.selectedMarkers a.reverse.selections ∨ ∃e : EdgeEquality X (I.side d).toFinset a.G,e.point=z

theorem Slab.Resident.paired (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (inc : Incidences u.ranges edge) (stored : store.Linked s d u.K fixed) :
    (u.archive edge).PairedRep (d:=d) store s u.start u.selected :=
  ⟨resident.indexed placement inc,stored.1,resident.spacing.reverseCuts,resident.spacing.reverse,
    resident.spacing.crossings,resident.spacing.accounted⟩

noncomputable def IndexedArchive.withBack (a : IndexedArchive table other K)
    (now : Opposite (K:=N) other a.forward.bands) : IndexedArchive table other N :=
  ⟨a.G,a.low,a.high,a.forward,now,a.ranges,a.edge,a.rows,a.owners,a.faces⟩

theorem IndexedArchive.withBack_rep {a : IndexedArchive table t K}
    (front : a.Rep (d:=d) s start selected) (now : Opposite (K:=N) t a.forward.bands)
    (gp : GeneralPosition (X∪(I.side d).toFinset : Finset Point)) (dis : Disjoint X (I.side d).toFinset)
    (back : store.Rep X N) (active : ∀k∈N,k.Local (upperClosure (I.side d).toFinset) (upperClosure X))
    (spacing : SpliceView.SpacedOn X N (fields now.selections now.crossings) (reverseZone X (I.side d).toFinset a.G))
    (cross : ∀e : EdgeEquality X (I.side d).toFinset a.G,e.point.1∈Set.Icc a.low.point.1 a.high.point.1) :
    (a.withBack now).PairedRep (d:=d) store s start selected := by
  refine ⟨⟨front.housed,front.active,front.apart,front.index,front.links,front.spaced⟩,back,active,spacing,cross,?_⟩
  exact a.forward.reverse_markers now (RoofSite.on_domains gp dis front.housed.cuts front.housed.inner)
    front.housed.cuts active (fun x m => (front.housed.inner x m).1)

end DCH.Merger.Physical.PaperReplace
