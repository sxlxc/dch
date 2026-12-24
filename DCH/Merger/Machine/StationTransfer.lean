module

public import DCH.Merger.GuardLandingSplit
public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationPinWrite
public import DCH.Merger.Machine.StationWindow
import Mathlib.Tactic

/-! Transfer an outgoing clipped pointer and a pair of exit fields when the station line is viewed under a different certificate. Keys alone identify the original site and its source column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

open Set
variable {pins : Point → ℕ} {ps : List Point} {rows : List MarkerRead.Row}

variable {ms : List StationMark} {cur : StationMark} {z : Point}

variable {f j' e : SiteEnd S V H} {prev : Sites tab f j'} {n' : Names}
  {old now : GuideFields}

structure SameMarks (n n' : Names) (prev : Sites tab f j') (site : Sites tab a b) : Prop where
  same : keys site=keys prev
  addr : ∀k∈keys prev,n'.id k=n.id k
  faces : ∀u∈f::prev.records,∀v∈a::site.records,ownerKey v=ownerKey u → exits v=exits u

theorem station_point {u : SiteEnd S V H} {v : SiteEnd S T G} (eq : ownerKey v=ownerKey u) :
    v.point=u.point := by
  cases u <;> cases v <;> simp [ownerKey,SiteEnd.point] at eq ⊢ <;> exact eq

theorem SameMarks.bounds (eq : SameMarks n n' prev site) :
    a.point=f.point ∧ b.point=j'.point := by
  have fst := congrArg List.head? eq.same
  have lst := congrArg List.getLast? eq.same
  change some (ownerKey a) = some (ownerKey f) at fst
  rw [key_last,key_last] at lst
  exact ⟨station_point (Option.some.inj fst),station_point (Option.some.inj lst)⟩

theorem SameMarks.lookup (eq : SameMarks n n' prev site) (u : SiteEnd S V H) (mem : u∈f::prev.records) :
    ∃v∈a::site.records,ownerKey v=ownerKey u ∧ n'.atSite v=n.atSite u := by
  have before : ownerKey u∈keys prev := List.mem_map_of_mem mem
  obtain ⟨v,m,h⟩ := List.mem_map.mp (eq.same.symm ▸ before : ownerKey u∈keys site)
  exact ⟨v,m,h,by unfold Names.atSite;rw [h,eq.addr _ before]⟩

theorem SameMarks.retrieve (eq : SameMarks n n' prev site) (v : End) (mem : v∈a::site.records) :
    ∃u∈f::prev.records,ownerKey v=ownerKey u ∧ n'.atSite v=n.atSite u := by
  have after : ownerKey v∈keys site := List.mem_map_of_mem mem
  rw [eq.same] at after
  obtain ⟨u,m,h⟩ := List.mem_map.mp after
  exact ⟨u,m,h.symm,by unfold Names.atSite;rw [h,eq.addr _ after]⟩

theorem SameMarks.pin (eq : SameMarks n n' prev site) (land : prev.Landing h e) :
    ∃v,site.Landing h v ∧ n'.atSite v=n.atSite e := by
  obtain ⟨v,m,same,addr⟩ := eq.lookup _ land.mem
  refine ⟨v,⟨m,by rw [station_point same];exact land.le,?_⟩,addr⟩
  intro z mz le
  obtain ⟨u,mu,hit,_⟩ := eq.retrieve z mz
  rw [station_point hit] at le ⊢
  rw [station_point same]
  exact land.last _ mu le

theorem SameMarks.labels (eq : SameMarks n n' prev site) (lab : data.Valid n prev) :
    data.Valid n' site := by
  intro z mz
  obtain ⟨u,mu,hit,addr⟩ := eq.retrieve z mz
  rw [addr,lab _ mu,eq.faces _ mu _ mz hit]

theorem SameMarks.line (eq : SameMarks n n prev site)
    (run : StationLine book n.atSite n.port site) : StationLine book n.atSite n.port prev := by
  rw [station_iff,←eq.same]
  exact (station_iff _).mp run

theorem SameMarks.reclip {E : Finset Point} (keep : Historical.Preserves S T H G E)
    {lo hi : SiteEnd S T H} (old : Sites tab lo hi) (site : Sites tab a b)
    (sub : old.markerSet⊆E) (same : keys site=keys old) : SameMarks n n old site := by
  refine ⟨same,fun _ _ => rfl,?_⟩
  intro u mu v _ eq
  have valid : u.marks⊆E := fun _ m =>
    sub (Finset.mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr mu,m⟩)
  have id_ : v=keep.site u valid :=
    SiteEnd.column_injective (congrArg Prod.fst ((station_point eq).trans (keep.point valid).symm))
  rw [id_,exits,keep.left,keep.right]
  rfl

end Stations

end DCH.Merger.Physical.PaperReplace
