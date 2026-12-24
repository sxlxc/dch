module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartStorage

/-! Match the event records that the machine actually allocated
to the crossings of the initial geometric certificate, in order. This
also verifies that every permissible site guard is registered. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Exchange Seeding Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

open Source Matching
namespace Archive
variable {legal : I.Legal} {u : Layout} {res : Source.Result} {v : Archive I d legal}

variable {addr : Tagged→ℕ} {ans : Catalog.Result} {startAt : ℕ} {tail : List SiteRow}
  {atlas : Atlas I u.source}

def reserveRows (v : Archive I d legal) (u : Layout) (res : Source.Result) :=
  Catalog.setup u d (v.bridges u res).ret.1 (v.bridges u res).ret.2

def tables (v : Archive I d legal) (u : Layout) (res : Source.Result) := (v.reserveRows u res).ret

theorem Built.anchor (z : v.Built u res addr) (gp : GeneralPosition I.points) (ex : exclusive I) :
    Catalog.Anchor u I (startDir res) addr (v.bridges u res).ret.1 :=
  ⟨z.installed.primary,z.installed.links,z.installed.endLink,legal,gp,ex⟩

theorem Built.allocate (z : v.Built u res addr) (gp : GeneralPosition I.points) (ex : exclusive I) :
    Catalog.SetUp u I d (startDir res) addr (v.bridges u res).ret.1 (v.bridges u res).ret.2
      (v.tables u res) ∧
    (v.reserveRows u res).time=89*(v.bridges u res).ret.2.length+15*(u.source (!d)).length+12 :=
  Catalog.assemble (z.anchor gp ex) z.installed.clear z.contacts d

theorem Valid.crossing (ok : v.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (e : v.plan.End) : finiteTag e.point∈finiteTags I := by
  have geometry := v.view.initial.geometry
  obtain ⟨one,two⟩ := ok.domain _ (ok.index.crossings e)
  refine Finset.mem_filter.mpr ⟨(finite_member legal gp ex d (z:=finiteTag e.point) rfl).mpr ?_,rfl⟩
  exact ⟨((upperHull_iff_graph_or_ray _).mp e.front).resolve_right (fun ray => ray.2.1 one),
    ((upperHull_iff_graph_or_ray _).mp ((front_unchanged geometry.front e.inner).mp e.facing)).resolve_right
      (fun ray => ray.2.1 two)⟩

theorem Built.cover (z : v.Built u res addr) (ok : v.Valid) (gp : GeneralPosition I.points)
    (ex : exclusive I) :
    Catalog.Covered I d (v.tables u res).crossings v.view.front := by
  refine ⟨rfl,?_,ok.crossing gp ex⟩
  have order := (z.allocate gp ex).1.order
  have query := congrArg (List.map Tagged.point) z.sequence
  rw [Catalog.requested_eq]
  rw [List.map_map,←order] at query
  simp only [queries,Archive.contacts,TimeM.ret_bind,TimeM.ret_pure,(projected _).1,List.map_map] at query
  exact query

end Archive

end Startup

end DCH.Merger.Physical.PaperReplace
