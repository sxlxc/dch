module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartBudget

/-! From two source lists to a housed two-way certificate with
its marked physical directory, finite partners and reclaim index. The
execution and the representation are separate predicates on the same
returned heap. -/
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

open Source

structure Stage (I : Inputs) (d : Bool) where
  legal : I.Legal
  arc : Archive I d legal
  layout : Layout
  res : Source.Result
  addr : Tagged→ℕ
  final : Catalog.Result
  first : ℕ
  rows : List SiteRow
  atlas : Atlas I layout.source

namespace Stage
variable (w : Stage I d)

def tabs := w.arc.tables w.layout w.res
def records := w.tabs.crossings
def pairs := Catalog.ownerMap w.records
def faces := Catalog.faceMap w.records d
def selected := Catalog.selected w.tabs.fixed
def fieldsAt := w.tabs.fields
def heap := w.final.result.heap
def loc := w.layout.locateAt
def image := Catalog.packImage (I:=I) (d:=d) w.arc.view.front w.layout w.heap
  (Archive.startDir w.res) w.addr w.records w.atlas

def args := Catalog.commands d w.tabs.fixed w.records w.arc.view.front
def time := w.arc.duration w.layout w.res

structure Runs : Prop where
  source : Source.Executes I w.res
  geometric : w.arc.Runs
  physical : Catalog.Runs d w.tabs.heap w.args.ret w.arc.view.front.records.length w.final

structure Valid : Prop where
  initial : w.arc.Valid
  source : w.arc.Built w.layout w.res w.addr
  table : Catalog.Book w.layout I d (Archive.startDir w.res) w.addr w.tabs.heap w.records w.tabs.fixed
  covers : Catalog.Covered I d w.records w.arc.view.front
  result : Catalog.Returned (I:=I) (d:=d) w.arc.view.front w.layout (Archive.startDir w.res)
    w.addr w.tabs.heap w.records w.tabs.fixed w.final w.first w.rows w.atlas
  reclaim : Reclaim.Indexed I w.pairs w.faces w.fieldsAt
  space : w.heap.keys.card≤Reclaim.capacity I d w.rows.length
  paid : ∀csp,w.time+phi (I:=I) (d:=d) w.arc.view.front w.arc.view.back csp≤
    Archive.housingRate csp*(1+I.left.length+I.right.length)

variable {w}

theorem Valid.housed (ok : w.Valid) :
    Housed w.image d w.arc.view.front w.first w.rows w.selected w.pairs w.faces := ok.result.ready

theorem Valid.output (ok : w.Valid) : w.res.output=I.visible.map w.loc := ok.source.source.handles

variable (d) in
theorem create (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (crossed : Crossed S V) : ∃w : Stage I d,w.Runs ∧ w.Valid := by
  obtain ⟨v,u,res,addr,geo,code,initial,bridge,_⟩ := Archive.start d legal gp ex crossed
  obtain ⟨allocated,_⟩ := bridge.allocate gp ex
  have covers := bridge.cover initial gp ex
  obtain ⟨ans,first,tail,atlas,call,ready⟩ := allocated.store.finish covers initial.domain
    v.view.initial.geometry.front
  let w : Stage I d := ⟨legal,v,u,res,addr,ans,first,tail,atlas⟩
  exact ⟨w,⟨code,geo,call⟩,
    ⟨initial,bridge,allocated.store,covers,ready,allocated.indexed,bridge.capacity gp ex ready,
      bridge.duration initial gp ex⟩⟩

end Stage

end Startup

end DCH.Merger.Physical.PaperReplace
