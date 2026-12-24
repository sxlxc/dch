module

public import DCH.Merger.Machine.ReplaceDirectExecuteSide
public import DCH.Merger.Machine.ReplaceLostInstall
public import DCH.Merger.SearchSpineInstall

import Mathlib.Tactic

/-! Read the public crossing list directly into the edge and marker initializer. The three name fields are aliases of the public event, so no private owner or face records are allocated. -/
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
  {ticks cost : ℕ}
local notation "publicHeap_" => Prod.fst (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "crossed_" => Prod.snd (TimeM.ret (Startup.Archive.bridges arc lay res))
local notation "forward_" => Seeding.Prepared.front (Startup.Archive.view arc)
local notation "back_" => Seeding.Prepared.back (Startup.Archive.view arc)
local notation "size_" => I.left.length+I.right.length

def rowFor (c : Layout.Crossing) : Startup.Catalog.Record := ⟨c,c.id,c.id,c.id⟩

def crossingRows : List Layout.Crossing → TimeM ℕ (List Startup.Catalog.Record)
  | [] => do TimeM.tick 1; pure []
  | c::cs => do
    TimeM.tick 6
    let rest ← crossingRows cs
    pure (rowFor c::rest)

theorem crossing_rows (cs : List Layout.Crossing) :
    (crossingRows cs).ret=cs.map rowFor ∧ (crossingRows cs).time=6*cs.length+1 := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [crossingRows,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,TimeM.time_pure,
      List.length_cons,List.map_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

theorem records (ok : lay.Addresses I addr cs) :
    Startup.Catalog.Records lay I addr (crossingRows cs).ret ∧ cs.length=I.eventSet.card := by
  have tags : (crossingRows cs).ret.map Startup.Catalog.Record.tag=cs.map Layout.Crossing.tag := by
    rw [(crossing_rows _).1,List.map_map]
    rfl
  have event {r} (m : r∈(crossingRows cs).ret) : r.event∈cs := by
    rw [(crossing_rows _).1] at m
    obtain ⟨_,member,rfl⟩ := List.mem_map.mp m
    exact member
  refine ⟨⟨tags ▸ ok.all_,tags ▸ ok.once,?_,fun _ m => ok.stored _ (event m),
    fun _ m => ok.edges _ (event m)⟩,?_⟩
  · intro r m
    have yes : r.tag.tag=.finite := ok.finite _ (event m)
    unfold Startup.Catalog.Record.point
    cases e : r.tag with
    | mk v a => rw [e] at yes;exact congrArg (Tagged.mk v) yes
  · rw [←ok.all_,List.toFinset_card_of_nodup ok.once,List.length_map]

theorem cover (ok : arc.Valid) (built : arc.Built lay res addr)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    Startup.Catalog.Covered I d (crossingRows (crossed_)).ret arc.view.front := by
  refine ⟨rfl,?_,ok.crossing gp ex⟩
  have query := congrArg (List.map Tagged.point) built.sequence
  rw [Startup.Catalog.requested_eq,(crossing_rows _).1,List.map_map]
  rw [List.map_map] at query
  simp only [Startup.Archive.queries,Startup.Archive.contacts,TimeM.ret_bind,TimeM.ret_pure,
    (Startup.projected _).1,List.map_map] at query
  exact query

end Direct

end DCH.Merger.Physical.PaperReplace
