module

public import DCH.Merger.Machine.ReplaceCabinet

/-! Public locators use one handle and one coordinate record. The source directory retains the same addresses for any points that survive. -/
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

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

variable {front : SourceFace.Slots} {call : TimeM ℕ StationStore}

open Set
variable {old now : GuideFields} {stamp : TimeM ℕ GuideFields} {cached : Stations.Guide}
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (ExecutionBundle.slice r)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (ExecutionBundle.slice r)))

variable {newFront newPorts : SourceFace.Slots}

namespace Cabinet
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}

def readAt (f : Cabinet I d X) (loc : ℕ) : Option Point := do
  let handle ← f.image.heap.lookup loc
  let .ptr i := handle 0 | none
  let row ← f.image.heap.lookup i
  let .scalar a := row 0 | none
  let .scalar b := row 1 | none
  pure (a,b)

def locators (f : Cabinet I d X) : LocatorTable := ⟨f.locateAt,f.readAt⟩

theorem Valid.read (ok : f.Valid) (p : Point) (mem : p∈I.points) :
    f.readAt (f.locateAt p)=some p := by
  obtain ⟨regs,state⟩ := ok.shelled.stationed.ported.tapes.base.main.housed.links.ready
  have owns : ∃g,p∈I.side g := by
    rcases Finset.mem_union.mp mem with m|m
    · exact ⟨false,List.mem_toFinset.mp m⟩
    · exact ⟨true,List.mem_toFinset.mp m⟩
  obtain ⟨g,hp⟩ := owns
  obtain ⟨q,hq,rfl⟩ := state.find hp
  obtain ⟨e,he,_,pt,id⟩ := state.members hq
  obtain ⟨base,hand⟩ := (state.refs e he).1
  obtain ⟨side,c,member,b⟩ := hand.owned
  obtain ⟨qpt,_,row,lk,x,y⟩ := hand.rows side c member
  obtain ⟨handle,fetch_,word_⟩ := fetch hand.primary
  have hx : c.point=q.point := qpt.trans pt.symm
  change f.image.heap.lookup e.addr=some handle at fetch_
  change f.image.heap.lookup c.base=some row at lk
  unfold locateAt readAt
  rw [id,fetch_]
  change (match handle 0 with
    | .ptr i => do
      let row ← f.image.heap.lookup i
      let .scalar a := row 0 | none
      let .scalar b := row 1 | none
      pure (a,b)
    | _ => none)=some q.point
  rw [word_,←b]
  simp only [lk]
  change (match row 0 with
    | .scalar a => (match row 1 with | .scalar b => some (a,b) | _ => none)
    | _ => none)=some q.point
  rw [x,y]
  exact congrArg some hx

theorem Valid.valid_locators (ok : f.Valid) : f.locators.Valid I :=
  fun q mem => ok.read q (upperVertices_subset _ (mem_upperChain.mp mem))

end Cabinet

end DCH.Merger.Physical.PaperReplace
