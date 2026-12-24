module

public import DCH.Merger.SearchSpineInstallEdges
public import DCH.Merger.Machine.ReplaceMarkerRead

/-! Read the source-shell addresses already delivered by the scan.
A shell supplies the address of the vertex coordinate pair. -/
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

namespace CrossingFields

/-- Read the base pointer and both coordinate fields. -/
def fetch (heap : Storage) (i : ℕ) : TimeM ℕ (Option Cell) := do
  TimeM.tick 8
  let some (.ptr b) := read heap i 0 | return none
  let some (.scalar x) := read heap b 0 | return none
  let some (.scalar y) := read heap b 1 | return none
  return some ⟨i,b,x,y⟩

theorem fetched {heap : Storage} {x : Cell} (valid : HasPayload heap x) :
    (fetch heap x.addr).ret=some x ∧ (fetch heap x.addr).time=8 := by
  obtain ⟨one,r,h,a,b⟩ := valid
  have left : read heap x.base 0=some (.scalar x.point.1) := by simp [FingerTree.Code.read,h,a]
  have right : read heap x.base 1=some (.scalar x.point.2) := by simp [FingerTree.Code.read,h,b]
  simp only [fetch,one,left,right,TimeM.time_tick,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,
    TimeM.time_pure]
  exact ⟨trivial,rfl⟩

/-- The extra components of the older record interface are unused.
Only the two shell pointers of each input are stored here. -/
def facingRow (a b : Cell) : EndRow := ⟨0,0,some (a,b)⟩

def edges (side : Bool) (a b c e : Cell) : Spine.FaceData :=
  if side then (facingRow c e,facingRow a b) else (facingRow a b,facingRow c e)

def ofProposal (side : Bool) (p : Proposal) := edges side p.a p.b p.c p.d

def grab (heap : Storage) (side : Bool) (p : Shells) : TimeM ℕ (Option Spine.FaceData) := do
  let a ← fetch heap p.a
  let b ← fetch heap p.b
  let c ← fetch heap p.c
  let e ← fetch heap p.d
  TimeM.tick 10
  return do pure (edges side (← a) (← b) (← c) (← e))

theorem grabbed {heap : Storage} {p : Proposal} (valid : ∀i,HasPayload heap (p.cells i)) (d : Bool) :
    (grab heap d (shells p)).ret=some (ofProposal d p) ∧ (grab heap d (shells p)).time=42 := by
  have a := fetched (x:=p.a) (valid 0)
  have b := fetched (x:=p.b) (valid 1)
  have c := fetched (x:=p.c) (valid 2)
  have e := fetched (x:=p.d) (valid 3)
  simp only [grab,shells,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.ret_pure,TimeM.time_pure,
    a.1,b.1,c.1,e.1,a.2,b.2,c.2,e.2]
  exact ⟨rfl,rfl⟩

def copy (heap : Storage) (side : Bool) : List Shells → List EqualityIndex.Reply →
    TimeM ℕ (Option (List (ℕ × Spine.FaceData)))
  | [],[] => do TimeM.tick 2; pure (some [])
  | z::tail,r::later => do
    TimeM.tick 10
    let some data ← grab heap side z | return none
    let rows ← copy heap side tail later
    return rows.map ((r.1.publicId,data)::·)
  | _,_ => do TimeM.tick 2; pure none

theorem copied {heap : Storage} {image : Point → Proposal} {points : List Point}
    (answers : Point → EqualityIndex.Reply) (d : Bool)
    (valid : ∀q∈points,∀i,HasPayload heap ((image q).cells i)) :
    let rows := copy heap d (points.map (fun q => shells (image q))) (points.map answers)
    rows.ret=some (Spine.dataRows (fun q => (answers q).1.publicId)
      (fun q => ofProposal d (image q)) points) ∧ rows.time=52*points.length+2 := by
  induction points with
  | nil => exact ⟨rfl,rfl⟩
  | cons q tail ih =>
    have step := grabbed (valid q List.mem_cons_self) d
    obtain ⟨result,cost⟩ := ih (fun _ m => valid _ (.tail _ m))
    simp only [List.map_cons,copy,TimeM.time_bind,TimeM.time_tick,TimeM.ret_bind,TimeM.ret_pure,
      step.1,step.2,result,cost,TimeM.time_pure,List.length_cons,Option.map_some]
    exact ⟨rfl,by omega⟩

end CrossingFields

end DCH.Merger.Physical.PaperReplace
