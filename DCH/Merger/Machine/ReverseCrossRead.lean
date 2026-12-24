module

public import DCH.Merger.ReverseInterval
public import DCH.Merger.SourceFaceCursor

public import DCH.Merger.Machine.ReversePacketRun
public import DCH.Merger.Machine.ScanSourcePair
public import DCH.Merger.Machine.LostEqualityRequests

/-! Read a reverse endpoint from the forward packet. At an exterior
endpoint follow the old face. At a crossing load the four source shells
and use the stationary left shell's clipped incidence. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean Reestablish Overlay OracleArray TreeSplitter
open scoped Classical

variable {S T V : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd S T G
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K
local notation "rows_" => HeldSegment S K tab
variable {encode : SiteEnd S T G → PhaseRef} {raw bands : List (SiteBand S T G)}
local notation "enc" => packetBand encode

open CertificateDifference RepairBatch
variable {h : Storage} {src : Bool→List Physical.Cell} {p : Proposal} {d : Bool} {q : Point}

abbrev Incident := List Point × List Point

/-- Fields on the directional face and on each stationary left shell. -/
structure ReverseFingers where
  saved : ℕ → Option CrossFinger
  edge : ℕ → Option Incident

def payloadAt (h : Storage) (i : ℕ) : Option Point := do
  let .ptr base ← read h i 0 | none
  let some row := h.lookup base | none
  let .scalar x := row 0 | none
  let .scalar y := row 1 | none
  return (x,y)

theorem payload_at {x : Physical.Cell} (ok : HasPayload h x) : payloadAt h x.addr=some x.point := by
  obtain ⟨read_,row,data,a,b⟩ := ok
  simp [payloadAt,read_,data,a,b]

def intersectionAt (e : EdgePair) : Point :=
  let x := e.num/e.denom
  (x,edgeHeight e.a e.b x)

theorem intersection_at (ok : CrossingImage src p q) : intersectionAt p.edges=q := by
  obtain ⟨pos,eq⟩ := p.edges.homogeneous ok.hit
  have col : p.edges.num/p.edges.denom=q.1 := (div_eq_iff pos.ne').mpr eq
  exact Prod.ext col (by simp only [intersectionAt,col];exact ok.height.symm)

def ReverseFingers.resolve (aux : ReverseFingers) (h : Storage) (d : Bool) (x : Shells) :
    Option CrossFinger := do
  let a ← payloadAt h x.a
  let b ← payloadAt h x.b
  let c ← payloadAt h x.c
  let e ← payloadAt h x.d
  let prev ← aux.edge (if d then x.a else x.c)
  let q := intersectionAt ⟨a,b,c,e⟩
  let at_ := SourceFace.focus q.1 prev
  return ⟨q,at_.1,at_.2⟩

/-- Eight units for the old face. The crossing case pays for four
payload lookups (32), determinant evaluation and interpolation (72),
the incident pointer and one neighbor test and shift (24).
Arithmetic is the paper's constant degree geometry. -/
def ReverseFingers.reader (aux : ReverseFingers) (h : Storage) (d : Bool) : ReadCross
  | .known z => do
    TimeM.tick 8
    let .ptr j := z.face | return none
    pure (aux.saved j)
  | .crossing x => do
    TimeM.tick 128
    pure (aux.resolve h d x)

variable {aux : ReverseFingers} {L : List Point}

theorem ReverseFingers.from_edge (ok : CrossingImage src p q)
    (owned : ∀i,HasPayload h (p.cells i)) (cur : Cursor L q.1)
    (slot : ∃pair,aux.edge (SupportSeek.low p (!d)).addr=some pair ∧
      SourceFace.focus q.1 pair=(cur.before,cur.after)) :
    (aux.reader h d).Supplies L (.crossing (shells p)) q := by
  obtain ⟨pair,slot,aligned⟩ := slot
  have edge : aux.edge (if d then p.a.addr else p.c.addr)=some pair := by
    cases d <;> exact slot
  have ha : payloadAt h p.a.addr=some p.a.point := payload_at (owned 0)
  have hb : payloadAt h p.b.addr=some p.b.point := payload_at (owned 1)
  have hc : payloadAt h p.c.addr=some p.c.point := payload_at (owned 2)
  have hd : payloadAt h p.d.addr=some p.d.point := payload_at (owned 3)
  have xy : intersectionAt ⟨p.a.point,p.b.point,p.c.point,p.d.point⟩=q := intersection_at ok
  refine ⟨⟨⟨q,cur.before,cur.after⟩,?_,cur,rfl,rfl,rfl⟩,le_rfl⟩
  change aux.resolve h d (shells p)=_
  simp [resolve,shells,ha,hb,hc,hd,edge,xy,aligned]

theorem ReverseFingers.from_face {port : EndPort} {j : ℕ} (face : port.face=.ptr j)
    (stored : ∃z,aux.saved j=some z ∧ ∃cur : Cursor L q.1,z.Provides q cur) :
    (aux.reader h d).Supplies L (.known port) q := by
  simpa [ReadCross.Supplies,reader,face,TimeM.ret_bind,TimeM.time_bind] using stored

end DCH.Merger.Physical.PaperReplace.EqualityIndex
