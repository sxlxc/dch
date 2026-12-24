module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartLabels

/-! One direction of the creation program, including source and
clipped edge labels. The projections are fields of rows already charged
by the two calls to labelView. -/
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

open CreateShortcuts ClipAccess
namespace Install
variable {A B : List Point} {ha : A=UpperChain A.toFinset} {b : Directional A B ha}
  {xs : List Physical.Cell}

structure Access (B : List Point) where
  store : CutStore
  labels : Point → EdgeNames
  ports : SourceFace.Slots
  tape : EdgeTape (UpperChain B.toFinset) EdgeLabels

def clipped (b : Directional A B ha) := (applyVertexCuts b.out.cuts B).1

namespace Access

variable {h : Storage} {root : ℕ} {v : Access B}

def markers (b : Directional A B ha) (h : Storage) (root : ℕ) (xs : List Physical.Cell) :=
  labelPorts h root xs (clipped b)

def work (b : Directional A B ha) (h : Storage) (root : ℕ) (xs : List Physical.Cell) :=
  (guards b.out.cuts).time+(markers b h root xs).time+(labelView xs B).time

structure Runs (v : Access B) (b : Directional A B ha) (h : Storage) (root : ℕ)
    (xs : List Physical.Cell) : Prop where
  store : v.store=(guards b.out.cuts).ret
  labels : (clipped b).map v.labels=(markers b h root xs).ret.names
  ports : v.ports=(markers b h root xs).ret.slots
  tape : ∃len,v.tape=edgeView (UpperChain B.toFinset) (labelView xs B).ret len

structure Valid (v : Access B) (b : Directional A B ha) (xs : List Physical.Cell) : Prop where
  guard : v.store.Rep B.toFinset b.out.cuts.toFinset
  fields : ∀p∈UpperChain (discretize B.toFinset b.out.cuts.toFinset),NamesAt xs p (v.labels p)
  index : PortIndex xs B.toFinset b.out.cuts.toFinset v.ports
  origin : OriginTape xs v.tape

theorem create (run : b.Runs) (ok : b.Correct) (hb : B=UpperChain B.toFinset)
    (path : Thread h root xs) (points : xs.map Physical.Cell.point=B) :
    (∃v : Access B,v.Runs b h root xs ∧ v.Valid b xs) ∧ work b h root xs≤187*B.length+6 := by
  have pts := points.trans hb
  have size : xs.length=B.length := by rw [←List.length_map (f:=Physical.Cell.point),points]
  obtain ⟨⟨get,tags⟩,ports,bill⟩ := marked path pts ok.clipped
  obtain ⟨guard,cost⟩ := guard_setup run ok hb
  obtain ⟨orig,t⟩ := labelView_exact xs B (source_order pts) (hb.symm ▸ upperChain_increasing _)
  have named : List.Forall₂ (NamesAt xs) (UpperChain B.toFinset) (labelView xs B).ret := by
    rw [←hb]
    exact orig
  let v : Access B := ⟨(guards b.out.cuts).ret,get,(markers b h root xs).ret.slots,
    edgeView _ _ named.length_eq⟩
  have matched := tags.matchesAt
  rw [ok.clipped] at matched
  refine ⟨⟨v,⟨rfl,tags.fields,rfl,named.length_eq,rfl⟩,guard,matched,ports,edgeView_source named⟩,?_⟩
  unfold work markers clipped
  have cut := clip_size run hb
  omega

end Access

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
