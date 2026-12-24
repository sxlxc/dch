module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartSeeds

/-! Read one station seed. A selected vertex uses the guard word.
At an equality advance the crossing list and read the rank from its
fixed source edge. The caller pays for each such read. -/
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

variable {w : Stage I d}

open Stations Catalog
variable {src : List Physical.Cell} {U : Finset Point} {idx : Seeds} {sel : Point → ℕ}
  {z : Point} {x y : Physical.Cell}
variable {n : Names} {rs : List Catalog.Record} {ks : List SiteKey}


def step (idx : Seeds) (d : Bool) (p : EndPort) (rs : List Catalog.Record) :
    Option (Stations.Stamp × List Catalog.Record) := do
  match p.face with
  | .ptr i =>
    let r::rest := rs | none
    let j ← idx.source (r.event.edge (!d)).1.addr
    return (⟨i,⟨r.point,j,false⟩,p⟩,rest)
  | _ =>
    let v ← idx.guard p.guard
    return (⟨p.guard,v,p⟩,rs)

def Accompanies (src : List Physical.Cell) (U : Finset Point) (d : Bool)
    (rs : List Catalog.Record) :=
  ∀r∈rs,Matching.Across U r.point src (r.event.edge (!d))

def SelectedAt (U : Finset Point) (ks : List SiteKey) :=
  ∀q,Sum.inl q∈ks → q∈upperVertices U

theorem advance {k : SiteKey}
    (pts : src.map Physical.Cell.point=UpperChain U) (good : idx.Valid src U sel)
    (names : ∀q,n.owner (.inl q)=sel q) (known : SelectedAt U (k::ks))
    (al : rs.map Catalog.Record.point=(k::ks).filterMap crossingOf)
    (rows : Accompanies src U d rs) :
    ∃t rest,step idx d (n.dataFor k) rs=some (t,rest) ∧ Stations.Ready U n k t ∧
      rest.map Catalog.Record.point=ks.filterMap crossingOf ∧ Accompanies src U d rest := by
  cases k with
  | inl q =>
    obtain ⟨v,found,fit⟩ := good.chosen q (known q List.mem_cons_self)
    refine ⟨⟨n.owner (.inl q),v,_⟩,rs,?_,⟨rfl,rfl,fit⟩,al,rows⟩
    simp [step,Names.dataFor,names,found]
  | inr q =>
    change rs.map Catalog.Record.point=q::ks.filterMap crossingOf at al
    cases rs with
    | nil => cases al
    | cons r rs =>
      obtain ⟨eq,tail⟩ := List.cons.inj al
      subst q
      have hit := rows r List.mem_cons_self
      have edge := across_edge pts hit
      obtain ⟨i,h,lookup,pos⟩ := good.edge _ _ edge
      refine ⟨⟨(n.faces r.point).addr,⟨r.point,i,false⟩,_⟩,rs,?_,
        ⟨rfl,rfl,rfl,rfl,h,?_⟩,tail,fun e m => rows e (List.mem_cons_of_mem _ m)⟩
      · change idx.source (r.event.edge (!d)).1.addr=some i at lookup
        simp [step,Names.dataFor,lookup]
      · change (edgeAt _ i h).On r.point
        rw [pos]
        exact ⟨⟨hit.span.1.le,hit.span.2.le⟩,hit.height⟩

end Install

end Startup

end DCH.Merger.Physical.PaperReplace
