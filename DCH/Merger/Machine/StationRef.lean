module

public import DCH.Merger.Machine.StationRanks
public import DCH.Merger.Machine.LostEqualityResolvePackets
import Mathlib.Tactic

/-! Build the station seed directly from a phase reference. A fresh equality follows its four support links, evaluates their intersection and saves the stationary edge pointer. -/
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

variable {n n' : Names} {pre tail : List SiteKey} {vs : List Stamp}

variable {xs : List Cell} {sel : Point → ℕ} {u w : Cell} {heap : Storage}
  {d : Bool} {src : Bool → List Cell} {proposal : Proposal} {pt : Point}

variable {idx : Seeds} {z : PhaseRef} {reply : Option Reply} {port : EndPort}

def Seeds.seed (idx : Seeds) (heap : Storage) (book : StationStore) (d : Bool) :
    PhaseRef → Option StationSeed
  | .known port =>
    match port.face with
    | .ptr i => (book i).map StationNode.seed
    | _ => idx.guard port.guard
  | .crossing x => do
    let a ← payloadAt heap x.a
    let b ← payloadAt heap x.b
    let c ← payloadAt heap x.c
    let f ← payloadAt heap x.d
    let edge ← idx.source (if d then x.a else x.c)
    return ⟨intersectionAt ⟨a,b,c,f⟩,edge,false⟩

theorem Seeds.Valid.fresh (valid : idx.Valid (src (!d)) S sel)
    (image : CrossingImage src proposal pt) (payload : ∀i,HasPayload heap (proposal.cells i)) :
    ∃v,idx.seed heap book d (.crossing (shells proposal))=some v ∧ Fits S v (.inr pt) := by
  obtain ⟨pair,col,height⟩ := image.side (!d)
  obtain ⟨i,h,read,pos⟩ := valid.edge _ _ pair
  have addr : idx.source (if d then proposal.a.addr else proposal.c.addr)=some i := by
    cases d <;> exact read
  have ha : payloadAt heap proposal.a.addr=some proposal.a.point := payload_at (payload 0)
  have hb : payloadAt heap proposal.b.addr=some proposal.b.point := payload_at (payload 1)
  have hc : payloadAt heap proposal.c.addr=some proposal.c.point := payload_at (payload 2)
  have hd : payloadAt heap proposal.d.addr=some proposal.d.point := payload_at (payload 3)
  have xy : intersectionAt ⟨proposal.a.point,proposal.b.point,proposal.c.point,proposal.d.point⟩=pt :=
    intersection_at image
  refine ⟨⟨pt,i,false⟩,?_,rfl,rfl,h,?_⟩
  · simp [seed,shells,ha,hb,hc,hd,addr,xy]
  · change (edgeAt _ i h).On pt
    rw [pos]
    exact ⟨⟨col.1.le,col.2.le⟩,height⟩

theorem from_book (row : Loaded S book n (.inr pt)) :
    ∃v,idx.seed heap book d (.known (n.dataFor (.inr pt)))=some v ∧ Fits S v (.inr pt) := by
  obtain ⟨found,read,hit,_⟩ := row
  change book (n.faces pt).addr=some found at read
  exact ⟨found.seed,by simp [Seeds.seed,Names.dataFor,read],hit⟩

end Stations

end DCH.Merger.Physical.PaperReplace
