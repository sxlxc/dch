module

public import DCH.Merger.Machine.ReplaceMarkerStart
public import DCH.Merger.SearchSpineInstall

/-! Creation attaches both source edges to each crossing record while the two ordered streams are available. -/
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


namespace Startup.Catalog
open Links
variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {ss : Sites tab a b} {op : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) op ss.bands}
  {xs : Tape} {g : Links.Store} {j : Links.Ref}
  {h : Storage} {rs : List Record} {u : Source.Layout} {dir : ℕ}
  {addr : Tagged→ℕ} {fs : List (Point × ℕ)} {n : ℕ}


def recordEdges (d : Bool) : List Record → TimeM ℕ (List (ℕ × Spine.FaceData))
  | [] => do TimeM.tick 1; pure []
  | x::tail => do
    TimeM.tick 12
    let rest ← recordEdges d tail
    return (x.owner.publicId,x.frontier d,x.frontier (!d))::rest

def edgeRows (rs : List Record) (d : Bool) (z : Point) := (faceMap rs d z,faceMap rs (!d) z)

theorem Records.edge_rows (valid : Records u I addr rs) (d : Bool) :
    (recordEdges d rs).ret=Spine.dataRows (fun q => (ownerMap rs q).publicId)
      (edgeRows rs d) (rs.map Record.point) ∧ (recordEdges d rs).time=12*rs.length+1 := by
  suffices ∀xs : List Record,xs⊆rs →
      (recordEdges d xs).ret=Spine.dataRows (fun q => (ownerMap rs q).publicId)
        (edgeRows rs d) (xs.map Record.point) ∧ (recordEdges d xs).time=12*xs.length+1 from
    this _ (List.Subset.refl rs)
  intro l
  induction l with
  | nil => exact fun _ => ⟨rfl,rfl⟩
  | cons x xs ih =>
    intro sub
    have m := sub List.mem_cons_self
    obtain ⟨eq,cost⟩ := ih (fun _ at_ => sub (.tail _ at_))
    simp only [recordEdges,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.time_pure,
      TimeM.ret_pure,eq,cost,List.map_cons,List.length_cons,Spine.dataRows]
    unfold edgeRows
    rw [valid.pair m,valid.face m,valid.face m]
    exact ⟨rfl,by omega⟩

variable (d) in
theorem Records.contains (valid : Records u I addr rs) :
    Spine.ContainsEdges S V (rs.map Record.point) (edgeRows rs d) := by
  intro q m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  have side (i : Bool) : Spine.OnEdge (I.side i).toFinset x.point (faceMap rs i x.point) := by
    rw [valid.face mx]
    have hit := valid.across x mx i
    exact ⟨_,_,rfl,hit.adj,hit.span⟩
  exact ⟨side d,side (!d)⟩

theorem CopySpine.functional {ys : Tape} {m t : ℕ}
    (r : CopySpine g j xs m) (s : CopySpine g j ys t) : xs=ys := by
  induction r generalizing ys t with
  | stop => cases s; rfl
  | cell read_ _ ih =>
    cases s with
    | cell read' walk =>
      cases Option.some.inj (read_.symm.trans read')
      exact congrArg (_::·) (ih walk)

end Startup.Catalog

end DCH.Merger.Physical.PaperReplace
