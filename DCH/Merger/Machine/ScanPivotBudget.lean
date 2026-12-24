module

public import DCH.Merger.Machine.ScanPivotStream
public import DCH.Merger.Machine.ScanRetainedBudget
import Mathlib.Tactic

/-! Phase I publishes its retained splitter tape on the same patch that Phase II repairs. Both executions consume the existing patch budget. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace

open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry phaseWork csp : ℕ}

theorem SplicePost.pivot_budget (post : SplicePost was t I d p L root l r A B es xs slots)
    (ex : exclusive I) (legal : LegalReplace I d p L)
    {arr : ColumnArray (UpperChain (discretize T G))} {back : ColumnArray (UpperChain T)} {limit}
    {leftAnchor rightAnchor : Point} (run : part.Taped post.view rv arr back nextTab leftAnchor rightAnchor csp limit)
    (paid : entry+limit≤whole.energy+rv.energy+7*(∑z∈S,(phase S V whole.selected z).credit csp)+
      (∑z∈V,(phase V S (rv.selections.image PointCertificate.origin) z).credit csp)+phaseFee csp L.length) :
    ∃(start stop : SiteEnd S T G) (forward : Sites table start stop) (reverse : Opposite (K:=K) nextTab forward.bands)
      (n phaseWork : ℕ) (patch : ArchivePatch part forward n),
      (∃stream : PhaseStream patch arr phaseWork,Pivot.Tape part.live stream.initial arr stream.raw stream.expenses patch.window.live.slots ∧
        stream.Second post.view rv back reverse) ∧
      patch.old.Reached leftAnchor rightAnchor ∧ (patch.old.low.point.1<leftAnchor.1 ∧ rightAnchor.1<patch.old.high.point.1) ∧
      PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv reverse entry phaseWork csp := by
  obtain ⟨start,stop,forward,reverse,n,phaseWork,patch,⟨stream,tape,second⟩,reached,bracket,budget⟩ :=
    post.taped_budget ex legal run paid
  exact ⟨start,stop,forward,reverse,n,phaseWork,patch,⟨stream,Pivot.tape_iff.mp tape,second⟩,
    reached,bracket,budget⟩

end DCH.Merger.Physical.PaperReplace
