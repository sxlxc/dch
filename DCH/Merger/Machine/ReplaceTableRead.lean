module

public import DCH.Merger.Machine.ReplaceSpineEntry
public import DCH.Merger.SearchSpineContact

/-! Entry on the attachment fields maintained by the last repair.
The ghost name correspondence is used only for refinement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open ReversePatch Cslib.Algorithms.Lean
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
  {whole : Sites table a b}
  {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
variable {ms : List MarkedVertex} {labels : List EdgeNames}
  {finger : Reestablish.Cursor (UpperChain (discretize (I.side d).toFinset G)) post.view.old.1}
  {nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)}
  {leftAnchor rightAnchor : Point} {csp : ℕ}

variable {guide : Stations.Guide} {g : Links.Store} {ll rr : Links.Ref} {k : Mem}
  {part : whole.Local c e} {clip : ClipEntry post v G ms labels finger}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}


def SplicePost.guardsAt (post : SplicePost was t I d p L root l r A B es xs slots)
    (g : Links.Store) (pins : Point → Links.Ref) (contacts : SourceFace.Slots)
    (left right : Option Links.Ref) : TimeM ℕ (Option Links.Ref × Option Links.Ref) := do
  TimeM.tick 12
  Spine.fromPins g pins contacts post.rawLeft post.guards.old post.rawRight left right

def SplicePost.TableRead (post : SplicePost was t I d p L root l r A B es xs slots)
    (whole : Sites table a b) (nameAt : Old → ℕ) (guide : Stations.Guide)
    (g : Links.Store) (ll rr : Links.Ref) (pins : Point → Links.Ref) : Prop :=
  t.reg 7=.ptr post.rawLeft.addr ∧ t.reg 8=.ptr post.rawRight.addr ∧
  t.reg 0=.ptr (post.loc p) ∧ read t.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr) ∧
  ∃left right,
    Spine.Register whole nameAt (t.reg 50) left ∧ Spine.Register whole nameAt (t.reg 51) right ∧
    let run := post.guardsAt g pins guide.contacts left right
    run.ret=(some ll,some rr) ∧ run.time≤801

theorem StartRead.on_tables (start : StartRead post whole nameAt clip (some guide) k c e arr)
    (br : Bracketed post whole nameAt leftAnchor rightAnchor)
    (fr : FringeInput part rv post.view leftAnchor rightAnchor T)
    (legal : LegalReplace I d p L)
    (access : GuideReady (I:=I) (d:=d) guide whole nameAt (cells d A B) leftAnchor rightAnchor)
    (live : Spine.Resident g whole rv)
    (first : Spine.Alias whole nameAt g (k.reg 60) ll) (last : Spine.Alias whole nameAt g (k.reg 61) rr)
    {book : Spine.PinTables} (anch : Spine.Anchored whole rv book) :
    post.TableRead whole nameAt guide g ll rr book.front := by
  have pinned := anch.front.placed.pinned live
  obtain ⟨a₀,a₁,a₂,follow,left,right,_,reg₁,reg₂,hit,_⟩ :=
    start.on_spine_at br fr legal access live first last (pinned.names live access.valid)
  obtain ⟨same,time⟩ := Spine.fromPins_eq (g:=g) (pins:=book.front) (contacts:=guide.contacts)
    (a₀:=post.rawLeft) (a₁:=post.guards.old) (a₂:=post.rawRight) (left:=left) (right:=right)
  refine ⟨a₀,a₁,a₂,follow,left,right,reg₁,reg₂,same.trans hit,?_⟩
  simp only [SplicePost.guardsAt,TimeM.time_bind,TimeM.time_tick]
  omega

end DCH.Merger.Physical.PaperReplace
