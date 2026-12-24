module

public import DCH.Merger.Machine.ReplaceTableRead
public import DCH.Merger.SearchSpineLostRead

/-! Execute guard discovery using both maintained fields on the deleted vertex. -/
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



def SplicePost.DirectRead (post : SplicePost was t I d p L root l r A B es xs slots)
    (g : Links.Store) (ll rr : Links.Ref) (pins : Point → Links.Ref)
    (contacts : SourceFace.Slots) (regs : Spine.LostTables) : Prop :=
  t.reg 7=.ptr post.rawLeft.addr ∧ t.reg 8=.ptr post.rawRight.addr ∧
  t.reg 0=.ptr (post.loc p) ∧ read t.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr) ∧
  let run := post.guardsAt g pins contacts (regs.moving (p,false)) (regs.moving (p,true))
  run.ret=(some ll,some rr) ∧ run.time≤801

theorem SplicePost.TableRead.direct {book : StationStore} {port : Old → EndPort}
    {fields : Spine.EdgeFields} {regs : Spine.LostTables} {pins : Point → Links.Ref}
    (entry : post.TableRead whole nameAt guide g ll rr pins)
    (br : Bracketed post whole nameAt leftAnchor rightAnchor)
    (fr : FringeInput part rv post.view leftAnchor rightAnchor T)
    (legal : LegalReplace I d p L)
    (line : StationLine book nameAt port whole)
    (live : Spine.Resident g whole rv)
    (indexed : Spine.Indexed d g fields regs whole rv)
    (faces : Spine.Faces whole rv fields) :
    post.DirectRead g ll rr pins guide.contacts regs := by
  have shown : post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset,side_union,post.old]
      using mem_upperChain.mp legal.exposed
  have low : Slot false whole nameAt leftAnchor.1 (t.reg 50) := by
    rw [post.ports.2.2.2.2.1]
    exact br.slot false _ br.left
  have high : Slot true whole nameAt rightAnchor.1 (t.reg 51) := by
    rw [post.ports.2.2.2.2.2.1]
    exact br.slot true _ br.right
  have le := fr.edit.old_left_link fr.left
  have ge := fr.edit.old_right_link fr.right
  have span := span_between (endpoint_inner a) (endpoint_inner b)
    ⟨fr.low.1.trans le.2.2.1.le,ge.2.2.1.le.trans fr.high.2⟩
  have diff : post.view.old∉S :=
    fun m => Finset.disjoint_left.mp fr.oldDis m (upperVertices_subset _ ge.1)
  obtain ⟨inside,above⟩ := exposed_above fr.edit fr.left fr.right shown diff span fr.cuts
  have geo : Exchange.Geometry S V G K := ⟨fr.oldGP,fr.oldDis,fr.cuts,fr.rev⟩
  have first := indexed.lookup (right:=false) live geo faces le fr.low inside above fr.first low
  have last := indexed.lookup (right:=true) live geo faces ge fr.high inside above fr.last high
  rw [post.old] at first last
  obtain ⟨h₁,h₂,h₃,h₄,u,v,lu,rv,run⟩ := entry
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  rw [first.eq_of_line lu line,last.eq_of_line rv line]
  exact run

end DCH.Merger.Physical.PaperReplace
