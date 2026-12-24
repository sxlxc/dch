module

public import DCH.Merger.Machine.ReplaceStartRead
public import DCH.Merger.SearchSpinePinNames

/-! Execute the start of the same Replace call with the station links
in the interleaved list. The old register assignment fixes both endpoints. -/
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


def SplicePost.guardsOn (post : SplicePost was t I d p L root l r A B es xs slots)
    (g : Links.Store) (pins : Point → Links.Ref) (contacts : SourceFace.Slots)
    (left right : Option Links.Ref) : TimeM ℕ (Option Links.Ref × Option Links.Ref) := do
  TimeM.tick 12
  Spine.readGuards g pins contacts post.rawLeft post.guards.old post.rawRight left right

def SplicePost.SpineReadAt (post : SplicePost was t I d p L root l r A B es xs slots)
    (whole : Sites table a b) (nameAt : Old → ℕ) (guide : Stations.Guide)
    (g : Links.Store) (ll rr : Links.Ref) (pins : Point → Links.Ref) : Prop :=
  t.reg 7=.ptr post.rawLeft.addr ∧ t.reg 8=.ptr post.rawRight.addr ∧
  t.reg 0=.ptr (post.loc p) ∧ read t.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr) ∧
  ∃left right,
    Spine.PinNames whole nameAt g guide pins ∧
    Spine.Register whole nameAt (t.reg 50) left ∧ Spine.Register whole nameAt (t.reg 51) right ∧
    let run := post.guardsOn g pins guide.contacts left right
    run.ret=(some ll,some rr) ∧ run.time≤795

def SplicePost.SpineRead (post : SplicePost was t I d p L root l r A B es xs slots)
    (whole : Sites table a b) (nameAt : Old → ℕ) (guide : Stations.Guide)
    (g : Links.Store) (ll rr : Links.Ref) : Prop :=
  ∃pins,post.SpineReadAt whole nameAt guide g ll rr pins

theorem StartRead.on_spine_at (start : StartRead post whole nameAt clip (some guide) k c e arr)
    (br : Bracketed post whole nameAt leftAnchor rightAnchor)
    (fr : FringeInput part rv post.view leftAnchor rightAnchor T)
    (legal : LegalReplace I d p L)
    (access : GuideReady (I:=I) (d:=d) guide whole nameAt (cells d A B) leftAnchor rightAnchor)
    (live : Spine.Resident g whole rv)
    (first : Spine.Alias whole nameAt g (k.reg 60) ll) (last : Spine.Alias whole nameAt g (k.reg 61) rr)
    {pins : Point → Links.Ref} (match_ : Spine.PinNames whole nameAt g guide pins) :
    post.SpineReadAt whole nameAt guide g ll rr pins := by
  obtain ⟨tr,_,_,ml,mr⟩ := br.triple access.points access.regions
  obtain ⟨rs,idx⟩ := access.range
  have shown : post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset,side_union,post.old]
      using mem_upperChain.mp legal.exposed
  have low : Slot false whole nameAt leftAnchor.1 (t.reg 50) := by
    rw [post.ports.2.2.2.2.1]
    exact br.slot false _ br.left
  have high : Slot true whole nameAt rightAnchor.1 (t.reg 51) := by
    rw [post.ports.2.2.2.2.2.1]
    exact br.slot true _ br.right
  obtain ⟨lp,rp,old,follow,exec,_⟩ := start.executes
  obtain ⟨left,reg₁⟩ := Spine.of_slot fr.first low
  obtain ⟨right,reg₂⟩ := Spine.of_slot fr.last high
  refine ⟨lp,rp,old,follow,left,right,match_,reg₁,reg₂,?_⟩
  have eq₁ := first.unambiguous (Spine.address b.point c)
    ⟨c,(whole.index _).mp fr.first.record,start.first,rfl⟩
  have eq₂ := last.unambiguous (Spine.address b.point e)
    ⟨e,(whole.index _).mp fr.last.record,start.last,rfl⟩
  have hit : (guide.read post.rawLeft post.guards.old post.rawRight (t.reg 50) (t.reg 51)).ret=
      (.ptr (nameAt c),.ptr (nameAt e)) := by
    have one := start.first
    have two := start.last
    rw [exec] at one two
    simp only [SplicePost.guardsFrom,TimeM.ret_bind,TimeM.ret_pure,Store.put] at one two
    exact Prod.ext one two
  subst leftAnchor rightAnchor
  have run := Spine.read_match live access.valid (match_.pinned access.valid) tr idx access.contact
    (fun z m => (access.regions z m).1) fr shown low high reg₁ reg₂ hit
  have fee := Spine.readGuards_cost (g:=g) (pins:=pins) (contacts:=guide.contacts)
    (a₀:=post.rawLeft) (a₁:=post.guards.old) (a₂:=post.rawRight) (left:=left) (right:=right)
  constructor
  · rw [eq₁,eq₂]
    exact run
  · simp only [SplicePost.guardsOn,TimeM.time_bind,TimeM.time_tick]
    omega

theorem StartRead.on_spine (start : StartRead post whole nameAt clip (some guide) k c e arr)
    (br : Bracketed post whole nameAt leftAnchor rightAnchor)
    (fr : FringeInput part rv post.view leftAnchor rightAnchor T)
    (legal : LegalReplace I d p L)
    (access : GuideReady (I:=I) (d:=d) guide whole nameAt (cells d A B) leftAnchor rightAnchor)
    (live : Spine.Resident g whole rv)
    (first : Spine.Alias whole nameAt g (k.reg 60) ll) (last : Spine.Alias whole nameAt g (k.reg 61) rr) :
    post.SpineRead whole nameAt guide g ll rr := by
  obtain ⟨pins,match_⟩ := Spine.pin_names live access.valid
  exact ⟨pins,start.on_spine_at br fr legal access live first last match_⟩

end DCH.Merger.Physical.PaperReplace
