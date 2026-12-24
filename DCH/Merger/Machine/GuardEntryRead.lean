module

public import DCH.Merger.Machine.GuardEntrySetup

/-! The guard choice from a contact or saved equality uses no other source positions. The register frames for both guard implementations have the same outputs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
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
local notation "clip_" => ClipEntry post v G ms labels finger
local notation "owns_" => ApplyShortcuts.Rep S V G ms
local notation "oldLabels_" => List.Forall₂ (NamesAt (cells d A B)) (UpperChain (discretize V G)) labels


open Stations ClipAccess Cslib.Algorithms.Lean
variable {guide : Guide} {ranges : List CutGuard} {mode : Option Guide}
local notation "bracket_" => Bracketed post whole nameAt leftAnchor rightAnchor

local notation "prepared_" => GuideReady (I:=I) (d:=d) guide whole nameAt (cells d A B) leftAnchor rightAnchor

def SplicePost.guardsFrom (post : SplicePost was t I d p L root l r A B es xs slots)
    (guide : Guide) : TimeM ℕ Mem := do
  TimeM.tick 12
  let ans ← guide.read post.rawLeft post.guards.old post.rawRight (t.reg 50) (t.reg 51)
  return (t.put 60 ans.1).put 61 ans.2

def SplicePost.GuardRun (post : SplicePost was t I d p L root l r A B es xs slots)
    (mode : Option Guide) (k : Mem) : Prop :=
  match mode with
  | none => withFingers.Runs t k 243 t.size
  | some guide =>
    let run := post.guardsFrom guide
    t.reg 7=.ptr post.rawLeft.addr ∧ t.reg 8=.ptr post.rawRight.addr ∧
      t.reg 0=.ptr (post.loc p) ∧ read t.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr) ∧
      k=run.ret ∧ run.time≤795

def GuardInput (was : Storage) (root l r : ℕ) (A B : List Cell) (es : List Item)
    (whole : Sites table a b) (nameAt : Old → ℕ) (lo hi : Point) (mode : Option Guide) : Prop :=
  match mode with
  | none => Nonempty (GuardThreads (I:=I) (d:=d) was root l r A B es whole nameAt)
  | some g => GuideReady (I:=I) (d:=d) g whole nameAt (cells d A B) lo hi

theorem GuideReady.choose (ready : prepared_) (br : bracket_)
    (legal : LegalReplace I d p L) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V))
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) :
    ∃(k : Mem) (i j : Old),Nonempty (whole.Local i j) ∧ post.GuardRun (some guide) k ∧ k.heap=t.heap ∧
      k.reg 60=.ptr (nameAt i) ∧ k.reg 61=.ptr (nameAt j) ∧
      Choice false whole.certs whole.equalities leftAnchor.1 post.view.old.1 i ∧
      Choice true whole.certs whole.equalities rightAnchor.1 post.view.old.1 j := by
  obtain ⟨tr,lp,rp,ml,mr⟩ := br.triple ready.points ready.regions
  obtain ⟨rs,idx⟩ := ready.range
  have shown : post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset,side_union,post.old]
      using mem_upperChain.mp legal.exposed
  have member := (post.valid.before.inputs post.view.old).mp (by simp [SpliceView.oldList])
  have different : post.view.old∉S := fun h => Finset.disjoint_left.mp dis h member
  have low : Slot false whole nameAt leftAnchor.1 (t.reg 50) := by
    rw [post.ports.2.2.2.2.1]
    exact br.slot false _ br.left
  have high : Slot true whole nameAt rightAnchor.1 (t.reg 51) := by
    rw [post.ports.2.2.2.2.2.1]
    exact br.slot true _ br.right
  subst leftAnchor rightAnchor
  obtain ⟨i,j,mem,first_,last_,hit⟩ := ready.valid.select tr idx ready.contact cuts
    (fun z m => (ready.regions z m).1) post.valid br.left br.right shown different br.bracket gp dis low high
  have cost := guide.read_cost post.rawLeft post.guards.old post.rawRight (t.reg 50) (t.reg 51)
  refine ⟨(post.guardsFrom guide).ret,i,j,mem,⟨lp,rp,post.retiring.1,post.retiring.2.1,rfl,?_⟩,rfl,?_,?_,first_,last_⟩
  · simp only [SplicePost.guardsFrom,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
    omega
  · simp [SplicePost.guardsFrom,hit,Store.put]
  · simp [SplicePost.guardsFrom,hit,Store.put]

end DCH.Merger.Physical.PaperReplace
