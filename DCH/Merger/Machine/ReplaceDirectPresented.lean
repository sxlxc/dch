module

public import DCH.Merger.Machine.ReplaceDirectRooms

import Mathlib.Tactic

/-! Inputs for a direct replacement. The guide certifies the clipped contacts. The execution reads the shared fields at the two guard pointers. -/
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


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

structure StorageView where
  links : Links.Store
  pins : Spine.PinTables
  markers : Spine.Markers
  cache : Spine.Cache
  leads : Spine.Leads

structure Presented (s : SourceImage I) (u : Slab I d) (cells_ : StorageView) (guide : Stations.Guide) : Prop where
  bridge : s.links
  eqs : s.cache
  marks : ApplyShortcuts.AddressIndex S V u.G u.marks u.ranges u.get
  pivots : MarkTable (cells d s.A s.B) u.marks u.markAt
  labels : List.Forall₂ (NamesAt (cells d s.A s.B)) (UpperChain (discretize V u.G)) u.labels
  ready : Exchange.Ready u.whole u.rev
  contacts : guide.Valid u.whole (cells d s.A s.B) u.nameAt
  live : Spine.Resident cells_.links u.whole u.rev
  pins : Spine.Anchored u.whole u.rev cells_.pins
  seen : Spine.Labelled u.whole cells_.markers (publicAt s.addr)
  indexed : Spine.Cached d cells_.links cells_.cache u.whole u.rev
  lead : cells_.leads.Valid u.whole (endPort (guardOf d u.selected u.owners) (publicEvent u.owners) u.faces)
  fixed : u.ids=(UpperChain S).toArray.map u.selected
  fingers : ReverseFingers.Valid u.aux (cells (!d) s.A s.B) u.faces S V u.G u.K
  tape : OriginTape (cells (!d) s.A s.B) u.sta

variable {cells_ : StorageView} {guide : Stations.Guide}
local notation "rep_" => Presented s u cells_ guide
local notation "hit_" => InteriorEdit I d p lo hi (Slab.G u) (Slab.low u) (Slab.high u)
local notation "contact_" => SourceFace.Covered V (Slab.G u) (Prod.fst lo) (Prod.fst hi)

theorem Presented.spacing (rep : rep_) : SlabIndex (I:=I) (d:=d) u.whole u.rev :=
  ⟨rep.ready.geometry.back,rep.ready.forward,rep.ready.reverse,rep.ready.covers,rep.ready.markers⟩

theorem Presented.access (rep : rep_) (touched : contact_) :
    GuideReady (I:=I) (d:=d) guide u.whole u.nameAt (cells d s.A s.B) lo hi :=
  ⟨rep.contacts,SourceImage.points rep.bridge d,rep.ready.domain,⟨_,rep.marks.extents⟩,touched⟩

structure Open (x : Opened s u p L) (handle : ℕ) (lo hi : Point) (reuse : Point→Option ℕ) : Prop where
  reads : x.Reads handle lo hi reuse
  entry : Nonempty (BridgeEntry x.post s.room x.v x.room)
  bases : PublicBases I x.xs s.dir s.addr
  cleared : CutMarks s.heap x.v.heap s.A s.B p (s.atlas.data p) s.room x.room
  region : x.post.Region u.low u.high lo hi
  stored : x.v.size≤s.heap.keys.card+5*L.length+(bankIds x.post.bank).length

theorem Presented.enter (rep : rep_)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (gp : GeneralPosition I.points)
    (inside : hit_) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) :
    ∃x : Opened s u p L,Open x (locate s.es p) lo hi reuse := by
  have base := rep.bridge
  unfold SourceImage.links at base
  obtain ⟨_,tab⟩ := base.ready
  obtain ⟨t,v,xs,room,source,bases,input,post,ent,cleared,stored⟩ :=
    base.enter legal gone ex ex' reuse policy rep.eqs
  have br := inside.region tab.legal post rep.ready.domain
  obtain ⟨finger,found⟩ := post.read_clipped rep.marks rep.pivots
  obtain ⟨next,back,edit,cols,_⟩ := CandidateWindow.run u.prevTab post.valid br.left br.right
  rw [post.fresh] at edit
  exact ⟨⟨t,v,xs,room,post,finger,back,next⟩,⟨source,found,br.left,br.right,edit,cols,bases⟩,
    ent,base.public_bases input gp ex,cleared,br,stored⟩

end Direct

end DCH.Merger.Physical.PaperReplace
