module

public import DCH.Merger.Machine.ReplaceSlabState

/-! From a caller-supplied locator and a replacement packet to both directional scan inputs. All phase hypotheses below are derived on the heaps that were actually reached. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}

structure Opened (s : SourceImage I) (u : Slab I d) (p : Point) (L : List Point) where
  t : Mem
  v : Mem
  xs : List Cell
  room : Point→Bool→ℕ
  post : SplicePost s.heap t I d p L s.root s.l s.r s.A s.B s.es xs s.slots
  finger : Cursor (UpperChain (discretize (I.side d).toFinset u.G)) post.view.old.1
  back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)
  next : CandidateTable ((I.replace d p L).side d).toFinset

structure Opened.Reads (x : Opened s u p L) (handle : ℕ) (lo hi : Point) (reuse : Point→Option ℕ) : Prop where
  source : SourceRun s.heap d handle L reuse x.t x.v
  clipped : FoundClip (G:=u.G) x.post u.markAt u.get x.finger
  left : x.post.view.leftEnd=some lo
  right : x.post.view.rightEnd=some hi
  candidates : CandidateWindow.Edit u.prevTab x.post.view lo hi x.next (22*L.length+56)
  columns : CandidateWindow.Columns x.post.valid lo hi x.back
  bases : x.xs.map (fun q => (q.point,q.base))=marshalling s.heap d L reuse

structure Opened.Checked (x : Opened s u p L) (lo hi : Point) : Prop where
  entry : Nonempty (BridgeEntry x.post s.room x.v x.room)
  bases : PublicBases I x.xs s.dir s.addr
  cleared : CutMarks s.heap x.v.heap s.A s.B p (s.atlas.data p) s.room x.room
  index : GuardRegistry x.post x.v x.room s.dir s.addr u.start u.rows u.selected u.owners
  registry : FaceRegistry x.post x.v x.room s.dir s.addr u.faces u.G
  reserve : IncidenceSpace x.post x.room (contactRooms I (J) x.room) (contactDomain I (J))
    (onContacts I (J) p x.post.loc) (onContacts I (J) p (fun z => x.room z true))
  marked : MarkedSites x.v.heap u.faces (publicEvent u.owners) (guardOf d u.selected u.owners)
    u.whole u.start u.rows (contactRooms I (J) x.room) (contactDomain I (J))
    (onContacts I (J) p x.post.loc) (onContacts I (J) p (fun z => x.room z true)) d
  bracket : Bracketed x.post u.whole u.nameAt lo hi
  stored : x.v.size≤s.heap.keys.card+5*L.length+(bankIds x.post.bank).length

theorem Slab.Resident.open_slab (resident : u.Resident s)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (gp : GeneralPosition I.points)
    (inside : u.Interior p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) :
    ∃x : Opened s u p L,x.Reads (locate s.es p) lo hi reuse ∧ x.Checked lo hi := by
  have rep := resident.bridge
  unfold SourceImage.links at rep
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨t,v,xs,room,source,bases,input,post,⟨ent⟩,cleared,stored⟩ :=
    rep.enter legal gone ex ex' reuse policy resident.eqs
  have geo := resident.marks.geometry
  have br := InteriorEdit.bracketed inside rep legal post ex resident.rows resident.archive
    resident.eqs resident.identity geo.localCut resident.inner
  obtain ⟨finger,found⟩ := post.read_clipped resident.marks resident.pivots
  obtain ⟨next,back,edit,cols,_⟩ := CandidateWindow.run u.prevTab post.valid br.left br.right
  obtain ⟨index,registry⟩ := resident.rows.registries ent rep legal input gp ex
  have inc := ent.incidence rep legal gone
  have record : Recorded I u.whole := recorded tab.legal gp ex geo.localCut resident.inner
  have marked := ent.sites rep legal gp ex input resident.rows resident.archive record inc
  let x : Opened s u p L := ⟨t,v,xs,room,post,finger,back,next⟩
  refine ⟨x,⟨source,found,br.left,br.right,?_,cols,bases⟩,
    ⟨⟨ent⟩,rep.public_bases input gp ex,cleared,index,registry,inc,marked,br,stored⟩⟩
  rw [post.fresh] at edit
  exact edit

end DCH.Merger.Physical.PaperReplace
