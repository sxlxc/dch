module

public import DCH.Merger.Machine.ReplaceCommitFrame

/-! The input to certificate publication consists of the two
linked segments and their incident edges. It contains no event queues
or premise asserting that publication succeeds. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
open scoped Classical

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Mem}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}

/-- The geometric facts from guard selection and Reestablish, before any
rows are allocated for newly emitted boundaries. -/
structure WindowGeometry (patch : ArchivePatch part after_ n) where
  view : SpliceView
  edit : view.Valid V T
  left : Point
  right : Point
  low : view.leftEnd=some left
  high : view.rightEnd=some right
  sameLow : first.point=a.point
  sameHigh : last.point=b.point
  width : a.point.1<b.point.1
  lo : a.point.1≤left.1
  hi : right.1≤b.point.1
  cutsOld : ∀k∈G,k.Local (upperClosure S) (upperClosure V)
  cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T)
  dom : ∀x∈Set.Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x

structure WindowPlan (patch : ArchivePatch part after_ n)
    extends WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch where
  faces : Point→EndRow
  nextFaces : Point→EndRow
  pub : Point→EndRow
  wings : SharedWings patch faces nextFaces
  owner : SiteKey→ℕ
  start : ℕ
  P : Set ℕ
  D : Set Point
  loc : Point→ℕ
  inc : Point→ℕ
  cols : ∀q,(faces q).column=q.1
  cols' : ∀q,(nextFaces q).column=q.1
  pubCols : ∀q,(pub q).column=q.1
  oldEdges : ∀g : EdgeEquality S V G,Facing g (faces g.point).pair
  newEdges : ∀g : EdgeEquality S T G,Facing g (nextFaces g.point).pair
  unique : ∀x∈V∪T,∀y∈D,inc x=inc y → x=y
  private_ : ∀q,inc q∈P
  public_ : ∀q,loc q∉P
  separate : ((first::after_.records).map (fun z => owner (ownerKey z))).Nodup

structure PreparedWindow (patch : ArchivePatch part after_ n) (s : Mem)
    extends WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch where
  w : EqualityIndex.Window (fun z => faces z.point) patch.old.localPart s.heap P loc inc
  prior : MarkedSites s.heap faces pub owner whole start (w.before++w.middle++w.after_) P D loc inc d
  middle : List SiteRow
  stamps : Stamps
  image : SiteImage (fun z => nextFaces z.point) patch.window.live middle
  segment : Segment s.heap (rowHead w.after_) middle
  marks : Marks s.heap P pub (patch.window.live.records.map ownerKey) middle
  data : ∀v∈middle,v.Private P ∧ contents s.heap loc inc v
  live : ∀q∈D,inc q∈s.heap.keys
  owners : stamps.map Prod.snd=patch.window.live.records.map (fun z => owner (ownerKey z))
  cells : stamps.map Prod.fst=middle.map SiteRow.addr
  stamped : StampRows s.heap (rowHead w.after_) stamps
  space : (start::(w.before++middle++w.after_).map SiteRow.addr).Nodup
  cur : s.reg 52=headTo (rowHead w.after_) w.middle
  end_ : s.reg 55=rowHead w.after_
  cur' : s.reg 62=headTo (rowHead w.after_) middle
  end' : s.reg 63=rowHead w.after_
  pred_ : s.reg 68=.ptr (predecessor start w.before)
  null : s.reg 44=.nil
  z : s.reg 54=.scalar 0
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0

variable (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s)

def PreparedWindow.prev := predecessor x.start x.w.before
def PreparedWindow.current (h : Storage) :=
  MarkedSites h x.nextFaces x.pub x.owner after_ x.start (x.w.before++x.middle++x.w.after_) x.P x.D x.loc x.inc d

def publishCost (retired emitted : ℕ) := 202*retired+212*emitted+124

theorem PreparedWindow.publish (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    {phaseWork bank limit : ℕ} (budget : PublicationBudget patch.old.localPart.live.records.length
      patch.window.live.records.length phaseWork bank limit) (inner : Reg→Word) :
    let m := patch.old.localPart.live.records.length
    let z := patch.window.live.records.length
    ∃(k : Mem) (lost born : List Row), (commitHeads d).Runs (s.extend inner) (k.extend k.reg)
      (headCost+publishCost m z) (s.size+m+z) ∧ x.current k.heap ∧
      Committed I (J) d s k x.P x.prev x.stamps x.pub lost born ∧
      phaseWork+publishCost m z+213*bank≤213*limit+41416 := by
  obtain ⟨u,lost,born,call,site,delta,stream,names,keys,_,_,_,_,_,bill,frame⟩ :=
    commit_archive ok legal gp gp' ex ex' x.edit x.low x.high patch x.sameLow x.sameHigh x.width x.lo x.hi
      x.cutsOld x.cuts x.dom s x.faces x.nextFaces x.pub x.wings x.owner x.prior x.w rfl
      x.middle x.stamps x.image x.segment x.marks x.data x.cols x.cols' x.pubCols x.oldEdges x.newEdges
      x.live x.unique x.private_ x.public_ x.owners x.cells x.separate x.stamped x.space x.cur x.end_
      x.cur' x.end' x.pred_ x.null x.z x.nil_ x.zero budget
  obtain ⟨run,pass⟩ := commit_heads call delta stream names keys frame inner
  dsimp only
  rw [←x.w.changed.length_eq,←x.image.length_eq]
  exact ⟨_,lost,born,run,site,pass,bill⟩

end DCH.Merger.Physical.PaperReplace
