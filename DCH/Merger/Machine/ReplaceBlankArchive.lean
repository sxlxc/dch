module

public import DCH.Merger.Machine.ReplaceBlankGuide

/-! Keep both ordered archives on a blank splice. The candidate window is the only changed backing table. No station or clipped row has to be reallocated. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs ClipAccess Stations
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi

variable {store : CutStore} {fixed tags : Point → EdgeNames} {idx : Seeds} {data : GuideFields}
  {img : SourceImage (I.replace d p L)}
local notation "before_" => IndexedArchive.Guarded (d:=d) (Slab.archive u edge) store s (Slab.start u)
  (Slab.selected u) tags fixed ports front (Slab.sta u) idx (Slab.book u) data
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "Home" edit:max => Housed img d (SourceFace.Blank.sites edit (Slab.whole u))
  (Slab.start u) (Slab.rows u) (Slab.selected u) (Slab.owners u) (Slab.faces u)

variable (x) in
def Opened.blankArchive (edge : Fields) (edit : BlankAt) (back : Back edit) :
    IndexedArchive u.table x.next u.K :=
  ⟨u.G,edit.site u.low,edit.site u.high,edit.sites u.whole,back,u.ranges,edge,u.rows,u.owners,u.faces⟩

theorem Opened.blank_pair (edit : BlankAt) (prior : before_) (house : Home edit)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {back : Back edit} (renew : edit.SameBack u.rev back) :
    (x.blankArchive edge edit back).PairedRep (d:=d) store img u.start u.selected := by
  obtain ⟨pos,apart⟩ := input_geometry (J) d gp ex
  rw [fixed_source] at pos apart
  have base := prior.shelled.stationed.ported.tapes.base
  have old := base.main
  have main : (x.blankArchive edge edit back).Rep (d:=d) img u.start u.selected :=
    ⟨house,fun k m => edit.active k m (old.active k m),edit.extents.separate,
      edit.extents,old.links,edit.forward_spacing u.whole old.spaced⟩
  have links : fields back.selections back.crossings=fields u.rev.selections u.rev.crossings := by
    rw [←back.marker_fields,←u.rev.marker_fields,renew.marked]
  have spacing : SpliceView.SpacedOn S u.K (fields back.selections back.crossings)
      (reverseZone S T u.G) := by
    unfold reverseZone
    rw [edit.discretized,links]
    exact base.reverse
  have cross (e : EdgeEquality S T u.G) : e.point.1∈Set.Icc (edit.site u.low).point.1 (edit.site u.high).point.1 := by
    rw [edit.point,edit.point]
    exact base.crossings (edit.original e)
  exact IndexedArchive.withBack_rep main back pos apart base.back
    (fun k m => (base.localCut k m).shrink edit.shrinking Set.Subset.rfl) spacing cross

theorem Opened.Checked.blank_successor (ok : x.Checked lo hi)
    (resident : u.Resident s) (edit : BlankAt) (prior : before_) (house : Home edit)
    (left : img.A=x.post.chain false) (right : img.B=x.post.chain true)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {back : Back edit} (renew : edit.SameBack u.rev back) :
    (x.blankArchive edge edit back).Guarded (d:=d) store img u.start u.selected tags fixed ports
      (x.clearBlank front).ret u.sta idx u.book data ∧ (x.clearBlank front).time=8*L.length+9 := by
  have line := prior.shelled.stationed
  have old := line.ported
  obtain ⟨index,labels,cost⟩ := ok.blank_ports resident edit prior.shelled.index old.tapes.forward
  obtain ⟨stations,exits,pins⟩ := blank_guide edit line.line prior.exits prior.pins
  have moved : cells d img.A img.B=x.post.chain d := by rw [left,right];cases d <;> rfl
  have stable : cells (!d) img.A img.B=cells (!d) s.A s.B := by rw [left,right];cases d <;> rfl
  exact ⟨⟨⟨⟨⟨⟨Opened.blank_pair edit prior house gp ex renew,by rw [moved];exact labels,
    by rw [stable];exact old.tapes.reverse⟩,by rw [stable];exact old.source,by rw [stable];exact old.index⟩,
    by rw [stable];exact line.seeds,stations⟩,by rw [moved];exact index⟩,exits,pins⟩,cost⟩

end DCH.Merger.Physical.PaperReplace
