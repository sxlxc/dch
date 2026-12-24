module

public import DCH.Merger.Machine.ReplaceInteriorBranch

/-! The no-contact path from the input locator to a ready cabinet. The empty finite edits still run the incident bridge program. -/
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

namespace Cabinet
variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}

theorem Valid.replace_blank (ok : f.Valid) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : f.Interior p lo hi)
    (blank : ¬f.Contact lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf f.image.A f.image.B).owns I q i)
    (csp : ℕ) :
    ∃out,Branch I d p L (f.locateAt p) lo hi reuse csp f out ∧ Finished f p L csp out := by
  have src := ok.source
  subst X
  obtain ⟨v,resident,_⟩ := ok.readable gp ex
  let u := f.slab v
  have rep := resident.bridge
  unfold SourceImage.links at rep
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨x,entry,checked⟩ := resident.open_slab legal gone ex ex' gp ⟨inside.1,inside.2⟩ policy
  obtain ⟨ent⟩ := checked.entry
  have edit := checked.blank resident legal blank
  obtain ⟨lp,rp,empty,decode⟩ := checked.decode_blank resident ok.shelled.index f.arc.edge edit
  have same := Opened.finite_fixed edit resident legal gp gp' ex ex'
  have cuts := resident.marks.geometry.localCut
  obtain ⟨back,renew⟩ := edit.opposite cuts u.whole u.rev x.next
  let chosen := u.whole.selected∪u.rev.selections.image PointCertificate.origin
  obtain ⟨res,es',dest,exec,out,report,paid,peak,balance⟩ := ent.blank_bridge entry.source rep legal gone
    gp gp' ex ex' checked.bases checked.cleared same (pub:=publicEvent u.owners) checked.index.located chosen csp
  have supplied := rep.bases policy x.post.packetPoints entry.bases
  have input := resident.rows.owner_input ent rep legal supplied checked.index
    ok.shelled.stationed.ported.tapes.base.main.housed.placement
  have recorded_ : Recorded I u.whole := recorded tab.legal gp ex cuts resident.inner
  obtain ⟨img,house,heap,root,l,r,dir,room,a,b,es,addr⟩ := out.housed edit input ent resident.eqs
    checked.marked checked.registry recorded_ cuts same legal gp' ex' gone checked.bracket.domain
  obtain ⟨valid,clear⟩ := checked.blank_successor resident edit ok house a b gp' ex' renew
  have bill := Opened.blank_bill edit f.arc.edge legal renew paid
  have bits := edit.bits
  rw [x.post.fresh] at bits
  let t : BlankTrace f p L lo hi := ⟨v,x,edit,back,heapOnly d res,img⟩
  have fresh : t.result.state.Valid := valid
  have after_ : Preserved x.post x.v x.room f.image.dir f.image.addr (publicEvent f.arc.owners)
      res.state.heap img.es img.addr := by
    rw [es,addr]
    exact out
  have names (q) (m : q∈(J).points) : locate img.es q=x.post.loc q := after_.names q m
  have fee := blank_overhead decode clear
  refine ⟨t.result,.blank t ⟨resident,entry.source,lp,rp,empty,entry.candidates,bits,renew,⟨res,exec,rfl⟩,
    after_,heap,⟨root,l,r,dir,room⟩,⟨a,b⟩,checked.stored,by rw [heap];exact balance⟩,
    fresh,fresh.valid_locators,?_,?_,blank_finished_cost bill fee,?_,fresh.volume gp' ex'⟩
  · apply report.trans
    apply List.map_congr_left
    intro q m
    have seen : q∈(J).visible := (List.mem_filter.mp m).1
    exact (names q (upperVertices_subset _ (mem_upperChain.mp seen))).symm
  · intro q old live
    exact (names q live).trans (x.post.allHandles q (rep.coordinates.mpr old)).1
  · have len : res.output.length≤(J).visible.length := by
      rw [report,List.length_map]
      exact List.length_filter_le ..
    have limit := len.trans ((visible_length (J)).trans (result_count I d p L))
    apply blank_finished_peak (peak:=res.peak) _ fee
    have upper := entry.source.size
    unfold openPeak at peak upper
    omega

end Cabinet

end DCH.Merger.Physical.PaperReplace
