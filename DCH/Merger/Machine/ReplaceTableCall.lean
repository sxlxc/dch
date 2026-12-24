module

public import DCH.Merger.Machine.ReplaceTableCost

/-! Refine a single contact execution from the old attachment
load through both phases to the two new tables. The output shares the
actual phase packets, fresh handles and clipping buffers. -/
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

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}
variable {edge : Fields} {tags : Point → EdgeNames}
variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}
variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {g h : ReversePatch.Links.Store}

variable {book now : Spine.PinTables} {time : ℕ} {tape : ReversePatch.Tape}
  {newTags newFixed : Point → EdgeNames} {guide : Stations.Guide}

def RepairTrace.UpdateTables (r : RepairTrace x) (lo hi : Point)
    (edge : Fields) (tags : Point → EdgeNames) (store : CutStore)
    (fixed : Point → EdgeNames) (sweep : Sweep) (book now : Spine.PinTables)
    (g h : ReversePatch.Links.Store) (time : ℕ) : Prop :=
  ∃(k : Mem) (array : ColumnArray (UpperChain (discretize T u.G))),
  ∃ll rr seeds guide tape,
  let found := Spine.load g seeds u.book d u.ids (k.reg 60) (k.reg 61) ll rr lo hi
  let outside := readOutside u.book d u.ids (k.reg 60) (k.reg 61) lo hi
  ∃input bs src forward reverse out work,∃outer : Router,
    StartRead x.post u.whole u.nameAt r.clip u.search k r.slice.i r.slice.j array ∧
    Spine.Alias u.whole u.nameAt g (k.reg 60) ll ∧
    Spine.Alias u.whole u.nameAt g (k.reg 61) rr ∧
    u.search=some guide ∧ x.post.TableRead u.whole u.nameAt guide g ll rr book.front ∧
    Spine.SameSeeds u.whole u.nameAt u.book seeds ∧
    found.ret=some input ∧
    readStream input.route u.sta r.clip.renew.out.tape u.base u.valid r.slice.part.live array
      input.head input.seeds bs src forward ∧
    Spine.Release r.slice.edit x.post.view u.rev (x.post.valid.packetArray x.back) x.next
      (u.aux.guard u.faces) (u.aux.reader x.v.heap d) r.built src reverse g ll rr tape h work ∧
    Emission r.slice.edit d u.selected u.owners u.faces r.proposals input.route src ∧
    outside.ret=some outer ∧ packetRun (outer.attach src) x.t x.v d out ∧
    r.res=chargePass x.v.size
      (beginWork (r.clip.clip.cursor.collect r.slice.i.point.1 r.slice.j.point.1) L.length r.clip.work)
      (chargePass x.v.size reverse (chargePass x.v.size (found.time+outside.time) (chargePass x.v.size forward out))) ∧
    let writes := r.dualPins edge tags store fixed sweep book h tape
    now=writes.ret ∧ time=work+4+801+writes.time ∧
    ∃cut : ReversePatch.Cut,cut.fresh=tape ∧ Spine.Cover r.slice.forward r.slice.reverse cut.after ∧
      14*tape.length≤work ∧
      Spine.Window u.low.point u.high.point r.slice.i.point r.slice.j.point
        (inward x.post.view false r.slice.i.point)
        (inward x.post.view true r.slice.j.point) cut


theorem RepairTrace.UpdateThreads.attached
    (run : r.UpdateThreads lo hi g h time)
    (checked : r.Checked lo hi csp) (legal : LegalReplace I d p L)
    (contact : SourceFace.Covered V u.G lo.1 hi.1) (resident : u.Resident s)
    (step : r.ReverseStep store fixed sweep N)
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (written : r.TapeWrites edge tags store fixed sweep a newTags newFixed)
    (initial : Spine.Resident g u.whole u.rev)
    (prior : Spine.Anchored u.whole u.rev book)
    (bound : Exchange.Braced u.low u.high u.K) (res : a.threaded h) :
    ∃now bill,r.UpdateTables lo hi edge tags store fixed sweep book now g h bill ∧
      a.anchored now ∧ bill ≤
        5*time+8*((r.frontDraw edge tags).time+(x.backDraw store fixed sweep).time)+504*L.length+5285 := by
  obtain ⟨k,array,ll,rr,seeds,input,bs,src,forward,reverse,out,work,outer,start,first,last,
    ⟨⟨guide,mode,_⟩,same,_⟩,found,one,two,emit,extra,sent,final_,rfl⟩ := run
  obtain ⟨fr⟩ := checked.fringe
  have stored := resident.threads
  rw [mode] at stored start
  have ready : GuideReady (I:=I) (d:=d) guide u.whole u.nameAt (cells d s.A s.B) lo hi :=
    ⟨stored,SourceImage.points resident.bridge d,resident.inner,⟨_,resident.marks.extents⟩,contact⟩
  have entry := start.on_tables checked.start.bracket fr legal ready initial first last prior
  obtain ⟨ps,left,len⟩ := checked.pin_rows written
  obtain ⟨_,_,_,pass,swept⟩ := step
  have valid := (swept.queue.valid (Z:=reverseZone S T u.G) swept.sub).2
  have back := written.back
  unfold Opened.BackTape at back
  obtain ⟨sorted,qs⟩ := back.bands valid
  obtain ⟨cut,call,cv,size,window,both⟩ := two.tables pass swept (link.intermediate res)
    prior bound fr checked.bracket checked.start.bracket.domain ps left sorted qs
      (fun z off m => (back.boundary _ off z rfl).mpr m)
  let writes := r.dualPins edge tags store fixed sweep book h cut.fresh
  have fee : writes.time ≤ 4*work+
      8*((r.frontDraw edge tags).time+(x.backDraw store fixed sweep).time)+504*L.length+4484 :=
    RepairTrace.pin_cost len size
  rw [←mode] at start
  refine ⟨writes.ret,work+4+801+writes.time,⟨k,array,ll,rr,seeds,guide,cut.fresh,input,bs,src,
    forward,reverse,out,work,outer,start,first,last,mode,entry,same,found,one,call,emit,extra,sent,
    final_,rfl,rfl,cut,rfl,cv,size,window⟩,link.carry_pins cv both,?_⟩
  omega

end DCH.Merger.Physical.PaperReplace
