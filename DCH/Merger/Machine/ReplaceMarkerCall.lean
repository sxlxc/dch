module

public import DCH.Merger.Machine.ReplaceMarkerLink
public import DCH.Merger.Machine.ReplaceLostRead

/-! The contact call with public handles stored on the interleaved
spine. The prior search for a marker in the forward-only list is absent.
The final writer is billed in the enclosing return. All work before the
writer, including register transfers, is charged here. -/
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


variable {ids next : Spine.Markers}
variable {k : Mem} {ll rr : ReversePatch.Links.Ref}
  {seeds : Spine.SeedFields}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset u.G))}
  {input : StationInput} {outer : Router}

def IndexedArchive.cached {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (a : IndexedArchive table other K) (d : Bool) (g : ReversePatch.Links.Store)
    (cache : Spine.Cache) :=
  Spine.Cached d g cache a.forward a.reverse

theorem RepairTrace.BothConnected.same_cells
    (link : r.BothConnected edge tags store fixed sweep a updated) :
    Spine.SameCells r.slice.forward r.slice.reverse a.forward a.reverse := by
  refine ⟨link.thread_data.1,link.thread_data.2.1,link.thread_data.2.2.2,?_⟩
  have keys := congrArg (List.filterMap crossingOf) link.stations.1
  simpa only [Stations.keys,List.filterMap_map,crossingPoints,Function.comp_def] using keys

variable {cache fresh : Spine.Cache}

def RepairTrace.UpdateMarkers (r : RepairTrace x) (lo hi : Point)
    (edge : Fields) (tags : Point → EdgeNames) (store : CutStore)
    (fixed : Point → EdgeNames) (sweep : Sweep) (book now : Spine.PinTables)
    (g h : ReversePatch.Links.Store) (ids next : Spine.Markers) (cache fresh : Spine.Cache) (time : ℕ) : Prop :=
  ∃(k : Mem) (array : ColumnArray (UpperChain (discretize T u.G))),
  ∃ll rr seeds guide tape,
  let found := Spine.load g seeds u.book d u.ids (k.reg 60) (k.reg 61) ll rr lo hi
  let outside := readOutside u.book d u.ids (k.reg 60) (k.reg 61) lo hi
  ∃input bs src forward reverse work finish ticks spent emitted extra, ∃outer : Router,
    StartRead x.post u.whole u.nameAt r.clip u.search k r.slice.i r.slice.j array ∧
    Spine.Alias u.whole u.nameAt g (k.reg 60) ll ∧
    Spine.Alias u.whole u.nameAt g (k.reg 61) rr ∧
    u.search=some guide ∧ x.post.DirectRead g ll rr book.front guide.contacts cache.regs ∧
    Spine.SameSeeds u.whole u.nameAt u.book seeds ∧
    found.ret=some input ∧
    readStream input.route u.sta r.clip.renew.out.tape u.base u.valid r.slice.part.live array
      input.head input.seeds bs src forward ∧
    Spine.Ledger r.slice.edit x.post.view u.rev (x.post.valid.packetArray x.back) x.next
      (u.aux.guard u.faces) (u.aux.reader x.v.heap d) r.built src reverse g ll rr tape h spent emitted work ∧
    outside.ret=some outer ∧ MarkerPass g h ids ll rr src outer tape d x.t x.v next finish ticks
      cache fresh spent (Spine.rows r.slice.edit.window.live).ret (ReversePatch.packet emitted).ret extra ∧
    WriterFits finish r.res ∧
    let writes := r.dualPins edge tags store fixed sweep book h tape
    now=writes.ret ∧ time=work+4+801+writes.time+ticks+extra+
      (beginWork (r.clip.clip.cursor.collect r.slice.i.point.1 r.slice.j.point.1) L.length r.clip.work+
        (reverse+(found.time+outside.time+forward)))

theorem RepairTrace.UpdateTables.markers (call : r.UpdateTables lo hi edge tags store fixed sweep book now g h time)
    (check : r.Checked lo hi csp) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (ex : exclusive I)
    (gp' : GeneralPosition (J).points) (ex' : exclusive (J))
    (resident : u.Resident s) (live : Spine.Resident g u.whole u.rev)
    (seen : Spine.Labelled u.whole ids (publicEvent u.owners))
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (ready : a.threaded h)
    (initial : Spine.Cached d g cache u.whole u.rev) (old : Exchange.Ready u.whole u.rev)
    (new : Exchange.Ready a.forward a.reverse) :
    ∃next fresh bill,r.UpdateMarkers lo hi edge tags store fixed sweep book now g h ids next cache fresh bill ∧
      a.cached d h fresh ∧
      a.labelled next ∧ bill≤1100*time+3*r.res.time+200 ∧ bill≤1100*time+3*r.res.peak+200 := by
  obtain ⟨k,array,ll,rr,seeds,guide,tape,input,bs,src,forward,reverse,out,work,outer,
    start,first,last,mode,read_,same,found,one,two,emit,extra,packet,final_,written,paid,
    _⟩ := call
  obtain ⟨left,right,near,rim,shown⟩ := check.guard_addresses legal resident live start first last same found extra
  obtain ⟨array',time',phase,restored,reached⟩ :=
    emit.restore one resident.stations resident.fixed near rim check.bracket
  obtain ⟨tr,ran,wrote,owners,_⟩ := link.stations.2
  obtain ⟨fr⟩ := check.fringe
  have direct := read_.direct check.start.bracket fr legal resident.stations live initial.stored
    (initial.paired.faces_ old)
  obtain ⟨_,_,_,visits⟩ := check.second
  rw [left,right] at two
  obtain ⟨cut,zs,before,cv,win,seq,perm,sub,ledger⟩ :=
    Spine.Release.ledger (rev:=r.slice.reverse) two visits live
  have rep := resident.bridge
  unfold SourceImage.links at rep
  obtain ⟨_,tab⟩ := rep.ready
  have events : Recorded I u.whole := recorded tab.legal gp ex resident.marks.geometry.localCut resident.inner
  obtain ⟨entry⟩ := check.start.entry
  obtain ⟨next,finish,ticks,fresh,added,pass,cached,cost_,fits,labels,charge⟩ :=
    ran.publish tab.legal legal gp gp' ex ex' fr shown live seen emit wrote events phase restored win
      fr.width cv (cv.valid (link.intermediate ready)) entry check.bracket reached initial
      (before.valid live) before perm sub (fun _ paired => link.same_cells.unique new ready paired)
  rw [←left,←right,seq] at pass
  unfold Spine.address at left right
  rw [←left,←right] at ledger
  rw [seq] at charge cost_
  rw [←owners] at labels
  refine ⟨next,fresh,_,⟨k,array,ll,rr,seeds,guide,tape,input,bs,src,forward,reverse,work,finish,ticks,
    cut.old,zs,added,outer,start,first,last,mode,direct,same,found,one,ledger,extra,pass,fits,written,rfl⟩,
    cached.transfer link.same_cells,link.carry_labels labels,?_⟩
  rw [restored] at packet
  have walk := marker_phase_charge phase packet
  have length_ := ledger.cost
  have inside := interior_le r.slice.edit.window.live
  obtain ⟨_,_,_,_,_,_,_,_,_,cost⟩ := two
  rw [(Spine.rows_read _).2] at cost
  have tm := congrArg CallResult.time final_
  have peak := congrArg CallResult.peak final_
  simp only [chargePass] at tm peak
  have ch := marker_budget (prior:=r.res.time) (future:=r.res.peak) (work:=time)
    charge walk (m:=work) (by omega) (by omega) (by omega) (by omega) (by omega)
  constructor <;> omega

end DCH.Merger.Physical.PaperReplace
