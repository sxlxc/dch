module

public import DCH.Merger.Machine.ReplacePhaseAllowance
public import DCH.Merger.Machine.ReplaceSpineLoad

/-! The input registers already point to the link fields of the two guards. Four extra units retain the two pointers for publication. All inputs, fees and the returned memory are those of the same dual pass. -/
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


def RepairTrace.UpdateThreads (r : RepairTrace x) (lo hi : Point)
    (g h : ReversePatch.Links.Store) (time : ℕ) : Prop :=
  ∃(k : Mem) (array : ColumnArray (UpperChain (discretize T u.G))),
  ∃ll rr seeds,
  let found := Spine.load g seeds u.book d u.ids (k.reg 60) (k.reg 61) ll rr lo hi
  let outside := readOutside u.book d u.ids (k.reg 60) (k.reg 61) lo hi
  ∃input bs src forward reverse out work,∃outer : Router,
    StartRead x.post u.whole u.nameAt r.clip u.search k r.slice.i r.slice.j array ∧
    Spine.Alias u.whole u.nameAt g (k.reg 60) ll ∧
    Spine.Alias u.whole u.nameAt g (k.reg 61) rr ∧
    r.ReadOn lo hi k g ll rr seeds ∧
    found.ret=some input ∧
    readStream input.route u.sta r.clip.renew.out.tape u.base u.valid r.slice.part.live array
      input.head input.seeds bs src forward ∧
    Spine.Update r.slice.edit x.post.view u.rev (x.post.valid.packetArray x.back) x.next
      (u.aux.guard u.faces) (u.aux.reader x.v.heap d) r.built src reverse g ll rr h work ∧
    Emission r.slice.edit d u.selected u.owners u.faces r.proposals input.route src ∧
    outside.ret=some outer ∧ packetRun (outer.attach src) x.t x.v d out ∧
    r.res=chargePass x.v.size
      (beginWork (r.clip.clip.cursor.collect r.slice.i.point.1 r.slice.j.point.1) L.length r.clip.work)
      (chargePass x.v.size reverse (chargePass x.v.size (found.time+outside.time) (chargePass x.v.size forward out))) ∧
    time=work+4

theorem RepairTrace.ReverseStep.linked
    (step : r.ReverseStep store fixed sweep N) (run : r.Runs handle lo hi reuse)
    (checked : r.Checked lo hi csp) (legal : LegalReplace I d p L)
    {guide : Stations.Guide} (mode : u.search=some guide)
    (contact : SourceFace.Covered V u.G lo.1 hi.1)
    (resident : u.Resident s) (initial : Spine.Resident g u.whole u.rev) :
    ∃h time, r.UpdateThreads lo hi g h time ∧ Spine.Resident h r.slice.forward r.slice.reverse ∧
      time+Spine.credit r.slice.forward r.slice.reverse≤Spine.credit u.whole u.rev+
        22368*r.allowance+8592*L.length+4114148 := by
  obtain ⟨_,_,_,pass,_⟩ := step
  obtain ⟨k,array,tail,start,call,result⟩ := run.passes
  obtain ⟨i,j⟩ := Spine.aliases resident.stations initial r.slice.part start.first start.last
  obtain ⟨fields,access⟩ := checked.read_on resident initial legal mode contact start i j
  obtain ⟨input,bs,src,forward,reverse,out,outer,guards,one,two,emit,rim,return_,rfl⟩ := call
  obtain ⟨h,time,exec,next,paid⟩ := Spine.step (rev:=r.slice.reverse)
    initial pass two rfl rfl
  refine ⟨h,time+4,
    ⟨k,array,_,_,fields,input,bs,src,forward,reverse,out,time,outer,start,i,j,access,
      by rw [access.2.2]; exact guards,one,exec,emit,rim,return_,by rw [access.2.2]; exact result,rfl⟩,
    next,?_⟩
  rw [x.post.fresh] at paid
  unfold allowance
  omega

end DCH.Merger.Physical.PaperReplace
