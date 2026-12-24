module

public import DCH.Merger.Machine.ReplaceDirectInstalled

import Mathlib.Tactic

/-! Every checked splice supports the two shortcut repairs, including the physical pin updates. -/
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

variable {cells_ : StorageView} {guide : Stations.Guide}
local notation "rep_" => Presented s u cells_ guide
local notation "hit_" => InteriorEdit I d p lo hi (Slab.G u) (Slab.low u) (Slab.high u)
local notation "contact_" => SourceFace.Covered V (Slab.G u) (Prod.fst lo) (Prod.fst hi)

variable {plan : Plan x}
local notation "edit_" => RepairSlice.edit (Plan.slice plan)
local notation "fr_" => FringeInput (RepairSlice.part (Plan.slice plan)) (Slab.rev u) (SplicePost.view (Opened.post x)) lo hi T
local notation "targ_" => RepairSlice.forward (Plan.slice plan)
local notation "inv_" => RepairSlice.reverse (Plan.slice plan)
local notation "back_" => SpliceView.Valid.packetArray (SplicePost.valid (Opened.post x)) (Opened.back x)

variable {seq : Scans plan}
local notation "first_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.i (Plan.slice plan))
local notation "last_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.j (Plan.slice plan))
local notation "leads_" => Spine.Leads.load (StorageView.leads cells_) (StorageView.links cells_) d
  (Slab.ids u) first_ last_ lo hi

variable {ret : Outcome seq}
local notation "stored_" => Outcome.image ret
local notation "res_" => ResultData.result ret
local notation "repAfter" => directPotential (J) d (Sites.selected targ_)
  (Finset.image PointCertificate.origin (Opposite.selections inv_))
  (Sites.energy targ_) (Opposite.energy inv_) csp prepareScale (Spine.credit targ_ inv_)
local notation "repBefore" => directPotential I d (Sites.selected (Slab.whole u))
  (Finset.image PointCertificate.origin (Opposite.selections (Slab.rev u)))
  (Sites.energy (Slab.whole u)) (Opposite.energy (Slab.rev u)) csp prepareScale
  (Spine.credit (Slab.whole u) (Slab.rev u))

variable {edge : Fields} {tags fixed newTags newFixed : Point→EdgeNames}
  {store : CutStore} {sweep : Sweep} {N : Finset Shortcut}
local notation "called_" => Outcome.Runs ret cells_ (Stations.Guide.contacts guide) handle lo hi reuse
local notation "correct_" => Outcome.Checked ret cells_ handle lo hi reuse csp

local notation "swept_" => ReverseJobs.Run (Plan.phase plan) (SplicePost.view (Opened.post x))
  (Slab.rev u) inv_ (Scans.built seq) (CutStore.ranges store) (CutStore.edge store) (Opened.reverseLinks x fixed) sweep N
local notation "front_" => Plan.forwardCall plan edge tags
local notation "backCall_" => Opened.sweepCall x store fixed sweep

variable {P : Finset Shortcut} {front back : CutStore}
local notation "fresh_" => TimeM.ret front_
local notation "forwardSpace_" => ReadyCuts S T (Slab.G u) P (fields (Sites.certs targ_) (Sites.equalities targ_))
  (forwardZone S T P) (CutStore.ranges front) (CutStore.edge front)
local notation "reverseSpace_" => ReadyCuts T S (Slab.K u) N (fields (Opposite.selections inv_) (Opposite.crossings inv_))
  (reverseZone S T (Slab.G u)) (CutStore.ranges back) (CutStore.edge back)

open ClipAccess
variable {ports : SourceFace.Slots}
local notation "frontTape_" => Plan.FrontTape plan edge tags P newTags
local notation "backTape_" => Opened.BackTape x store fixed sweep N newFixed
local notation "draw_" => Plan.frontDraw plan edge tags
local notation "drawBack_" => Opened.backDraw x store fixed sweep

variable {inst : Installation x}
local notation "newPins_" => Installation.pinCall inst seq cells_ edge store fixed
local notation "fee_" => Installation.work inst seq cells_ edge store fixed (Stations.Guide.contacts guide) ports
local notation "installed_" => Installed inst ret cells_ edge store fixed (Stations.Guide.contacts guide) ports
local notation "writes_" => Writes inst seq edge store fixed

private theorem total_cost {a b c e f g h t l : ℕ} (c₁ : b≤104*a) (c₂ : f≤104*e)
    (c₃ : c≤656*l+1310+7*b) (c₄ : g≤7*f) (c₅ : h≤4*t+8*(b+f)+504*l+4484) :
    a+b+c+e+f+g+h≤4*t+1700*(a+e)+1160*l+5794 := by omega

theorem Outcome.Checked.install (ok : correct_) (run : called_) (rep : rep_)
    (legal : LegalReplace I d p L) (inc : Incidences u.ranges edge)
    (stored : store.Linked s d u.K fixed)
    (index : PortIndex (cells (!d) s.A s.B) S u.K ports) :
    ∃inst : Installation x,Writes inst seq edge store fixed ∧
      Installed inst ret cells_ edge store fixed guide.contacts ports := by
  obtain ⟨tags,P,front,labels,placed,up,low⟩ := ok.forward_cuts run rep inc
  obtain ⟨sweep,N,back,swept,applied,down,high⟩ := ok.reverse_cuts legal stored
  obtain ⟨a,aligned⟩ := ok.align rep up down
  obtain ⟨⟨newTags,left⟩,costL⟩ := ok.front_tape run rep inc labels placed
  obtain ⟨⟨newFixed,right⟩,costR⟩ := ok.back_tape swept stored
  obtain ⟨frontPorts,pL⟩ := ok.front_ports left labels rep legal rep.contacts.index
  obtain ⟨backPorts,pR⟩ := ok.back_ports swept right stored index
  obtain ⟨pins,fee⟩ := ok.pins run rep left right swept aligned
  let step : Installation x := ⟨P,N,a,front,back,tags,newTags,newFixed,sweep⟩
  refine ⟨step,⟨labels,placed,swept,applied,left,right⟩,aligned,?_,?_,pins,
    ok.scans.resident.transfer aligned.same.forward aligned.same.reverse,?_,
    ok.result.indexed.transfer aligned.same,total_cost costL costR pL pR fee,low,high⟩
  · exact ⟨⟨fun k m => (up.active k m).1,up.index,up.incidences⟩,left.ready,frontPorts⟩
  · exact ⟨⟨fun k m => (down.active k m).1,down.index,down.incidences⟩,right.ready,backPorts⟩
  · change Spine.Labelled a.main ret.tags (publicAt ret.addr)
    intro q m
    rw [aligned.same.events] at m
    rw [aligned.same.last]
    exact ok.result.seen q m

end Direct

end DCH.Merger.Physical.PaperReplace
