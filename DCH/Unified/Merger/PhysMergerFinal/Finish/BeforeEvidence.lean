module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePublished
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePrice
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSchedule
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationDirect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

set_option maxRecDepth 16384
namespace Block
open Retiring

open DisjointCoreCreate.Relabel (Links)
variable {M : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work} {z : Lookup (3072+M)}
  {c : Records q} {a' : Body q c}
  {tags : Links} {x : Data} {tab : IncidentTable}
  {base placed : Heap} {D : Directory} {u' : Name} {w : SpineBack.Window}
  {k n α γ m A' total : ℕ} {v : Fin (3072+M) → Word}


theorem Evidence.reserve {action : Repair.Suite} (e : Evidence a' D x w base placed tab action)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (free : job.x.Unanchored) (nil : ∀ d i dir, job.x.jump d i dir = none)
    (old : SpineFront.HistoricalTips job.x I K b) (search : Bridge.Searches job events div)
    (prior : AtView D root I K u k h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags)
    (geo : Body.Geometry job x tags)
    (plan : PlannedSweep q x w)
    (clean : DisjointCoreCreate.Boundaries x)
    (start : Selective.Starts x w J G) (local_ : Selective.Local x w J G)
    (perm : ∀ d, (History.plain x d).Perm (DisjointCoreCreate.Archive.ordinary (x.archive d)))
    (jump : x.jump = installed c.plan.jumps c.plan.jobs)
    (left : w.left = job.l) (right : w.right = job.right)
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (ev : z.call.Runs (z.start q) ⟨v,q.output.heap⟩ n y.size)
    (ok : Provided q v c z.inputs w)
    (bound : α ≤ 99900) (price : Records.Charges q c a'.join x w α γ m)
    (entry : total + (z.fixed b + n) ≤ elapsed+1+(work+1+(q.time+1+m)) + A'*units I J xs) :
    let P := indexed α (γ + Before.price * (100+α))
    ∃ packet_ : Before.Published P D (P.pricing.balance I K job.x)
      A' total q z, packet_.pub.setup.code = action := by
  intro P
  obtain ⟨u',names,_,rim⟩ := Predict.identify fc edit D e.graph.hull geo.visible
  obtain ⟨setup,rfl,mask,accept⟩ := e.incoming u' names rim
  have ready := setup.restored
  have vac := a'.vacant e.placement ready actual edit free old search fc
  have book := a'.catalog edit fc vac e.graph names jump
    (Cleared.owned (Cleared.plan_none c actual edit nil)) geo perm
  have replay := a'.replayed actual edit search fc
  have slots : a'.Slots x tags tab := ⟨replay.addresses actual edit old e.graph e.placement ready,
    fun q m => ⟨_,replay.locators actual edit old e.graph e.placement ready rim q m,
      fun _ _ => rfl⟩,a'.cut_hits actual edit old e.graph e.placement ready⟩
  have mounted : Mounted D I J K G p u u' c.plan x base := by
    obtain ⟨_,names,_,trace,arcs⟩ := rim
    refine ⟨e.graph,names,arcs,book,Predict.base_rows fc prior e.graph packet,
      trace,?_,geo.partners,fc.index (Indexing.sound_pass q.pass) (Indexing.old_index job).1
        geo.span,Or.inr vac,geo.marks⟩
    obtain ⟨left,right,eq⟩ := trace
    rw [eq]
    let is := c.win.pre :: (Hull.ids (values D J G u') (delivered I J p) ++ [c.win.post])
    have sub : is.Sublist (left ++ (is ++ right)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    simpa only [is,List.cons_append,List.append_assoc,List.nil_append] using! sub
  obtain ⟨hits,full⟩ := replay.hits slots
  have logic := mounted.before_renewal a'.join.joined edit
    (geo.renewal.facts.and geo.renewal.strict) hits full
  obtain ⟨oldTab,table⟩ := a'.ledger actual edit
  have origins := replay.origins actual edit old e.graph e.placement ready rim logic
    (table.carry actual edit fc e.graph)
  have contacts := table.slots actual edit old e.graph e.placement ready rim search replay logic
  have live : LiveGraph x root base placed tab := by
    rw [←c.read.rootAt]
    exact ⟨e.graph,e.placement,contacts,origins,hits⟩
  obtain ⟨order,stored,events⟩ := Records.order c actual edit
  rw [←ok.fresh] at order stored
  have plain : ∀ d i dir, x.jump d i dir = none := by
    rw [jump]
    exact Cleared.plan_none c actual edit nil
  obtain ⟨slabs,paid⟩ := Records.redeem_before q c edit search a'.left a'.right a'.join logic
    west east ok.fresh bound (Records.reserve q c edit search a'.join west east ok.fresh price)
  refine ⟨⟨c,0,elapsed+1+(work+1+(q.time+1+m)),u',w,
    ⟨a'.join,a'.dst,Finish.saved job,job.ext,handoff (p:=c.plan) left right order,c.read.rootAt,events,a'.core,a'.tracks,
      a'.tape,x,base,placed,tab,mounted,e.placement,contacts,setup,start,local_,live,logic,
      geo.guard,geo.renewal.tags,geo.renewal.history,vac,plain,clean,mask,west,east,slabs,?_,
      plan.energy,plan.order,(fun ready => plan.schedule ready),fc.firm (Indexing.sound_pass q.pass)⟩,
    by simpa only [Context.original_registers] using a'.commit,accept,v,n,ev,ok,right,rfl,?_⟩,rfl⟩
  · exact le_trans (by unfold P indexed; omega) paid
  rw [Nat.zero_add]
  exact entry

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
