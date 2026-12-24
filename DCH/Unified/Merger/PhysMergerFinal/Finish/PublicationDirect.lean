module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationDone
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationBook
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationCuts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerReal
import Mathlib.Tactic

/-! Derive the physical hit layout and the logical publication package from the projected graph and incident records. -/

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

namespace Block
open Retiring

open DisjointCoreCreate.Relabel (Links)
variable {M : ℕ} {r : Frame (A M)}
  {q : Routed r y events div initial final s a elapsed work} {z : Lookup M}
  {c : Records q} {a' : Body q c}
  {tags : Links} {x : Data} {tab : IncidentTable}
  {base placed : Heap} {D : Directory} {u' : Name} {w : SpineBack.Window}
  {k n α γ m A' total : ℕ} {v : Fin M → Word}


structure Evidence {ctx : Context q} {c : Records q ctx} (a' : Body q c) (D : Directory) (x : Data) (w : SpineBack.Window)
    (base placed : Heap) (tab : IncidentTable) (action : Repair.Suite)
    (bank : Repair.Notes := regs q ∘ Repair.serviceSlot) : Prop where
  graph : Graph x c.plan.hull.root base
  placement : Placement base placed x.all.toFinset tab
  incoming : ∀ u', IndexedHull.Names x J G u' →
    IndexedHull.Updated job.x x c.win D I J K G p u u' →
    ∃ setup : Repair.Prepared x tab w J G root placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core),
      setup.code = action ∧ MaskData job x setup.masks ∧ setup.accepts bank

theorem Evidence.publish {action : Repair.Suite} (e : Evidence a' D x w base placed tab action)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (free : job.x.Unanchored) (nil : ∀ d i dir, job.x.jump d i dir = none)
    (old : SpineFront.HistoricalTips job.x I K b) (search : Bridge.Searches job events div)
    (prior : AtView D root I K u k h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags)
    (geo : Body.Geometry job x tags)
    (density : ∀ᶠ t in levels, SpacingAt t (painted t J G) x)
    (clean : DisjointCoreCreate.Boundaries x) (firm : FirmTrees job.x)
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
    ∃ packet_ : Published (indexed α γ) D ((indexed α γ).pricing.balance I K job.x)
      A' total q z, packet_.pub.setup.code = action := by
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
  have logic := mounted.logical_of_renewal a'.join.joined edit (before job).logical.cert
    (.inr (geo.renewal.complete density)) hits full
  obtain ⟨oldTab,table⟩ := a'.ledger actual edit
  have origins := replay.origins actual edit old e.graph e.placement ready rim logic.bare
    (table.carry actual edit fc e.graph)
  have contacts := table.slots actual edit old e.graph e.placement ready rim search replay logic.bare
  let img : a'.Image D x tags u' w base placed tab :=
    ⟨e.graph,book,geo.partners,geo.span,geo.marks,slots,origins,contacts,e.placement,setup⟩
  exact img.publish actual edit free nil old search prior packet fc rim (geo.renewal.complete density) geo.guard
    clean firm start local_ left right west east ev ok bound price mask accept entry

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
