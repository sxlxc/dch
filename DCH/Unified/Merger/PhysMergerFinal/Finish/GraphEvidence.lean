module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationDirect
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphPlacement
import Mathlib.Tactic

/-! Recover the graph and the incident table before calling the publication program. -/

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

open GraphRows

private theorem aligned_interval {v v' : TieBookWrapper.Data} {ps : List Point}
    {win : Hull.Window} (nd : (x.hull.map Loc.addr).Nodup)
    (tr : IndexedHull.Interval win v ps x) (tr' : IndexedHull.Interval win v' ps x) :
    win.heap v ps h = win.heap v' ps h := by
  have split {ns : List ℕ} (clean : ns.Nodup) {a b c d : List ℕ} {i : ℕ}
      (one : ns = a ++ i::b) (two : ns = c ++ i::d) : a = c ∧ b = d := by
    have size {l r : List ℕ} (e : ns = l ++ i::r) : ns.idxOf i = l.length := by
      rw [e] at clean ⊢
      have off : i ∉ l := fun m => (List.nodup_append.mp clean).2.2 _ m _ List.mem_cons_self rfl
      rw [List.idxOf_append_of_notMem off,List.idxOf_cons_self,Nat.add_zero]
    obtain ⟨e,q⟩ := List.append_inj (one.symm.trans two) ((size one).symm.trans (size two))
    exact ⟨e,(List.cons.inj q).2⟩
  obtain ⟨a,b,e⟩ := tr
  obtain ⟨c,d,f⟩ := tr'
  have same := (split nd e f).2
  rw [e] at nd
  have m := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  have ids := (split m rfl same).1
  rw [Hull.Window.heap,Hull.Window.heap,Hull.Window.edges,Hull.Window.edges,ids]

theorem evidence_of_prepared {ctx : Context q} {c : Records q ctx} {a' : Body q c}
    {bank : Repair.Notes} {aux : Heap} {action : Repair.Suite} (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (search : Bridge.Searches job events div)
    (fc : Predict q c a'.ids x tags) (geo : Body.Geometry job x tags ctx.bg)
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u')
    (raw : Raw x c.plan.hull.root tab aux)
    (parts : Pieces x (GraphRows.body x aux))
    (setup : ∃ service : Repair.Prepared x tab w J G root
        (GraphRows.placed x c.plan.hull.root tab aux)
        (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core),
        service.code = action ∧ MaskData job x service.masks ∧ service.accepts bank) :
    ∃ base placed, Evidence a' D x w base placed tab action bank := by
  let k := aux
  obtain ⟨service,accepted⟩ := setup
  have incoming := service.restored
  have fresh : c.plan.hull.root ∉ GraphRows.body x k := by
    rw [← Finmap.mem_keys,parts.cover,List.mem_toFinset]
    exact raw.head_free
  have extension : SymbolicCreate.HeapSub (GraphRows.body x k) (GraphRows.base x c.plan.hull.root k) := by
    intro i r lk
    have ne : i ≠ c.plan.hull.root := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
    exact (Finmap.lookup_insert_of_ne _ ne).trans lk
  have shell : Body.FrameRows x c.plan.hull.root (GraphRows.base x c.plan.hull.root k) :=
    ⟨fun d => (parts.lanes d).extend extension,raw.unique,Raw.base_keys,parts.hull⟩
  have replay := a'.replayed actual edit search fc
  have layout := raw.placement
  have read : a'.Slots x tags tab := ⟨replay.addresses_frame actual edit old shell layout incoming,
    fun q m => ⟨_,replay.locators_frame actual edit old shell layout incoming rim q m,
      fun _ _ => rfl⟩,a'.cut_hits_frame actual edit old shell layout incoming⟩
  have idx := fc.index ctx.sound (Indexing.old_index job).1 geo.span
  have graph := (parts.assemble idx (replay.hits read).1 geo.partners).mount fresh
  refine ⟨_,_,graph,layout,?_⟩
  intro u'' _ next
  have eq : c.plan.hull.heap (values D J G u'') (delivered I J p) a'.core =
      c.plan.hull.heap (values D J G u') (delivered I J p) a'.core :=
    aligned_interval parts.simple next.2.2.2.1 rim.2.2.2.1
  rw [eq]
  exact ⟨service,accepted⟩

theorem evidence (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (search : Bridge.Searches job events div)
    (fc : Predict q c a'.ids x tags) (geo : Body.Geometry job x tags)
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u')
    (raw : Raw x c.plan.hull.root tab
      (w.clean (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)))
    (parts : Pieces x
      (GraphRows.body x (w.clean (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core))))
    (mask : MaskData job x (fun _ => False)) (clear : ∀ d, w.dirty d = [])
    (incoming : Incoming x tab w J G root
      (GraphRows.placed x c.plan.hull.root tab
        (w.clean (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)))
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)) :
    ∃ base placed, Evidence a' D x w base placed tab (Repair.idle clear incoming).code := by
  exact evidence_of_prepared actual edit old search fc geo rim raw parts
    ⟨Repair.idle clear incoming,rfl,mask,trivial⟩

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
