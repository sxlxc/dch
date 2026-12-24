module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBefore
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOverlay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationBook
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationCuts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerReal
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClearJumps
import Mathlib.Tactic

/-! Recover the live graph and its logical certificate before assigning the new column pins. -/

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
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
variable {key : ℕ}

theorem Replayed.live (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab g)
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (parts : Pieces x (GraphRows.body x g))
    (incoming : Restored x (GraphRows.placed x c.plan.hull.root tab g) (a'.sewn D name))
    (names : IndexedHull.Names x J G name)
    (prior : AtView D root I K u key h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags) (geo : Body.Geometry job x tags ctx.bg)
    (perm : ∀ d, (History.plain x d).Perm (DisjointCoreCreate.Archive.ordinary (x.archive d)))
    (jump : x.jump = installed c.plan.jumps c.plan.jobs)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (search : Bridge.Searches job events div) :
    LiveGraph x c.plan.hull.root (GraphRows.base x c.plan.hull.root g)
      (GraphRows.placed x c.plan.hull.root tab g) tab ∧ BareLogical x J G name := by
  let k := g
  have fresh : c.plan.hull.root ∉ GraphRows.body x k := by
    rw [← Finmap.mem_keys,parts.cover,List.mem_toFinset]
    exact raw.head_free
  have extension : SymbolicCreate.HeapSub (GraphRows.body x k) (GraphRows.base x c.plan.hull.root k) := by
    intro i r lk
    have ne : i ≠ c.plan.hull.root := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
    exact (Finmap.lookup_insert_of_ne _ ne).trans lk
  have shell : Body.FrameRows x c.plan.hull.root (GraphRows.base x c.plan.hull.root k) :=
    ⟨fun d => (parts.lanes d).extend extension,raw.unique,Raw.base_keys,parts.hull⟩
  have layout := raw.placement
  have read : a'.Slots x tags tab := ⟨replay.addresses_frame actual edit old shell layout incoming,
    fun q m => ⟨_,replay.locators_frame actual edit old shell layout incoming rim q m,
      fun _ _ => rfl⟩,a'.cut_hits_frame actual edit old shell layout incoming⟩
  have idx := fc.index ctx.sound (Indexing.old_index job).1 geo.span
  have graph := (parts.assemble idx (replay.hits read).1 geo.partners).mount fresh
  have vac : x.Unanchored := parts.free
  have book := a'.catalog edit fc vac graph names jump
    (Cleared.owned (Cleared.plan_none c actual edit nil)) geo perm
  have mounted : Mounted D I J K G p u name c.plan x (GraphRows.base x c.plan.hull.root k) := by
    obtain ⟨_,names,_,trace,arcs⟩ := rim
    refine ⟨graph,names,arcs,book,Predict.base_rows fc prior graph packet,
      trace,?_,geo.partners,fc.index ctx.sound (Indexing.old_index job).1
        geo.span,Or.inr vac,geo.marks⟩
    obtain ⟨left,right,eq⟩ := trace
    rw [eq]
    let is := c.win.pre :: (Hull.ids (values D J G name) (delivered I J p) ++ [c.win.post])
    have sub : is.Sublist (left ++ (is ++ right)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    simpa only [is,List.cons_append,List.append_assoc,List.nil_append] using! sub
  obtain ⟨hits,full⟩ := replay.hits read
  have logic := mounted.before_renewal a'.join.joined edit
    (geo.renewal.facts.and geo.renewal.strict) hits full
  obtain ⟨oldTab,table⟩ := a'.ledger actual edit
  have origins := replay.origins actual edit old graph layout incoming rim logic
    (table.carry actual edit fc graph)
  have contacts := table.slots actual edit old graph layout incoming rim search replay logic
  exact ⟨⟨graph,layout,contacts,origins,hits⟩,logic⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
