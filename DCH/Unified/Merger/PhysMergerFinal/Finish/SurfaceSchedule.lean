module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceBranch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWholeRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseClosed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseInitial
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
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}


open Set Historical Overlay GuardIndex PhysMergerStep

open SpineCore.Init

/-- The data retained by a settlement before spacing is established. -/
structure PlannedSweep (_q : Routed r y events div initial final s a elapsed work)
    (x : Data) (w : SpineBack.Window) : Prop where
  energy : Fuse.energy x ≤ Fuse.energy job.x + xs.length
  order : spine x = w.sites.full
  schedule : ∀ {name : Name} {root' : ℕ} {core : Heap}, Fuse.Ready J G name root' x core →
    Fuse.ScheduleOK J G job.x x w.sites.mid

theorem tracked_before (logic : BareLogical x J G name) :
    ∀ᶠ τ in levels, (painted τ J G).Legal ∧ ∀ d, Fuse.Tracked x (painted τ J G) τ d := by
  filter_upwards [logic.geometry] with t facts
  obtain ⟨pad,cert,_⟩ := facts
  refine ⟨pad.legal,?_⟩
  intro d
  have geo := cert.directions d
  have len := logic.cuts d
  rw [←List.length_map (f:=Loc.eval t),geo.source] at len
  refine ⟨⟨len,geo.valid,geo.active,geo.apart⟩,geo.source,?_,geo.strictLocal⟩
  intro u mu w ev v mv mark
  obtain ⟨_,eq,above⟩ := (geo.owners _ mv _ mu).mp mark
  cases Option.some.inj (eq.symm.trans ev)
  have inside : v.eval t ∈ upperClosure ((painted t J G).side d).toFinset := by
    apply subset_upperClosure
    rw [Finset.mem_coe,List.mem_toFinset,←geo.source]
    exact List.mem_map_of_mem mv
  obtain ⟨y,le,mem⟩ := inside
  exact ⟨y,above.le.trans le,mem⟩

theorem planned_window (sw : w.sites = slice q us vs)
    (ord : spine (a'.currentData us vs rim) = (slice q us vs).full)
    (plan : ∀ {g₀ g₁}, SpineOverlay (a'.currentData us vs rim) g₀ g₁ →
      Crossings (a'.currentData us vs rim) →
      ∀ᶠ t in levels, Fuse.Planned t (painted t J G) job.x (a'.currentData us vs rim)
        (Fuse.jobs (slice q us vs).mid)) :
    PlannedSweep q (a'.currentData us vs rim) w := by
  refine ⟨Fuse.energy_result q c _ _ _ _ rim,by rw [sw];exact ord,?_⟩
  intro name root' core ready
  obtain ⟨_,_,_,_,ov⟩ := ready.graph
  rw [sw]
  filter_upwards [tracked_before ready.logic,plan ov ready.crossings] with τ h p
  exact ⟨h.1,h.2,p⟩

theorem Snapshot.settle_planned (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (ord : spine (a'.currentData us vs rim) = (slice q us vs).full)
    (stable : SavedColumns q (a'.currentData us vs rim) us vs)
    (fill : Fills q (a'.currentData us vs rim) (slice q us vs).mid)
    (closed : StartColumn job (a'.currentData us vs rim) (slice q us vs))
    (paid : FundedSweep q (a'.currentData us vs rim) γ)
    (plan : ∀ {g₀ g₁}, SpineOverlay (a'.currentData us vs rim) g₀ g₁ →
      Crossings (a'.currentData us vs rim) →
      ∀ᶠ t in levels, Fuse.Planned t (painted t J G) job.x (a'.currentData us vs rim)
        (Fuse.jobs (slice q us vs).mid)) :
    ∃ stage : Settlement a' D (onHand M b) γ, PlannedSweep q stage.x stage.w := by
  obtain ⟨w,sw,spans,limit,iv,active⟩ := sn.window s cut ord (originLimit b a.left)
  obtain ⟨live,logic⟩ := sn.graph s cut
  obtain ⟨l,r,_⟩ := slice_ports q cut sw
  obtain ⟨west,east⟩ := span_addr c spans
  have order : spine (a'.currentData us vs rim) = w.sites.full := by rw [sw,ord]
  have owners := sn.owners s cut (sn.circuit s cut sw) sw order (by rw [sw]; exact fill)
  obtain ⟨base,placed,proof⟩ := sn.evidence s cut sw spans limit order iv active stable owners
  obtain ⟨v,run,provided⟩ := s.on_hand iv.clear limit (by rw [sw];rfl)
  refine ⟨⟨a'.currentData us vs rim,w,relabel q,base,placed,a'.nextTable,proof,sn.fc,sn.geo,sn.clean,
    s.starts live.graph rfl limit (by rw [sw];exact closed),active.local,sn.jump,l,r,
    west,east,v,1,run,provided,?_⟩,planned_window sw ord plan⟩
  apply a'.charges s.built s.edit s.nil s.words sn.fc logic
  filter_upwards [paid] with τ ok
  obtain ⟨first,d,kept,bill⟩ := ok
  exact ⟨first,d,kept,bill,by simp [iv.clear]⟩

theorem Surface.closed_planned (s : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (opt : Economy q) (closed : ClosedFaces job) :
    Predictable q c ∧ ∀ a' : Body q c, ∃ stage : Settlement a' D (onHand M b) 1, PlannedSweep q stage.x stage.w := by
  have view (g : Heap) (ids : List ℕ) {base : Heap} (alloc : Alloc q c base ids)
      (rim : List Loc) {name : Name}
      (updated : IndexedHull.Updated job.x
        (result q c ids g (Outlook.side us) (Outlook.side vs) rim) c.win D I J K G p u name)
      (visible : ∀ᶠ t in levels, rim.map (Loc.eval t) = (painted t J G).visible) :
      Display (result q c ids g (Outlook.side us) (Outlook.side vs) rim) J G :=
    Assemble.display q c ids g _ _ rim alloc s.clean s.edit s.search s.guards updated.1 visible
      (tiles_closed q c ids g us vs rim alloc s.clean s.edit s.search cut closed)
  refine ⟨s.predictable (pre:=Outlook.side us) (post:=Outlook.side vs)
    (fun g ids alloc rim _ _ updated visible => view g ids alloc rim updated visible),?_⟩
  intro a'
  obtain ⟨rim,u',names,updated,visible⟩ := hull q c a'.ids a'.join.t.heap
    (Outlook.side us) (Outlook.side vs) s.edit D
  have sn := s.snapshot (a':=a') (view _ _ a'.alloc rim updated visible) names updated visible
  have bands := sn.slabTiling s cut closed
  obtain ⟨ord,stable,start⟩ := sn.retiled s cut closed bands (s.head closed)
  refine sn.settle_planned s cut ord stable (sn.fills s cut bands) start (sn.charge s cut opt) ?_
  intro g₀ g₁ ov cross
  exact Fuse.planned_closed s cut closed ov ord cross

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
