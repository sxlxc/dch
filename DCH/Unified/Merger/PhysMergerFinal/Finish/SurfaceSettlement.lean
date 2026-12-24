module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceWindow
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceProgram
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceLookup
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinAll
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinEvidence
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Charges
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterPlan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskSettlement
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

open SpineCore.Init
variable {sites : Slice SiteData}

open Traversal

def SavedColumns (q : Routed r y events div initial final s a elapsed work)
    (x : Data) (us vs : List SiteData) :=
  ∀ᶠ t in levels, Preserved (Axis.columns t (painted t I K) job.x)
    (Axis.columns t (painted t J G) x) (Incident.site (relabel q)) (us ++ vs)

theorem Snapshot.evidence (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (sw : w.sites = slice q us vs)
    (parts : w.cuts = spans q) (limit : w.limit = originLimit b a.left)
    (ord : spine (a'.currentData us vs rim) = w.sites.full)
    (iv : PinCourse.Interval (a'.currentData us vs rim) w)
    (active : PinCourse.Exact (a'.currentData us vs rim) w J G)
    (stable : SavedColumns q (a'.currentData us vs rim) us vs)
    (owners : OwnerPatch.Plan (a'.currentData us vs rim) a'.nextTable (a'.sewn D name) w.band.mid
        (Repair.moreNotes (regs q ∘ Repair.serviceSlot))) :
    ∃ base placed, Evidence a' D (a'.currentData us vs rim) w base placed a'.nextTable
      (Repair.triple flip) := by
  obtain ⟨live,logic⟩ := sn.graph s cut
  have ret : PinCourse.Retained job (a'.currentData us vs rim) w q.selected.ls q.selected.rs us vs :=
    ⟨cut,by rw [sw];rfl,by rw [sw];rfl,fun _ => rfl⟩
  obtain ⟨track,mask⟩ := sn.safe_mask s live.graph logic parts ord limit
  have cover := PinCourse.covered s.edit (Excursion.keep q.selected.choice.lo q.selected.choice.hi)
    live.graph logic ret iv active stable
  have raw := sn.raw
  rw [← iv.clean (a'.sewn D name)] at raw
  obtain ⟨safe,pins⟩ := sn.replay.safe_pins s.built s.edit (s.old b) raw sn.updated iv cover
  exact evidence_of_pins s.built s.edit (s.old b) sn.raw sn.updated sn.parts
    (sn.circuit s cut sw) iv safe sn.names s.graph s.packet sn.fc sn.geo (Outlook.perm_plain _)
    sn.jump s.nil s.search track mask owners pins s.pins

def StartColumn (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (sites : Slice SiteData) :=
  ∀ᶠ t in levels, ∃ e : Slab t (frontSource job.post),
    ∀ z ∈ sites.mid.head?, z.polarity = !b ∧
      let cols := Axis.columns t (painted t J G) x
      e.w.faces.p.point.1 ≤ cols.lo z ∧ cols.lo z ≤ (job.lo.eval t).1

def FundedSweep (_q : Routed r y events div initial final s a elapsed work)
    (x : Data) (γ : ℕ) :=
  ∀ᶠ τ in levels, ∃ first : First a (middle r) elapsed τ,
    ∃ d : Passage first s y events div initial final work, Second.marked τ d.fresh ⊆ marks τ x ∧
      MergerCharges.TreeBill (archiveReserve d.fresh) x.reserve 1 (γ * Traversal.available first x)

theorem Snapshot.settle (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (ord : spine (a'.currentData us vs rim) = (slice q us vs).full)
    (stable : SavedColumns q (a'.currentData us vs rim) us vs)
    (fill : Fills q (a'.currentData us vs rim) (slice q us vs).mid)
    (closed : StartColumn job (a'.currentData us vs rim) (slice q us vs))
    (paid : FundedSweep q (a'.currentData us vs rim) γ) :
    Nonempty (Settlement a' D (onHand M b) γ) := by
  obtain ⟨w,sw,spans,limit,iv,active⟩ := sn.window s cut ord (originLimit b a.left)
  obtain ⟨live,logic⟩ := sn.graph s cut
  obtain ⟨l,r,_⟩ := slice_ports q cut sw
  obtain ⟨west,east⟩ := span_addr c spans
  have order : spine (a'.currentData us vs rim) = w.sites.full := by rw [sw,ord]
  have owners := sn.owners s cut (sn.circuit s cut sw) sw order (by rw [sw]; exact fill)
  obtain ⟨base,placed,proof⟩ := sn.evidence s cut sw spans limit order iv active stable owners
  obtain ⟨v,run,provided⟩ := s.on_hand iv.clear limit (by rw [sw];rfl)
  refine ⟨a'.currentData us vs rim,w,relabel q,base,placed,a'.nextTable,proof,sn.fc,sn.geo,sn.clean,
    s.starts live.graph rfl limit (by rw [sw];exact closed),active.local,sn.jump,l,r,
    west,east,v,1,run,provided,?_⟩
  apply a'.charges s.built s.edit s.nil s.words sn.fc logic
  filter_upwards [paid] with τ ok
  obtain ⟨first,d,kept,bill⟩ := ok
  exact ⟨first,d,kept,bill,by simp [iv.clear]⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
