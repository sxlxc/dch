module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Distinct
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Results
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Available
import Mathlib.Tactic

/-! Charge all departures of the physical queue to the actual published ledger. -/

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
variable {q : Block.Routed r y events div initial final s a elapsed work} {c : Block.Records q}
namespace Body
variable (a' : Body q c)




open GuardWindow.Queue (departures)
open TaggedLane (Tagged)
variable {u' : Name} {A : Inputs}

include a'
theorem owner_model (fc : Predict q c a'.ids x tags)
    (cert : BareCertificate τ A x) (j : Job) (m : j ∈ c.plan.jobs) :
    (j.owner 0).canonical τ A ∧ endpoint τ j ∈ (initialBridges A.left A.right).1 := by
  obtain ⟨i,_,_,mem⟩ := a'.prefixed fc m
  let z := DisjointCoreCreate.Incident.site tags (j.site.assign (j.owner i))
  have mz : z ∈ x.archive j.site.polarity := by rw [fc.archive]; exact List.mem_append_left _ mem
  have own : z.owner = some (DisjointCoreCreate.Incident.owner tags (j.owner i)) := rfl
  have valid := cert.sources z (both_mem mz) (DisjointCoreCreate.Incident.owner tags (j.owner i)) own
  exact ⟨valid,cert.bridges.mem_iff.mp
    (List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨z,both_mem mz,own⟩,rfl⟩)⟩

theorem departures_le (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (rec_ : Cost.Recorded (Repair.words (logWords q)) job.x job.lo job.a.pivot job.hi)
    (fc : Predict q c a'.ids x tags) (logical : BareLogical x J G u') :
    ∀ᶠ τ in levels, ∀ first : First a (middle r) elapsed τ,
      (departures a'.join.qs a'.join.rs).length ≤ 364 * Traversal.available first x := by
  have meter : Cost.Meter c.plan a'.join.words a'.join.qs a'.join.rs := a'.join.meter
  rw [a'.words] at meter
  rcases meter with blank|⟨patched,phy,put,_,hits,resolved⟩
  · have bad := rec_.nodes.center
    rw [blank] at bad;contradiction
  obtain ⟨_,_,old⟩ := job.post.slab
  obtain ⟨_,lay⟩ := HistoricalLayout.of_slab old
  have tag : ∀ d, Tagged c.plan.frame (job.data.lane d) ((plain job.data).jump d) := a'.prepared.tracks.lane
  have nd : (job.data.all.map Loc.node).Nodup := by
    rw [Data.all,List.map_append,List.nodup_append]
    exact ⟨(tag _).nd,(tag _).nd,fun i m _ n e => a'.prepared.tracks.apart false true (by decide) m (e.symm ▸ n)⟩
  have label : Cost.Labelled job.data :=
    Cost.labelled fun d _ m => (Start.Ticket.lane_side (job.post.lanes d) m).1
  have seen : Cost.Seen job.x job.data job.lo job.a.pivot job.hi phy := by
    have empty : ∀ d i dir, (plain job.data).jump d i dir = none := Cleared.after actual edit nil
    exact (rec_.seen lay (plain_model job) edit nd tag empty put).transport resolved.nodes
  have rows : ∀ e ∈ c.plan.events, e.row 0 = e.row 8 ∧ e.row 1 = e.row 9 := by
    intro e me
    have batch := q.selected.batch
    have mem : e ∈ q.selected.items.map CrossingWire.Item.event := by
      rw [batch.after_.originals.1];exact me
    obtain ⟨point,mp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,_,_,_,fields,_⟩ := batch.marks _ mp
    rw [fields]; exact ⟨rfl,rfl⟩
  obtain ⟨_,table,_⟩ := a'.prepared.wire.indexed
  have each := seen.results lay job.post.model edit old.near old.pivot nd label resolved.found hits
    (resolved.represents rows a'.prepared.wire.assignments) (fun _ m => (table.jobs _ m).1)
  obtain ⟨_,_,_,live,_⟩ := old.input
  filter_upwards [each,logical.geometry] with τ results fresh
  obtain ⟨pad,cert,_⟩ := fresh
  obtain ⟨distinct,paid⟩ := a'.distinct fc pad.legal cert
  have rates := results fun j m =>
    ⟨(a'.owner_model fc cert j m).1,(a'.owner_model fc cert j m).2,paid j m⟩
  have cap := Cost.total live.graph old.logical hits distinct rates (marks τ job.x) (marks τ x)
  intro first
  change _ ≤ 14 * (((DisjointCoreFront.packet flip b xs).map (TaggedPoint.eval τ)).length +
    26 + (Traversal.losses first x).card) at cap
  rw [List.length_map,DisjointCoreFront.packet,List.length_map] at cap
  unfold Traversal.available Traversal.allowance DisjointCoreBack.units
  omega

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
