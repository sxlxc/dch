module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Surface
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
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)




open GuardWindow.Queue (departures)
open TaggedLane (Tagged)
variable {u' : Name} {A : Inputs}
open SpineFront

include a'
open CrossingWire (sideSites Item)
variable {j : Job}

private theorem wing_owner_assigned (m : j ∈ c.plan.jobs) :
    ∃ i ∈ a'.ids, j.Written a'.run.base i ∧
      allocated c.plan.jobs a'.ids j.site = j.site.assign (j.owner i) := by
  obtain ⟨j',mj,i,mi,site,write,eq⟩ := a'.alloc.assignment (z:=j.site) ⟨_,m,rfl⟩
  have same : j' = j := List.inj_on_of_nodup_map a'.prepared.wire.unique mj m
    (congrArg SiteData.addr site)
  subst j'
  exact ⟨_,mi,write,eq⟩

theorem wing_prefixed (_fc : Predict q c a'.ids x tags) (m : j ∈ c.plan.jobs) :
    ∃ i ∈ a'.ids, j.Written a'.run.base i ∧
      DisjointCoreCreate.Incident.site tags (j.site.assign (j.owner i)) ∈
        prefixRows c.plan a'.ids ctx.items (sta q) ctx.rows b tags j.site.polarity := by
  obtain ⟨i,mi,wr,eq⟩ := a'.wing_owner_assigned m
  refine ⟨i,mi,wr,?_⟩
  rw [←eq]
  apply List.mem_map_of_mem
  apply List.mem_append_right
  apply List.mem_map_of_mem
  have match_ : c.plan.jobs.map Job.site = ctx.items.map Item.site :=
    job_sites ctx.batch.order _
  have member : j.site ∈ ctx.items.map Item.site := match_ ▸ List.mem_map_of_mem m
  obtain ⟨it,mem,site⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨it,List.mem_filter.mpr ⟨mem,by simp [site]⟩,site⟩


omit a' in
private theorem wing_disjoint_edges {pre old : Bool → List SiteData}
    (arc : ∀ d, x.archive d = pre d ++ old d)
    (nd : (edgesOf τ x.both).Nodup) (d e : Bool) :
    ∀ a ∈ edgesOf τ (pre d), ∀ b ∈ edgesOf τ (old e), a ≠ b := by
  simp only [edgesOf,Data.both,arc,List.filterMap_append,List.map_append,List.nodup_append] at nd
  cases d <;> cases e
  · exact nd.1.2.2
  · exact fun _ a _ b eq => nd.2.2 _ (List.mem_append_left _ a) _ (List.mem_append_right _ b) eq
  · exact fun _ a _ b eq => nd.2.2 _ (List.mem_append_right _ b) _ (List.mem_append_left _ a) eq.symm
  exact nd.2.1.2.2


theorem wing_distinct (fc : Predict q c a'.ids x tags)
    (legal : A.Legal) (cert : BareCertificate τ A x) :
    (c.plan.jobs.map (endpoint τ)).Nodup ∧
    ∀ j ∈ c.plan.jobs, Cost.ChargedEdge job.x job.lo job.a.pivot job.hi τ (endpoint τ j) := by
  have nd : (edgesOf τ x.both).Nodup :=
    cert.bridges.nodup_iff.mpr (List.Nodup.of_map _ (bridge_contacts legal false))
  let pref (d) := prefixRows c.plan a'.ids ctx.items (sta q) ctx.rows b tags d
  let prior (d) := refresh tags (ctx.bg.stock d)
  have arc : ∀ d, x.archive d = pref d ++ prior d := fc.archive
  have member (j) (m : j ∈ c.plan.jobs) :
      ∃ i, j.Written a'.run.base i ∧
        DisjointCoreCreate.Incident.owner tags (j.owner i) ∈ DisjointCoreFront.owners x ∧
        endpoint τ j ∈ edgesOf τ (pref j.site.polarity) := by
    obtain ⟨i,_,wr,mem⟩ := a'.wing_prefixed fc m
    have mx : DisjointCoreCreate.Incident.site tags (j.site.assign (j.owner i)) ∈ x.archive j.site.polarity :=
      (arc _).symm ▸ List.mem_append_left _ mem
    exact ⟨i,wr,List.mem_filterMap.mpr ⟨_,both_mem mx,rfl⟩,
      List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,rfl⟩⟩
  constructor
  · have inj : Set.InjOn (OwnerRec.edge τ) (↑(DisjointCoreFront.owners x).toFinset : Set OwnerRec) := by
      intro u m v n eq
      exact List.inj_on_of_nodup_map nd (List.mem_toFinset.mp m) (List.mem_toFinset.mp n) eq
    have simple : (c.plan.jobs.map (fun j => j.site.addr)).Nodup := a'.prepared.wire.unique
    apply simple.of_map.map_on
    intro j m k n eq
    obtain ⟨i,jw,jo,_⟩ := member j m
    obtain ⟨u,kw,ko,_⟩ := member k n
    have same := inj (List.mem_toFinset.mpr jo) (List.mem_toFinset.mpr ko) eq
    have eqi : i = u := congrArg OwnerRec.addr same
    subst u
    have sites : j.site.addr = k.site.addr :=
      Word.ptr.inj (congrFun (Option.some.inj (jw.1.symm.trans kw.1)) 5)
    exact List.inj_on_of_nodup_map simple m n sites
  intro j m o mo eq
  by_contra off
  obtain ⟨z,n,own⟩ := List.mem_filterMap.mp (kept mo off)
  obtain ⟨d,mz⟩ : ∃ d, z ∈ job.data.archive d :=
    (List.mem_append.mp n).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have prev : o ∈ (ctx.bg.stock d).filterMap SiteData.owner := by
    rw [ctx.owners]
    exact List.mem_filterMap.mpr ⟨z,mz,own⟩
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp prev
  have old : o.edge τ ∈ edgesOf τ (prior d) := by
    refine List.mem_map.mpr ⟨DisjointCoreCreate.Incident.owner tags o,List.mem_filterMap.mpr
      ⟨_,List.mem_map_of_mem mz,?_⟩,rfl⟩
    simp [DisjointCoreCreate.Incident.site,own]
  obtain ⟨_,_,_,hit⟩ := member j m
  exact (wing_disjoint_edges arc nd _ _) _ hit _ old eq.symm


theorem wing_owner_model (fc : Predict q c a'.ids x tags)
    (cert : BareCertificate τ A x) (j : Job) (m : j ∈ c.plan.jobs) :
    (j.owner 0).canonical τ A ∧ endpoint τ j ∈ (initialBridges A.left A.right).1 := by
  obtain ⟨i,_,_,mem⟩ := a'.wing_prefixed fc m
  let z := DisjointCoreCreate.Incident.site tags (j.site.assign (j.owner i))
  have mz : z ∈ x.archive j.site.polarity := by rw [fc.archive]; exact List.mem_append_left _ mem
  have own : z.owner = some (DisjointCoreCreate.Incident.owner tags (j.owner i)) := rfl
  have valid := cert.sources z (both_mem mz) (DisjointCoreCreate.Incident.owner tags (j.owner i)) own
  exact ⟨valid,cert.bridges.mem_iff.mp
    (List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨z,both_mem mz,own⟩,rfl⟩)⟩

theorem wing_departures_le (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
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
    have batch := ctx.batch
    have mem : e ∈ ctx.items.map CrossingWire.Item.event := by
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
  obtain ⟨wing_distinct,paid⟩ := a'.wing_distinct fc pad.legal cert
  have rates := results fun j m =>
    ⟨(a'.wing_owner_model fc cert j m).1,(a'.wing_owner_model fc cert j m).2,paid j m⟩
  have cap := Cost.total live.graph old.logical hits wing_distinct rates (marks τ job.x) (marks τ x)
  intro first
  change _ ≤ 14 * (((DisjointCoreFront.packet flip b xs).map (TaggedPoint.eval τ)).length +
    26 + (Traversal.losses first x).card) at cap
  rw [List.length_map,DisjointCoreFront.packet,List.length_map] at cap
  unfold Traversal.available Traversal.allowance DisjointCoreBack.units
  omega

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
