module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerProjection
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerColumns
import Mathlib.Tactic

/-! Read each contact and source slot on the final heap as a slot of the projected archive. -/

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


variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}
open IndexedHull (before_poke)
open DisjointCoreCreate.Incident (Read)
open SpineCore.Init.Ends

open DisjointCoreCreate
open Indexing.OwnerPorts
variable {a'} {t : IncidentTable}
private theorem patch_ref (post : a'.Ledger t) (j : Fin 4) {o : OwnerRec}
    (m : o ∈ a'.patches) : vertex j o ∈ job.data.all := by
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
  apply post.refs _ ((zipped a'.alloc.writes).2 _ mp).1
  fin_cases j <;> simp [Job.ends,Job.owner,vertex]

theorem Ledger.slots (post : a'.Ledger t)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : Graph x c.plan.hull.root base)
    (layout_ : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u')
    (search : Bridge.Searches job events div) (replay : a'.Replayed x tags)
    (logic : BareLogical x J G u') :
    ∀ v ∈ x.all, OwnerSlots x v (tab v) := by
  intro v mv
  have fc := replay.data
  have cur := mv
  rw [fc.projection.all] at mv
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mv
  apply slots_of
  intro j n
  have owners' := a'.patches_sub edit search fc
  let os := owners job.data ++ a'.patches
  have covered (o) (mo : o ∈ os) : Incident.owner tags o ∈ owners x :=
    (owners' _).mpr ⟨_,mo,rfl⟩
  have active (o) (mo : o ∈ os) : Relabel.loc tags (vertex j o) ∈ x.all := by
    rw [←project]
    exact Indexing.OwnerPorts.mem graph (covered _ mo) _
  have inj (o) (mo : o ∈ os) (p) (mp : p ∈ os)
      (eq : (vertex j o).addr = (vertex j p).addr) : o.addr = p.addr := by
    have same := graph_inj graph (active _ mo) (active _ mp) eq
    rw [←project,←project] at same
    have sync := Indexing.OwnerPorts.unique graph logic (covered _ mo) (covered _ mp) same
    have eq := congrArg OwnerRec.addr sync
    exact eq
  have refs (o) (mo : o ∈ a'.patches) :
      (t (vertex j o)).addr = (t z).addr ↔ (vertex j o).addr = z.addr := by
    have m := patch_ref post j mo
    exact ⟨fun e => congrArg Loc.addr ((layout_unique actual edit post.loc).1 _ m _ mz e),
      fun e => congrArg (fun a => (t a).addr) (address_inj job m mz e)⟩
  have recorded : a'.run.base.lookup (a'.newTab tags (Relabel.loc tags z)).addr =
      some (incidentRow (DisjointCoreBack.assigned t c.plan.jobs a'.ids z)) := by
    rw [newTab,fc.projection.mapped_eq _ mz,
      (ptr_of_located a'.loc mz).eq (ptr_of_located post.loc mz)]
    exact post.now z mz
  have eq := replay.contacts actual edit old graph layout_ ready rim cur recorded
    (show (Fin.castAdd 6 j).val < 4 from j.isLt)
  rw [←ptr,eq,ptr]
  have read := assigned_slots j a'.patches t z (owners job.data)
    (inherited actual edit post.loc post.prior mz j) refs inj n
  rw [show DisjointCoreBack.assigned t c.plan.jobs a'.ids =
    a'.patches.foldl IncidentTable.assign t by rw [patches,List.foldl_map];rfl,read]
  constructor
  · rintro ⟨o,mo,e,rfl⟩
    refine ⟨_,covered _ mo,?_,rfl⟩
    rw [project]
    exact graph_inj graph (active _ mo) cur e
  rintro ⟨o,mo,eq,rfl⟩
  obtain ⟨p,mp,rfl⟩ := (owners' _).mp mo
  rw [project] at eq
  have old := congrArg Loc.addr eq
  exact ⟨_,mp,old,rfl⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
