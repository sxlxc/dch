module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentTargets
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

open SpineCore.Init SpineCore.Init.Cross OwnerPatch
open TieBookWrapper (Row)
variable {o v : OwnerRec} {base placed : Heap} {tab : IncidentTable}

variable {dest : OwnerPatch.Map}

theorem Snapshot.fresh_hit (sn : Snapshot a' D x name) (s : Surface D k q c)
    (circuit : PinCourse.Circuit x (a'.sewn D name) w) (ord : spine x = w.sites.full)
    (fill : Fills q x w.sites.mid)
    (orig : Origin job x (notes64 q) dest)
    (mo : o ∈ owners x) (d : Bool) (z : SiteData)
    (m : z ∈ a'.fresh (relabel q) d) (own : o ∈ z.owner)
    (quiet : ∀ high, ∀ z ∈ w.band.mid, Cross.target a'.nextTable high z ≠ some o.addr) :
    ∃ p, enabled (notes64 q) p ∧ dest p = o.addr := by
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp my with plain|hit
  · simp [Incident.site,fresh_free q d y plain] at own
  obtain ⟨j,mj,i,rfl⟩ := placed_owner q c a'.ids a'.alloc hit
  have e : Incident.owner (relabel q) (j.owner i) = o := Option.some.inj own
  subst o
  have sub : w.sites.full ⊆ x.both := by rw [←ord];exact (spine_scan x).sub
  obtain ⟨live,logic⟩ := sn.live s circuit sub
  obtain ⟨t,⟨first,⟨pass⟩,inside⟩,model⟩ := (fill.and (SpineBack.models_before logic)).exists
  rcases Assemble.origin q c pass model.pad mj i with ⟨dir,old,inc,l,r⟩|range
  · exact orig.hit dir old inc _ mo (show old.leftSrc.addr = j.a.addr from congrArg Loc.addr l)
      (show old.rightSrc.addr = j.b.addr from congrArg Loc.addr r)
  obtain ⟨cross,desc⟩ := model.describe mo
  obtain ⟨u,mu,hits⟩ := inside _ (range cross desc)
  have mem : u ∈ spine x := by simp [ord,Slice.full,mu]
  obtain ⟨side,eq⟩ := hit_site live logic model mo desc mem hits
  exact (quiet side u (by simp [Window.band,mu]) eq).elim

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
