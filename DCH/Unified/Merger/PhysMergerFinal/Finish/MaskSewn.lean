module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneSewn
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskTrack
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
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}



def TagRead (a' : Body q c) :=
  ∀ d, ∀ v ∈ job.data.lane d, ∀ r, job.ext.lookup v.addr = some r →
    (r 7 = optPtr v.shortcut ∨ r 7 = .scalar 1) →
    ∃ m, a'.dst.lookup v.addr = some m ∧ m 7 = r 7

theorem Replayed.tag_equal (replay : a'.Replayed x tags)
    (raw : Raw x c.plan.hull.root tab (a'.sewn D name)) (pass : TagRead a')
    (d : Bool) (v : Loc) (mv : v ∈ job.data.lane d) :
    scalarTag (a'.sewn D name) v.addr ↔ scalarTag job.ext v.addr := by
  obtain ⟨_,⟨row,rd,_,mark⟩,_⟩ := (job.post.live _ _ mv).2
  obtain ⟨m,lm,flag⟩ := pass d v mv row rd (mark.imp_right And.left)
  have n := inAll mv
  have addr : v.addr ∈ x.all.map Loc.addr := by
    rw [replay.data.projection.all,List.map_map]
    exact List.mem_map.mpr ⟨_,n,rfl⟩
  have free : v.addr ≠ c.win.root := by
    intro eq
    exact raw.head_free (eq ▸ (show v.addr ∈ x.bodyIds by simp [Data.bodyIds,Data.ids,addr]))
  have start := (a'.core_read (Finmap.mem_keys.mp (core_locator raw addr))).trans lm
  have f : Hull.Field (a'.sewn D name) v.addr 7 (m 7) :=
    (Hull.Field.sew (h:=a'.core) (w:=m 7) ⟨_,start,rfl⟩
      (fun _ _ => ⟨.inr (by decide),.inr (by decide)⟩)).keep (.inl free)
  obtain ⟨_,lk,e⟩ := f
  simp [scalarTag,lk,rd,e,flag]

end Body
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
