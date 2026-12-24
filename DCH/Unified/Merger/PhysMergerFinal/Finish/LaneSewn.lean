module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RimBase
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RimLinks
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneLocator
import Mathlib.Tactic

/-! Stitch the replacement hull at the two neighbors and preserve the other locator fields. -/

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


theorem core_locator (raw : Raw x c.plan.hull.root tab (a'.sewn D name))
    (m : i ∈ x.all.map Loc.addr) : i ∈ a'.core.keys := by
  rw [← a'.core_keys D name,Finmap.mem_keys]
  exact raw.live (by simp [Data.ids,m])

theorem Replayed.sewn_locator
    (replay : a'.Replayed x (Excursion.tags q.selected.ls q.selected.rs))
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (a'.sewn D name))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (nd : (x.hull.map Loc.addr).Nodup)
    (mv : v ∈ job.data.lane d) (rd : job.ext.lookup v.addr = some row)
    (mark : row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1) :
    ∃ s, (a'.sewn D name).lookup v.addr = some s ∧
      (∀ j : Fin 10, j.val < 7 → s j = row j) ∧
      (s 7 = optPtr (DisjointCoreCreate.Relabel.loc
        (Excursion.tags q.selected.ls q.selected.rs) v).shortcut ∨ s 7 = .scalar 1) ∧
      x.hullLinks v (s 8) (s 9) := by
  have n := inAll mv
  obtain ⟨m,lm,persist,next⟩ := replay.locator actual edit old mv rd mark
  have addr : v.addr ∈ x.all.map Loc.addr := by
    rw [replay.data.projection.all,List.map_map]
    exact List.mem_map.mpr ⟨_,n,rfl⟩
  have free : v.addr ≠ c.win.root := by
    intro eq
    exact raw.head_free (eq ▸ (show v.addr ∈ x.bodyIds by simp [Data.bodyIds,Data.ids,addr]))
  have start := (a'.core_read (Finmap.mem_keys.mp (core_locator raw addr))).trans lm
  have before_ : if v.addr = u p then m 8 = .nil ∧ m 9 = .nil
      else job.x.hullLinks v (m 8) (m 9) := by
    obtain ⟨flip_,old⟩ := RimBase.after_front actual edit n
    split
    next e => simp +decide [persist,flip_ e,e]
    next ne =>
      obtain ⟨_,lk,links⟩ := old ne
      cases Option.some.inj (rd.symm.trans lk)
      simp +decide [persist,ne,links]
  have line : Hull.Line a'.core c.win.pre c.win.post (Hull.ids (values D J G name)
      (delivered I J p)) := by
    have sub := rim.2.2.2.1.sublist
    exact ⟨nd.sublist sub,fun i mi => core_locator raw (List.map_subset _ rim.1 (sub.subset mi))⟩
  obtain ⟨_,_,_,graph,_⟩ := (before job).physical
  obtain ⟨l,r,hull,⟨s,ls,es⟩,⟨t,lt,et⟩⟩ := IndexedHull.splice_links (w:=v)
    line rim c.read.old graph.graph.simple nd free before_ ⟨_,start,rfl⟩ ⟨_,start,rfl⟩
  cases Option.some.inj (ls.symm.trans lt)
  refine ⟨s,ls,?_,?_,by rw [es,et];exact hull⟩
  · intro j hj
    have f : Hull.Field (a'.sewn D name) v.addr j (m j) :=
      (Hull.Field.sew (h:=a'.core) (w:=m j) ⟨_,start,rfl⟩
        (fun _ _ => ⟨.inr (by omega),.inr (by omega)⟩)).keep (.inl free)
    obtain ⟨_,lk,e⟩ := f
    cases Option.some.inj (ls.symm.trans lk)
    exact e.trans ((persist j (by omega)).trans (ite_eq_right (by omega)))
  have f : Hull.Field (a'.sewn D name) v.addr 7 (m 7) :=
    (Hull.Field.sew (h:=a'.core) (w:=m 7) ⟨_,start,rfl⟩
      (fun _ _ => ⟨.inr (by decide),.inr (by decide)⟩)).keep (.inl free)
  obtain ⟨_,lk,e⟩ := f
  cases Option.some.inj (ls.symm.trans lk)
  rw [e]
  exact next

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
