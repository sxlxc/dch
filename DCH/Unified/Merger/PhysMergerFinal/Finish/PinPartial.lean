module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinRecovered
import Mathlib.Tactic

/-! One exterior column at a time can be recovered from its old carrying site. -/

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


theorem Replayed.pins_partial (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (interval : Interval x w) (a : PinUndo.Cleaned job (a'.sewn D name) g)
    {t : Params} {cols : Columns} (past : SpineCore.Geometry t (painted t I K) job.x h cols)
    {z : SiteData} (mv : v ∈ x.lane d)
    (cover : let A := painted t I K; (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨ (v ∉ w.clipped d ∧
        ∃ q ∈ job.x.lane d, q ≠ job.a.pivot ∧ q.cache = v.cache ∧ q.eval t = v.eval t ∧
          PinnedVertex t A job.x d q ∧
          (q.eval t).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (job.x.family t d) ∧
          (∃ Q : PairAt t A job.x d, (q.eval t).1 ∈ Icc Q.e.point.1 Q.f.point.1) ∧
          ∀ y ∈ spine job.x, (q.eval t).1 ∈ Ico (cols.lo y) (cols.hi y) → y.addr = z.addr ∧ y ∉ job.rows.map Prod.snd)) :
    (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨ (v ∉ w.clipped d ∧ SpineCore.Extract.Pin g v (.ptr z.addr)) := by
  rcases cover with local_ |
    ⟨off,q,mq,ne,cache,_,was,prev,⟨Q,rng⟩,same⟩
  · exact .inl local_
  obtain ⟨e,ld,y,my,eq,lt,_,lk,ptr⟩ := past.pins d Q q mq was rng prev
  obtain ⟨row,rd,hit⟩ := replay.carry actual edit old raw rim interval mv off mq ne cache lk
  obtain ⟨addr,lives⟩ := same y my ⟨eq.le.trans ld.le,lt⟩
  have p_ := hit.trans ptr
  rw [interval.clean,←cache] at rd
  exact .inr ⟨off,row,by rw [←cache]; exact a.other (inAll mq) ne rd p_ my lives,
    p_.trans (congrArg Word.ptr addr)⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
