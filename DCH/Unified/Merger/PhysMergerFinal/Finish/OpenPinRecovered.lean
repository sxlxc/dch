module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinOptions
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinReuse
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBefore
import Mathlib.Tactic

/-! Apply the old spine geometry to the surviving pins and the new interval to the repaired columns. -/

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


variable {k : Heap} {gone : List SiteData}

theorem Replayed.wingSupport (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (interval : Interval x w) (a : PinUndo.Cleaned job (a'.sewn D name) g)
    (pg : OpenPin.Detached job.x x h g k gone)
    (safe : ∀ᶠ t in levels, ∀ cols, SpineCore.Geometry t (painted t I K) job.x h cols →
      PinCourse.Wing.SafeColumns job x w t cols gone) : Supported x J G k := by
  filter_upwards [job.post.links,safe] with t link keep
  obtain ⟨cols,past,_⟩ := link
  intro v mv row lk
  by_cases eq : row 8 = .nil
  · exact .inl eq
  obtain ⟨rd,demoted⟩ := a.was (pg.was lk eq) eq
  have prior : (w.clean (a'.sewn D name)).lookup v.cache = some row := by
    rwa [interval.clean]
  obtain ⟨off,z,mz,alive,cache,_,orig,pin⟩ := replay.old_pin actual edit old raw rim mv prior eq
  have ne : z ≠ job.a.pivot := by
    rintro rfl
    exact demoted (alive.resolve_left (fun n => n rfl)) cache.symm
  obtain old'|⟨active,y,my,ptr,where_,diff⟩ := past.assigned _ mz _ orig
  · exact (eq (pin.symm.trans old')).elim
  have retained : y ∉ job.rows.map Prod.snd := fun p =>
    a.clear z mz ne y p row (by rw [cache];exact pg.was lk eq) (pin.symm.trans ptr)
  have out : y ∉ gone := fun p => pg.clear z mz _ orig y p ptr row (by rwa [cache]) (pin.symm.trans ptr)
  obtain ⟨enabled,u,mu,same,fits⟩ := keep _ past v mv off z mz ne cache active y my retained out where_ diff
  exact .inr ⟨enabled,u,mu,pin.symm.trans (ptr.trans (congrArg Word.ptr same.symm)),fits⟩

theorem Replayed.wingPins (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (interval : Interval x w) (a : PinUndo.Cleaned job (a'.sewn D name) g)
    (pg : OpenPin.Detached job.x x h g k gone)
    (inside : gone ⊆ spine job.x)
    (covered : ∀ᶠ t in levels, ∀ cols, SpineCore.Geometry t (painted t I K) job.x h cols →
      PinCourse.Wing.Options job x w gone t cols) :
    ∀ᶠ t in levels, PinFrame x w t (painted t J G) (Axis.columns t (painted t J G) x) k := by
  filter_upwards [job.post.links,covered] with t link cover
  obtain ⟨cols,past,_⟩ := link
  intro d P v mv e pos zone z mz where_
  rcases cover cols past d P v mv e pos zone z mz where_ with local_ |
    ⟨off,q,mq,ne,cache,_,was,prev,⟨Q,rng⟩,same⟩
  · exact .inl local_
  obtain ⟨e,ld,y,my,eq,lt,_,lk,ptr⟩ := past.pins d Q q mq was rng prev
  obtain ⟨row,rd,hit⟩ := replay.carry actual edit old raw rim interval mv off mq ne cache lk
  obtain ⟨addr,lives,out⟩ := same y my ⟨eq.le.trans ld.le,lt⟩
  have p_ := hit.trans ptr
  rw [interval.clean,←cache] at rd
  exact .inr ⟨off,row,by rw [←cache]; exact pg.other inside (a.other (inAll mq) ne rd p_ my lives) p_ my out,
    p_.trans (congrArg Word.ptr addr)⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
