module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckFollow
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneLocator
import Mathlib.Tactic

/-! Recover both point copies and all eight persistent header fields after the two tip operations. -/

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


open Retiring
variable {z t : Cut}

open SpineCore.Init.Ends
open Shorten (Tried Assessed)
open Shorten (Place move installed nearField)
open Outlook (scratch)
variable {e : Bool} {ls rs bank : Tip.Register} {k dst : Heap}

open Shorten (action reviseSide revise)

theorem Follow.change (s : Follow g z row)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ job.data.cuts b) (step : Tried job e g ⟨bank,k⟩)
    (hit : bank 0 = .ptr z.addr) (out : action job.data b e (Outlook.scratch bank) z = some t) :
    Follow k t row := by
  obtain ⟨_,_,v,_,place,res,act⟩ := step.action_spec mc hit
  change action job.data b e (Outlook.scratch bank) z = _ at act
  rw [act] at out
  split at out
  next active =>
    cases Option.some.inj out
    have eq : k = Shorten.installed g e z v := res.2.2.2.2.trans (ite_eq_left active)
    rw [eq]
    exact s.moving actual edit mc place.live e
  contradiction

theorem Follow.after (s : Follow g z row)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ job.data.cuts d)
    (left : Tried job false g ⟨ls,k⟩) (right : Tried job true k ⟨rs,dst⟩)
    (one : ls 0 = .nil ∨ rs 0 = .nil)
    (out : reviseSide job.data b (Outlook.scratch ls) (Outlook.scratch rs) d z = some t) :
    Follow dst t row := by
  have off (west : d = b → ls 0 ≠ .ptr z.addr) (east : d = b → rs 0 ≠ .ptr z.addr) :
      Follow dst z row :=
    (s.stable actual edit mc left west).stable actual edit mc right east
  unfold reviseSide at out
  split at out
  next same =>
    subst d
    by_cases hit : ls 0 = Word.ptr z.addr
    · have eq : dst = k := right.2.2.1 (one.resolve_left (by simp [hit]))
      rw [eq]
      apply s.change actual edit mc left hit
      simpa [revise,Outlook.scratch,hit] using out
    by_cases nextHit : rs 0 = Word.ptr z.addr
    · apply (s.stable actual edit mc left (fun _ => hit)).change actual edit mc right nextHit
      simpa [revise,Outlook.scratch,hit,nextHit] using out
    have nil : z = t := by simpa [revise,Outlook.scratch,hit,nextHit] using out
    rw [←nil]
    exact off (fun _ => hit) (fun _ => nextHit)
  next ne =>
    cases Option.some.inj out
    exact off (fun eq => (ne eq).elim) (fun eq => (ne eq).elim)

theorem Replayed.revised (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (view : DeckView a' x)
    (old : SpineFront.HistoricalTips job.x I K b) (mc : z ∈ x.cuts d) :
    ∃ row, Follow a'.dst z row ∧ CutShape row z ((x.cuts d).map Cut.addr) ∧
      ∀ j, row (cutFields j) = optPtr (z.hitSites j) := by
  obtain ⟨row,read,shape⟩ := replay.indexed_cut actual edit view old mc
  refine ⟨row,?_,shape,replay.indexed_hits view mc read⟩
  have m := mc
  rw [view d] at m
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  have input := replay.indexed_copies actual edit view old mc mt rfl rfl rfl read
  obtain ⟨g,k,left,right,dst⟩ := a'.shorten_exact actual edit old
  have le : g = a'.join.t.heap := left.same
  have re : k = g := right.same
  rw [dst,re,le]
  have other (i : ℕ) (mi : i ∈ t.ids) (fl : flip = true) : i ≠ u p := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp (c.read.pivot_in actual fl)
    obtain ⟨_,n⟩ := Ticket.locate mq
    rw [←e]
    exact nonloc actual edit mt n mi
  have post := input.keep (k:=detached flip (u p) a'.join.t.heap) fun i mi => detached_off (other i mi)
  exact ⟨post.left,post.right,post.head⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
