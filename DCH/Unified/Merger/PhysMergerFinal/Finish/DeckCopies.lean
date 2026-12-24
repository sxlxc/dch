module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckHits
import Mathlib.Tactic

/-! Tracking the point copies through indexing prior to any tip change. -/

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
open Stationary (Tried Assessed)
open Shorten (Place move installed nearField)
open Outlook (scratch)
variable {e : Bool} {ls rs bank : Tip.Register} {k dst : Heap}

structure Follow (g : Heap) (z : Cut) (r : TieBookWrapper.Row) : Prop where
  left : g.lookup z.left.cache = some (cutPointRow z.left.point)
  right : g.lookup z.right.cache = some (cutPointRow z.right.point)
  head : ∃ s, g.lookup z.addr = some s ∧ ∀ j : Fin 10, j.val < 8 → s j = r j

theorem Replayed.indexed_copies (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (view : DeckView a' x)
    (old : SpineFront.HistoricalTips job.x I K b) (mc : z ∈ x.cuts d) (mt : t ∈ job.data.cuts d)
    (A : z.addr = t.addr) (L : z.left.cache = t.left.cache) (R : z.right.cache = t.right.cache)
    (read : a'.join.t.heap.lookup z.addr = some row) :
    Follow a'.join.t.heap t row := by
  obtain ⟨w,mem,key,_,_⟩ := view.key old mc
  obtain ⟨_,_,eq,o,o'⟩ := replay.data.projection.cut _ _ mc
  rw [eq,←key] at o o'
  have seen := a'.base_cut actual edit mem o o'
  obtain ⟨y,my,ad,le,ri⟩ := job.post.model.cuts _ _ mt
  have other := (cutsOf q d).before mem
  have addr := key.trans (A.trans ad)
  have same := (cut_pair other my (i:=w.addr) List.mem_cons_self (addr.symm ▸ List.mem_cons_self)).1
  subst y
  have nd := (cut_distinct actual edit other).1
  simp [Cut.ids] at nd
  refine ⟨?_,?_,⟨_,by rw [←A];exact read,fun _ _ => rfl⟩⟩
  · rw [le]
    have mi : w.left.cache ∈ z.ids := by simp [Cut.ids,L,le]
    rw [replay.copy_still actual edit mc other mi (by simp [Cut.ids]) (Ne.symm nd.1.1)]
    exact seen.left
  rw [ri]
  have mi : w.right.cache ∈ z.ids := by simp [Cut.ids,R,ri]
  rw [replay.copy_still actual edit mc other mi (by simp [Cut.ids]) (Ne.symm nd.1.2)]
  exact seen.right

theorem nonloc (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ job.data.cuts d) (mv : v ∈ job.data.lane e) (mi : i ∈ z.ids) : i ≠ v.addr := by
  obtain ⟨t,mt,ad,le,ri⟩ := job.post.model.cuts _ _ mc
  intro eq
  apply (locator_off (surviving_shadow actual edit d) mv (List.Subset.refl _)).1
  exact List.mem_flatMap.mpr ⟨_,mt,by simpa [Cut.ids,ad,le,ri,eq] using mi⟩

theorem cut_nd (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ job.data.cuts d) : z.ids.Nodup := by
  obtain ⟨t,mt,ad,le,ri⟩ := job.post.model.cuts _ _ mc
  rw [Cut.ids,ad,le,ri]; exact (cut_distinct actual edit mt).1

theorem cut_sep (mc : z ∈ job.data.cuts d) (mt : t ∈ job.data.cuts b)
    (diff : z.addr ≠ t.addr) : List.Disjoint z.ids t.ids := by
  obtain ⟨u,mu,ad,le,ri⟩ := job.post.model.cuts _ _ mc
  obtain ⟨v,mv,a,l,r⟩ := job.post.model.cuts _ _ mt
  rw [Cut.ids,Cut.ids,ad,le,ri,a,l,r]
  intro i mi ni
  exact diff (ad.trans ((congrArg Cut.addr (cut_pair mu mv mi ni).1).trans a.symm))

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
