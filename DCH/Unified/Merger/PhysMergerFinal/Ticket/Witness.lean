module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Survivor
import Mathlib.Tactic

/-! Reconstruct an equality with the current stationary and edited lanes from an unchanged pair of source edges. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

structure Origin (w : Work root I J K G u b flip p xs h f src out) (east : Bool)
    (o : OwnerRec) (q : Exact.Query) : Prop where
  first : firstNode east q = o.leftSrc
  last : lastNode east q = o.rightSrc
  sta : Consecutive (w.data.lane (!b)) q.a q.b
  cur : Consecutive (w.data.lane b) q.c q.d

theorem witness_at (rep : Second.Repaired bands)
    (ctx : Stage2Input τ (frontSource w.post)) {z₁ : Point}
    (outside : OffPatch w τ east z₁) (names : Origin w east o q)
    (west : z₁.1 ∈ Ioo (q.a.eval τ).1 (q.b.eval τ).1)
    (right : z₁.1 ∈ Ioo (q.c.eval τ).1 (q.d.eval τ).1)
    (height : z₁.2 = edgeHeight (q.a.eval τ) (q.b.eval τ) z₁.1)
    (height' : z₁.2 = edgeHeight (q.c.eval τ) (q.d.eval τ) z₁.1)
    (order : if east then edgeSlope (q.c.eval τ) (q.d.eval τ) < edgeSlope (q.a.eval τ) (q.b.eval τ)
      else edgeSlope (q.a.eval τ) (q.b.eval τ) < edgeSlope (q.c.eval τ) (q.d.eval τ)) :
    ∃ e : EventAt w τ, Outer w τ east e ∧ Found w τ east e q := by
  have l := names.sta.eval (ctx.chains _).order
  have r := names.cur.eval (ctx.chains _).order
  obtain ⟨j,c,hit,same,left,right,low,high⟩ := DisjointCoreCreate.Bridge.equalities l r west right height height'
  let e : EventAt w τ := ⟨j.point,j.l,j.r,j.edge,j.along,j.column,
    (front_unchanged rep.geometry.cuts j.inner).mpr (by simpa [upperHull,clippedRegion] using j.facing)⟩
  obtain ⟨ma,md⟩ := names.sta.mem
  obtain ⟨mm,mn⟩ := names.cur.mem
  have cache (side : Bool) := (front_pinned w.post (base:=w.ext) (fun _ _ r => r) side).caches
  have along : e.point ∈ segment ℝ (q.c.eval τ) (q.d.eval τ) := by
    change j.point ∈ _
    rw [hit,←same,←low,←high]
    exact c.along
  refine ⟨e,⟨hit.symm ▸ outside,c,same.trans hit.symm,?_⟩,loaded _,
    ⟨cache _ _ ma,cache _ _ md,cache _ _ mm,cache _ _ mn⟩,⟨ma,md⟩,⟨mm,mn⟩,left.symm,right.symm,
    r,along,inner_intersection rep.geometry.gp rep.geometry.dis e left.symm right.symm r along⟩
  simpa only [e,low,high,left,right] using order

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
