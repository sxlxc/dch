module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Incident
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Peripheral
import Mathlib.Tactic

/-! The original crossing remains strictly outside the edit whenever neither divider edge changes. -/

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

open PhysMergerFinal.Finish.Codec (Quartet)
open SpineFront ArchivePath
variable {z₁ : Point}

theorem Incident.distance (a : Incident w east o) (old : Quartet w.x o l r)
    (pad : TieBookWrapper.Padded I A) (cert : Certificate τ A w.x)
    (west : (o.leftSrc.eval τ).1 < z₁.1) (right : z₁.1 < (o.rightSrc.eval τ).1) :
    OffPatch w τ east z₁ := by
  obtain ⟨_,_,_,_,live,_⟩ := w.post.indices
  obtain ⟨pre,tail,before,_⟩ := w.post.model.span
  have lo : Consecutive (w.x.lane b) w.lo w.a.pivot := ⟨pre,_,before⟩
  have hi : Consecutive (w.x.lane b) w.a.pivot w.hi := ⟨pre ++ [w.lo],tail,by simpa using before⟩
  have chain (d) := (cert.directions d).source.trans (pad.legal.side_canonical d)
  obtain ⟨_,left,_,end_⟩ := owner_span live.graph cert.bare pad.legal a.mem
  obtain ⟨y,m,own⟩ := List.mem_filterMap.mp a.mem
  have side := a.side (cert.sources _ m _ own)
  have v := a.vertex
  cases east
  · change o.right = w.a.pivot at v
    rw [v] at end_
    have use := old.right
    simp only [side,Bool.false_eq_true,↓reduceIte,Bool.not_not] at use
    have adj := use.eval (chain _)
    have near := lo.eval (chain _)
    have lt := lt_of_le_of_ne end_ fun eq => a.source.2.1
      (List.inj_on_of_nodup_map (eval_simple pad cert) (inAll use.mem.2) (inAll lo.mem.2)
        (upperVertex_x_injective adj.2.1 near.2.1 eq))
    exact right.trans_le (le_of_not_gt fun gt => lt.not_ge (near.2.2.2 _ adj.2.1 gt))
  change o.left = w.a.pivot at v
  rw [v] at left
  have use := old.left
  rw [side,ite_eq_left rfl] at use
  have adj := use.eval (chain _)
  have near := hi.eval (chain _)
  have lt := lt_of_le_of_ne left fun eq => a.source.1.2
    (List.inj_on_of_nodup_map (eval_simple pad cert) (inAll use.mem.1) (inAll hi.mem.1)
      (upperVertex_x_injective adj.1 near.1 eq.symm))
  exact (near.2.2.2 _ adj.1 lt).trans_lt west

theorem incident_column
    (can : o.canonical τ A)
    (small : ∃ u v, Rim.Nested A.left.toFinset A.right.toFinset u v)
    (old : Quartet x o l r)
    (before : ∀ d, (x.lane d).map (Loc.eval τ) = UpperChain (A.side d).toFinset) :
    ∃ z : Point, z.1 ∈ Ioo (o.leftSrc.eval τ).1 (l.eval τ).1 ∧
      z.1 ∈ Ioo (r.eval τ).1 (o.rightSrc.eval τ).1 ∧
      z.2 = edgeHeight (o.leftSrc.eval τ) (l.eval τ) z.1 ∧
      z.2 = edgeHeight (r.eval τ) (o.rightSrc.eval τ) z.1 ∧
      edgeSlope (o.leftSrc.eval τ) (l.eval τ) < edgeSlope (r.eval τ) (o.rightSrc.eval τ) := by
  obtain ⟨opp,ev⟩ := can
  rw [opp] at ev
  obtain ⟨u,v,n⟩ := small
  have proper : DisjointCoreCreate.Bridge.Proper (A.side o.left.side).toFinset
      (A.side (!o.left.side)).toFinset (o.left.eval τ) (o.right.eval τ)
      (o.leftSrc.eval τ) (o.rightSrc.eval τ) := by
    cases side : o.left.side
    · rw [side] at ev;exact DisjointCoreCreate.Bridge.west n ev
    rw [side] at ev;exact DisjointCoreCreate.Bridge.east n ev
  obtain ⟨a,b,q,left,right,west,east,xl,xr,rises,_⟩ := proper
  have prev := old.left.eval (before _)
  have next := old.right.eval (before _)
  have al : a = l.eval τ := upperVertex_x_injective left.2.1 prev.2.1
    ((left.2.2.2 _ prev.2.1 prev.2.2.1).antisymm (prev.2.2.2 _ left.2.1 left.2.2.1))
  have br : b = r.eval τ := upperVertex_x_injective right.1 next.1
    (le_antisymm (le_of_not_gt fun gt => right.2.2.1.not_ge (next.2.2.2 _ right.1 gt))
      (le_of_not_gt fun gt => next.2.2.1.not_ge (right.2.2.2 _ next.1 gt)))
  subst a b
  exact ⟨q,west,east,xl,xr,rises⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
