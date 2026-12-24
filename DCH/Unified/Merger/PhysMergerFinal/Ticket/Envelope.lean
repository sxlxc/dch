module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossInterior
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Peripheral
import Mathlib.Tactic

/-! The regenerated interval lies between both surviving incident dividers. -/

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

open Launch (oldOuter)
open Historical


theorem regenerated (ctx : Stage2Input τ (frontSource w.post)) (rep : Second.Repaired bands)
    (lo : rep.lo = ctx.w.faces.p.point.1) (hi : rep.hi = ctx.w.faces.q.point.1)
    (triples : NoThreeCollinear (oldOuter w τ ∪ edited w τ : Finset Point))
    (mem : (east,e) ∈ bands.reverse.flatMap ends) :
    e.point.1 ∈ Icc (w.lo.eval τ).1 (w.hi.eval τ).1 := by
  have domain (x) (m : x ∈ Icc ctx.w.faces.p.point.1 ctx.w.faces.q.point.1) :
      InnerSpan (UpperChain (oldInner w τ)) x ∧ InnerSpan (UpperChain (oldOuter w τ)) x :=
    ⟨(ctx.fr.domain _ m).1,span_before ctx.fr.shrink (ctx.fr.domain _ m).2⟩
  have model := RoofSite.on_domains ctx.fr.oldGP ctx.fr.oldDis ctx.fr.cuts domain
  have geom := rep.geometry
  have tiling := rep.tiling
  rw [lo,hi] at geom tiling
  have hit := PhysMergerFinal.Finish.CrossingRange.emitted
    ⟨model,ctx.fr.cuts,ctx.fr.oldGP,ctx.fr.oldDis,domain⟩ ctx.w.faces.part.live.tiling
    (prior_plain ctx.aligned)
    (fun _ _ m => lost_end ctx.aligned ctx.fr.oldGP ctx.fr.oldDis triples ctx.fr.shrink ctx.fr.edit m)
    ctx.fr.edit geom tiling mem
  exact ⟨le_of_not_gt fun h => hit (.inl ⟨_,ctx.fr.left,h⟩),
    le_of_not_gt fun h => hit (.inr ⟨_,ctx.fr.right,h⟩)⟩

theorem strict_stream (ctx : Stage2Input τ (frontSource w.post)) (rep : Second.Repaired bands)
    (lo : rep.lo = ctx.w.faces.p.point.1) (hi : rep.hi = ctx.w.faces.q.point.1)
    (triples : NoThreeCollinear (oldOuter w τ ∪ edited w τ : Finset Point))
    {before after_ : List (Mark w τ)} (r : Fringe w τ true before) (l : Fringe w τ false after_) :
    (before ++ bands.reverse.flatMap ends ++ after_).Pairwise (fun a b => b.2.point.1 < a.2.point.1) := by
  have bound := ((ctx.fr.edit.old_left_link ctx.fr.left).2.2.1).trans
    (ctx.fr.edit.old_right_link ctx.fr.right).2.2.1
  have trivial_ {ms : List (Mark w τ)} (small : ms.length ≤ 1) :
      ms.Pairwise (fun a b => b.2.point.1 < a.2.point.1) := by
    rcases ms with _ | ⟨a, _ | ⟨b,bs⟩⟩
    · exact .nil
    · exact .cons (by simp) .nil
    simp at small
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
    ⟨trivial_ r.1,strictly rep.geometry rep.tiling le_rfl,?_⟩,trivial_ l.1,?_⟩
  · intro m hm n hn
    exact (regenerated ctx rep lo hi triples hn).2.trans_lt (r.2 m hm).2.1
  intro m hm n hn
  have left : n.2.point.1 < (w.lo.eval τ).1 := (l.2 n hn).2.1
  rcases List.mem_append.mp hm with hm|hm
  · exact left.trans (bound.trans (r.2 m hm).2.1)
  exact left.trans_le (regenerated ctx rep lo hi triples hm).1

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
