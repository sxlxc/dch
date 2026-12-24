module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Fresh
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Labels
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Envelope
import Mathlib.Tactic

/-! An emitted list covers exactly the new contacts together with the surviving guard contacts. It is already strictly ordered. -/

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
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open Set
open Launch (oldOuter)
variable {div : Heap}

theorem stamped_label {mark : Bool × EventAt w τ} (occ : Stamped w τ div mark item) :
    Labeled τ mark.2.point item := by
  obtain ⟨q,ok,row,sep,_⟩ := occ
  constructor
  · rw [Emit.key,row];rfl
  rw [sep]
  exact ok.column.2.symm

theorem Output.occurrences (a : Output w τ s v es bands events div)
    (ctx : Stage2Input τ (frontSource w.post)) (rep : Second.Repaired bands)
    (lo : rep.lo = ctx.w.faces.p.point.1) (hi : rep.hi = ctx.w.faces.q.point.1)
    (fit : bands.reverse.Forall₂ (Fits τ) es)
    (triples : NoThreeCollinear (oldOuter w τ ∪ edited w τ : Finset Point)) :
    Emit.Occurrences events τ (painted τ I K) (painted τ J G) := by
  obtain ⟨r,l,east,west,rows₀⟩ := a.ordered
  let points := (r ++ bands.reverse.flatMap ends ++ l).map fun p => p.2.point
  let edge (x : ℝ) : Point := (x,roof (UpperChain (oldInner w τ)) x)
  have rows : points.Forall₂ (Labeled τ) events :=
    List.forall₂_map_left_iff.mpr (rows₀.imp fun _ _ h => stamped_label h)
  let prior := edge rep.lo :: edge rep.hi :: (r ++ l).map fun p => p.2.point
  refine marks_occurrences rows a.separate
    (List.pairwise_map.mpr (strict_stream ctx rep lo hi triples east west)) ?_ ?_ prior ?_ ?_
  · intro z m
    rw [Inputs.equalities_sides _ (!b),Inputs.equalities_sides (painted τ I K) (!b),
      Bool.not_not,unchanged ctx] at m
    have pos := fresh_inside ctx m.1 (fun h => m.2 ⟨m.1.1,h⟩)
    rw [←lo,←hi] at pos
    obtain ⟨p,mem,eq⟩ := interior rep.geometry rep.tiling
      (fun _ h => plain fit _ (List.mem_reverse.mpr h)) pos m.1
    exact List.mem_map.mpr ⟨p,List.mem_append_left _ (List.mem_append_right _ mem),eq⟩
  · intro z m
    obtain ⟨⟨d,e⟩,_,rfl⟩ := List.mem_map.mp m
    rw [Inputs.equalities_sides _ (!b),Bool.not_not]
    exact ⟨e.front,(front_unchanged rep.geometry.cuts e.inner).mp e.facing⟩
  · have h₁ := east.1
    have h₂ := west.1
    simp only [prior,List.length_cons,List.length_map,List.length_append]
    omega
  intro z m old
  obtain ⟨⟨d,e⟩,mem,rfl⟩ := List.mem_map.mp m
  rw [Inputs.equalities_sides _ (!b),Bool.not_not,unchanged ctx] at old
  simp only [prior,List.mem_cons]
  have extra (m : (d,e) ∈ r ++ l) : e.point ∈ (r ++ l).map (fun p => p.2.point) :=
    List.mem_map.mpr ⟨(d,e),m,rfl⟩
  simp only [List.mem_append] at mem
  rw [or_assoc,or_left_comm] at mem
  rcases mem with mem|bout
  case inr =>
    rcases bout with right|left
    · exact .inr (.inr (extra (List.mem_append_left _ right)))
    exact .inr (.inr (extra (List.mem_append_right _ left)))
  have pos := column_range rep.tiling mem
  have eq : e.point = edge e.point.1 := Prod.ext rfl e.height
  rcases pos.1.eq_or_lt with left|left
  · exact .inl (eq.trans (congrArg edge left.symm))
  rcases pos.2.eq_or_lt with right|right
  · exact .inr (.inl (eq.trans (congrArg edge right)))
  have present : e.point ∈ upperClosure (edited w τ) :=
    (isClosed_upperClosure _).closure_eq ▸ ((front_unchanged rep.geometry.cuts e.inner).mp e.facing).1
  exact (no_old ctx triples (by rw [←lo,←hi];exact ⟨left,right⟩) old present).elim

open Refinement
variable {cursor : CursorMem} {a : Enclosed w cursor} {rows : List SiteData} {k : ℕ} {outcome : Mixed.Sweep.WideMem}
  {pass : Pass a g rows τ outcome k} {board : Fin Whole → Word} {d : Arena} {rs : Results w τ}
  {dv : Heap}

open Refresh (Parcel)

theorem Output.decoded_occurrences
    (a : Output w τ s v es (Parcel.assemble pass.plans rs) events div)
    (dec : Decoded pass board d rs dv es)
    (triples : NoThreeCollinear (oldOuter w τ ∪ edited w τ : Finset Point)) :
    Emit.Occurrences events τ (painted τ I K) (painted τ J G) :=
  a.occurrences pass.ctx (Refresh.stack pass.ctx pass.aligned dec.sweep.reports).repaired
    rfl rfl dec.fit triples


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
