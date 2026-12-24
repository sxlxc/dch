module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Columns
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Reverse
import Mathlib.Tactic

/-! A surviving old equality in the guarded slab must be an extreme guard. Every interior old reverse job was on an incident edge of the removed pivot. -/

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
variable {S T U V : Finset Point} {H : Finset Shortcut}
  {l r : ℝ} {a : SiteBand S T H} {bs : List (SiteBand S T H)}
  {d : Bool} {z : Point} {c : EdgeEquality S T H}


open Launch (oldOuter)
open Historical
variable {zs : List (Bool × SiteData)} {view : SpliceView} {L : Finset Shortcut}

theorem prior_row (hist : bs.Forall₂ (HistoricalRow τ view L) zs) (m : a ∈ bs) :
    ∃ z, HistoricalRow τ view L a z := by
  induction hist with
  | nil => contradiction
  | cons row _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,row⟩
    exact ih m

theorem prior_plain (hist : bs.Forall₂ (HistoricalRow τ view L) zs) : ∀ a ∈ bs, Plain a := by
  intro a m
  obtain ⟨⟨side,z⟩,r⟩ := prior_row hist m
  cases a with
  | reversed => trivial
  | ordinary b =>
    cases b
    · trivial
    cases side <;> exact r.elim

theorem lost_end (hist : bs.Forall₂ (HistoricalRow τ view L) zs)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (triples : NoThreeCollinear (T ∪ V : Finset Point))
    (shrink : upperClosure V ⊆ upperClosure T) (edit : view.Valid T V)
    (m : (d,c) ∈ bs.reverse.flatMap ends) : c.point ∉ upperClosure V := by
  obtain ⟨a,mem,occ⟩ := List.mem_flatMap.mp m
  obtain ⟨⟨side,z⟩,row⟩ := prior_row hist (List.mem_reverse.mp mem)
  cases a with
  | ordinary => contradiction
  | reversed l r =>
    cases l <;> cases r <;> cases side <;> try contradiction
    obtain ⟨i,j,west,east,span,_⟩ := row
    obtain ⟨left,right⟩ := Refinement.oneEdge gp span
    intro stay
    have bad : c.point ∉ T := Fixed.internal gp dis
    apply CutList.removed_absent edit
    rcases List.mem_append.mp occ with high|low
    · cases List.mem_singleton.mp high
      rw [←east] at stay bad
      have keep := Fixed.retain triples shrink j.edge j.along bad stay
      rcases span.pivot with eq|eq
      · rw [←eq,right];exact upperVertices_subset _ keep.2.1
      rw [←eq];exact upperVertices_subset _ keep.1
    cases List.mem_singleton.mp low
    rw [←west] at stay bad
    have keep := Fixed.retain triples shrink i.edge i.along bad stay
    rcases span.pivot with eq|eq
    · rw [←eq];exact upperVertices_subset _ keep.2.1
    rw [←eq,←left];exact upperVertices_subset _ keep.1

theorem no_old (ctx : Stage2Input τ (frontSource w.post))
    (triples : NoThreeCollinear (oldOuter w τ ∪ edited w τ : Finset Point))
    (pos : z.1 ∈ Ioo ctx.w.faces.p.point.1 ctx.w.faces.q.point.1)
    (hulls : z ∈ upperHull (oldInner w τ) ∩ upperHull (oldOuter w τ)) :
    z ∉ upperClosure (edited w τ) := by
  have domain (x) (m : x ∈ Icc ctx.w.faces.p.point.1 ctx.w.faces.q.point.1) :
      InnerSpan (UpperChain (oldInner w τ)) x ∧ InnerSpan (UpperChain (oldOuter w τ)) x :=
    ⟨(ctx.fr.domain _ m).1,span_before ctx.fr.shrink (ctx.fr.domain _ m).2⟩
  have model := RoofSite.on_domains ctx.fr.oldGP ctx.fr.oldDis ctx.fr.cuts domain
  obtain ⟨⟨d,e⟩,m,rfl⟩ := interior ⟨model,ctx.fr.cuts,ctx.fr.oldGP,ctx.fr.oldDis,domain⟩
    ctx.w.faces.part.live.tiling (prior_plain ctx.aligned) pos hulls
  exact lost_end ctx.aligned ctx.fr.oldGP ctx.fr.oldDis triples ctx.fr.shrink ctx.fr.edit m

theorem unchanged (ctx : Stage2Input τ (frontSource w.post)) :
    ((painted τ I K).side (!b)).toFinset = oldInner w τ := by
  have old := (ctx.cert.directions (!b)).source
  have curr : ChainAt (w.data.lane (!b)) τ (oldInner w τ) := ctx.chains _
  rw [←curr.full,w.post.model.other]
  exact congrArg List.toFinset old.symm


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
