module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Adjacent
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDivider
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Capture
import Mathlib.Tactic

/-! The two possible contacts removed at the edited vertex whose divider edges persist. -/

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

structure Incident (w : Work root I J K G u b flip p xs h f src out) (east : Bool) (o : OwnerRec) : Prop where
  mem : o ∈ DisjointCoreFront.owners w.x
  vertex : o.dst (!east) = w.a.pivot
  avoid : o ∉ crossingOwners w.x w.lo w.a.pivot w.hi

theorem Incident.unique (a : Incident w east o) (c : Incident w east t₀) : o = t₀ := by
  obtain ⟨_,_,post⟩ := w.post.slab
  exact owner_unique post.logical a.mem c.mem (a.vertex.trans c.vertex.symm)

theorem Incident.damaged (a : Incident w east o) : o ∈ damageOwners w.x w.lo w.a.pivot w.hi := by
  refine Finset.mem_union_left _ ?_
  have m : o ∈ byContact w.x w.a.pivot (!east) := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr a.mem,a.vertex⟩
  cases east
  · exact Finset.mem_union_right _ m
  exact Finset.mem_union_left _ m

theorem Incident.source (a : Incident w east o) :
    (o.leftSrc ≠ w.lo ∧ o.leftSrc ≠ w.a.pivot) ∧
    (o.rightSrc ≠ w.a.pivot ∧ o.rightSrc ≠ w.hi) := by
  simpa [crossingOwners,bySource,a.mem,OwnerRec.src,←and_assoc] using a.avoid

theorem Incident.pairs (a : Incident w east o) :
    ∃ l r, Codec.Quartet w.x o l r ∧ Codec.Quartet w.data o l r := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,lay⟩ := HistoricalLayout.of_slab post
  obtain ⟨l,r,pairs⟩ := Codec.pick_quartet lay a.mem
  refine ⟨l,r,pairs,?_⟩
  have off := a.source
  obtain ⟨pre,tail,before,after⟩ := w.post.model.span
  have change {d v z} (pair : Consecutive (w.x.lane d) v z)
      (none : (v ≠ w.lo ∧ v ≠ w.a.pivot) ∨ (z ≠ w.a.pivot ∧ z ≠ w.hi)) :
      Consecutive (w.data.lane d) v z := by
    by_cases side : d = b
    · subst d
      rw [before] at pair
      rw [after];exact (Codec.splice_pair w.vs pair).resolve_right (by tauto)
    rw [show d = !b by cases d <;> cases b <;> first | rfl | contradiction,w.post.model.other]
    rwa [show (!b) = d by cases d <;> cases b <;> first | rfl | contradiction]
  exact ⟨change pairs.left (.inl off.1),change pairs.right (.inr off.2)⟩

theorem Incident.side (a : Incident w east o) (canon : o.canonical τ A) :
    o.left.side = if east then b else !b := by
  obtain ⟨_,_,_,_,live,_⟩ := w.post.indices
  obtain ⟨pre,tail,before,_⟩ := w.post.model.span
  have p : w.a.pivot.side = b :=
    DisjointCoreFront.lane_side live.graph (by rw [before];simp)
  have v := a.vertex
  cases east
  · change o.right = w.a.pivot at v
    have m := canon.1
    rw [v,p] at m
    simp [m]
  change o.left = w.a.pivot at v
  rw [v,p]; rfl

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
