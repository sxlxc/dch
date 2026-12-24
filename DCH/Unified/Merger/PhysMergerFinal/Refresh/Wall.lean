module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.FateGuards
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Readable
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Both
import Mathlib.Tactic

/-! Assemble the two descriptor reads and the guard tests for each restored site. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)

variable {k : ℕ} {r : State} {x : SiteData}

open Launch (StampedAt Trail)
open Refine (Wall ReadBound FlagsAt)
variable {a : Enclosed w t} {g : Heap}

def Walls (w : Work root I J K G u b flip p xs h f src out) :=
  ∀ z ∈ stream false w.hist, ∀ back, (boundary z back).kind = .established →
    Wall w.ext (boundary z back)

/-- Only a one-point contact can name a vertical wall. Its locator
is at the first or last position, so an interior splice cannot free it. -/
def TerminalWalls (x : Data) :=
  ∀ b, ∀ z ∈ x.archive b, z.owner = none → ∀ back,
    (boundary z back).kind = .established → ∀ l ∈ (boundary z back).line,
    l.hitB = none → ∀ d ∈ l.hitA, d ∈ x.lane (!b) ∧
      ∀ pre post, x.lane (!b) = pre ++ d :: post → pre = [] ∨ post = []

theorem terminal_walls (old : TerminalWalls w.x) : Walls w := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨pre,tail,span,now⟩ := w.post.model.span
  intro z mem back kind l ml wall d md
  obtain ⟨_,slot,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨orig,m,rfl⟩ := List.mem_map.mp slot
  obtain ⟨archive,plain,_⟩ := e.toSlab.archive m
  have eq : boundary z back = boundary orig back := by
    cases back
    · exact ch.bounds.1
    exact ch.bounds.2
  rw [eq] at kind ml
  have ends := old (!b) _ archive plain back kind l ml wall d md
  rw [Bool.not_not] at ends
  have ne : d ≠ w.a.pivot := by
    intro same
    have cut := ends.2 (pre ++ [w.lo]) (w.hi::tail) (by simp [same,span])
    simp at cut
  apply (front_pinned w.post (fun _ _ rd => rd) b).caches
  have inside := ends.1
  simp [span,ne] at inside
  simp [now]
  tauto

theorem Fate.unreplaced (fate : Fate w z (some y)) (mem : z ∈ stream false w.hist)
    (back : Bool) (hit : (boundary y back).kind = .established) :
    boundary y back = boundary z back := by
  cases fate with
  | same => rfl
  | @single _ side _ _ _ _ done proof =>
    by_cases eq : back = !side
    · rw [eq];exact done.other
    obtain ⟨mid,l,q,_,_,rfl⟩ := proof
    cases back <;> cases side <;> first | exact Kind.noConfusion hit | contradiction
  | both _ _ done =>
    obtain ⟨lo,hi⟩ := done.kinds mem
    cases back
    · exact Kind.noConfusion (lo.symm.trans hit)
    exact Kind.noConfusion (hi.symm.trans hit)

theorem revisions (fate : Fate w z (some y)) (mem : z ∈ stream false w.hist)
    (both : Fixed.Both w y x) (pol : y.polarity = !b) :
    SameSplitter y x ∧ ∀ back, Fixed.Revision w back (boundary z back) (boundary x back) := by
  obtain ⟨mid,left,right⟩ := both pol
  refine ⟨(SameSplitter.checked left).trans (.checked right),?_⟩
  intro back
  have info : Fixed.Revision w back (boundary y back) (boundary x back) := by
    cases back
    · rw [show boundary x false = boundary mid false from right.other]
      exact left.revision
    rw [←show boundary mid true = boundary y true from left.other]
    exact right.revision
  intro hit
  rw [←fate.unreplaced mem back (info hit).1]
  exact info hit

theorem Fate.stamped (fate : Fate w z (some y)) (mem : z ∈ stream false w.hist)
    (pay : StampedAt a g y) (edit : PerturbedEdit I K b p xs J G flip)
    (initial : Stamp.GuardedArchive w.x I K) (walls : Walls w) (both : Fixed.Both w y x) :
    ∀ᶠ τ in levels, ∀ (s : State) (j : Task w τ), j.z = x → Next a s.heap τ y x →
      Ready a s.heap τ j → FlagsAt s x →
      Stamped w.data (!b) w.ext s x ∧
        (x.closed = true → Stamp.Guards τ (oldInner w τ) (edited w τ) (family w τ) x) := by
  obtain ⟨same,checked⟩ := revisions fate mem both (polarity pay)
  filter_upwards [fate.guards mem pay initial edit,Fixed.readable mem edit (walls z mem false),
    Fixed.readable mem edit (walls z mem true)] with τ guard left right
  intro s j eq ed ready flags
  subst x
  obtain ⟨ls,rs,cur⟩ := a.paths
  have src := ready.payload
  exact ⟨⟨⟨_,_,_,ls,rs,src,cur⟩,flags,
    left _ _ (checked false) (fun _ m => src.lines _ (.inl m)) _ ready.pending.low,
    right _ _ (checked true) (fun _ m => src.lines _ (.inr m)) _ ready.pending.high⟩,
    guard _ _ ed same⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
