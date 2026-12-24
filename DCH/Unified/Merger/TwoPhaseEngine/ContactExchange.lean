module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactStack
public import DCH.Merger.StablePartner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open GuardWindowBridge Schedule CertRefine Fusion
variable {a b : Event} {h g : Heap} {r : Exact.Query} {events : List Event}

variable {job : BandJob} {S T : Finset Point} {H K : Finset Shortcut}
  {e d : EdgeEquality S T H} {x : Data} {sd : Bool} {tab : CandidateTable T}
  {raw : List (SiteBand S T H)} {zs : List SiteData} {blocks : List (HeldSegment S K tab)}
  {rel : SiteBand S T H → SiteData → Prop} {mode : BandJob → HeldSegment S K tab → Prop}
  {block : HeldSegment S K tab}

variable {loc : Point → Loc} {lo hi : ℝ} {z : EdgeEquality T S K}

theorem Result.exchange (res : Result h east τ (x.lane sd) (x.lane (!sd)) T e u q)
    (_input : Input x sd h τ S T H loc) (_cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (_roof : RoofSite S T (discretize T H) H lo hi) (_range : e.point.1 ∈ Set.Icc lo hi)
    (same : z.point = e.point) (i j : ℕ) :
    (descriptor east q i j).matches τ east (.equality z) := by
  have adj := res.facing
  have along := Exterior.segment_column adj.2.2.1.le res.along
  rw [←same] at along
  have a := z.no_vertex adj.1
  have b := z.no_vertex adj.2.1
  have strict : z.point.1 ∈ Set.Ioo (q.c.eval τ).1 (q.d.eval τ).1 :=
    ⟨lt_of_le_of_ne along.1 (by grind),lt_of_le_of_ne along.2 (by grind)⟩
  have eq := event_edge_unique upperVertex_x_injective adj z.edge .finite (x:=z.point.1)
    strict z.column
  obtain ⟨l,r⟩ := Prod.mk.inj eq
  refine ⟨rfl,?_,reflected q i,rfl,?_,?_⟩
  · cases east;exact r;exact l
  · change Adjacent _ (q.a.eval τ) (q.b.eval τ)
    rw [res.left,res.right];exact e.edge
  change z.point ∈ segment ℝ (q.a.eval τ) (q.b.eval τ)
  rw [res.left,res.right,same];exact e.along

theorem PairRows.ready (rows : PairRows f q r job)
    (one : Result h false τ (x.lane sd) (x.lane (!sd)) T e s q)
    (two : Result h true τ (x.lane sd) (x.lane (!sd)) T d t r)
    (input : Input x sd h τ S T H loc) (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T (discretize T H) H lo hi)
    (left : e.point.1 ∈ Set.Icc lo hi) (right : d.point.1 ∈ Set.Icc lo hi)
    (first : block.a.point = e.point) (last : block.b.point = d.point)
    (pin : ∀ side, PinnedLane x f side) (nodes : Second.Pinned.Nodes x f (!sd))
    (back : ∀ v ∈ x.lane sd, Wing.Backlink f v)
    (order : ∀ vs : List Loc, vs.Sublist (x.lane (!sd)) →
      vs.map (Loc.eval τ) = closedPart (UpperChain T) block.a.point.1 block.b.point.1 →
      (Candidate.keys vs).Pairwise (· < ·)) :
    Second.Pinned.Ready job f x sd τ block := by
  obtain ⟨i,j,k,n,lo',hi',ll,lb,rl,rb⟩ := rows
  apply Second.Pinned.Ready.of_lanes _ back (pin _) nodes input.other.chain _ _ _ _ _ _ order
  · refine ⟨pin _,input.lane.chain,?_,?_⟩
    · rw [lo']
      intro a m
      obtain rfl := Option.some.inj (show some (reflected q i) = some a from m)
      exact ⟨ll,one.first.1⟩
    rw [hi']
    intro a m
    obtain rfl := Option.some.inj (show some (reflected r k) = some a from m)
    exact ⟨rl,two.first.2⟩
  · rw [lo'];exact one.exchange input cuts roof left first i j
  · rw [hi'];exact two.exchange input cuts roof right last k n
  · rw [lo'];exact one.second.2
  · rw [hi'];exact two.second.1
  · rw [lo'] at lb ⊢;exact lb
  rw [hi'] at rb ⊢;exact rb

end DCH.Unified.Merger.TwoPhaseEngine.Contact
