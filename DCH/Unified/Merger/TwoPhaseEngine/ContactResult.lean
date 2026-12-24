module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactExact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Set
variable {S T U : Finset Point} {H : Finset Shortcut} {lo hi : ℝ}
  {e : EdgeEquality S T H} {a b c d : Point}
  {xs ys : List Loc} {loc out : Point → Loc}

def directed (east : Bool) (q : Exact.Query) : Exact.Query :=
  if east then q else ⟨q.b,q.a,q.d,q.c⟩

structure Result (f : Heap) (east : Bool) (τ : Params) (xs ys : List Loc)
    (U : Finset Point) (e : EdgeEquality S T H) (s : State) (q : Exact.Query) : Prop where
  bank : At s (directed east q)
  ready : q.ready f
  first : q.a ∈ xs ∧ q.b ∈ xs
  second : q.c ∈ ys ∧ q.d ∈ ys
  left : q.a.eval τ = e.l
  right : q.b.eval τ = e.r
  facing : Adjacent (upperVertices U) (q.c.eval τ) (q.d.eval τ)
  along : e.point ∈ segment ℝ (q.c.eval τ) (q.d.eval τ)
  exact : Exact.Intersection q τ e.point

theorem result (top : Road true f east τ xs S loc) (bot : Road false f east τ ys U out)
    (cache : ∀ w ∈ xs, TaggedPointRow f w.cache w.point)
    (cache' : ∀ w ∈ ys, TaggedPointRow f w.cache w.point)
    (opp : Opposite S T U) (height : e.point.2 = roof (UpperChain U) e.point.1)
    (first : Through east S e.point.1 a b) (second : Through east U e.point.1 c d)
    (cur : At s ⟨loc a,loc b,out c,out d⟩) :
    ∃ q, Result f east τ xs ys U e s q := by
  let q : Exact.Query := ⟨loc (Wing.left east a b),loc (Wing.right east a b),
    out (Wing.left east c d),out (Wing.right east c d)⟩
  have ha := first.1.1
  have hb := first.1.2.1
  have hc := second.1.1
  have hd := second.1.2.1
  have ma := top.mem _ ha
  have mb := top.mem _ hb
  have mc := bot.mem _ hc
  have md := bot.mem _ hd
  have l : q.a.eval τ = e.l := (top.eval _ ha).trans first.source.1
  have r : q.b.eval τ = e.r := (top.eval _ hb).trans first.source.2
  have fc : Adjacent (upperVertices U) (q.c.eval τ) (q.d.eval τ) := by
    dsimp only [q]
    rw [bot.eval _ hc,bot.eval _ hd]
    exact second.1
  have on : e.point ∈ segment ℝ (q.c.eval τ) (q.d.eval τ) := by
    dsimp only [q]
    rw [bot.eval _ hc,bot.eval _ hd]
    obtain ⟨edge,p,q⟩ := second.ordered
    exact openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight p q
      (height.trans (edge_roof edge ⟨p.le,q.le⟩)))
  refine ⟨q,?_,⟨cache _ ma,cache _ mb,cache' _ mc,cache' _ md⟩,⟨ma,mb⟩,⟨mc,md⟩,l,r,fc,on,
    Exact.intersection ?_ on ?_⟩
  · cases east <;> exact cur
  · rw [l,r];exact e.along
  rw [Exact.meet,l,r]
  exact denominator opp fc on

end DCH.Unified.Merger.TwoPhaseEngine.Contact
