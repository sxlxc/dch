module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Away
import Mathlib.Tactic

/-! One local test per adjacent pair. An empty scan leaves the facing
descriptor alone. A positive test identifies two current locators that
can be written in the old descriptor without touching the cut routes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}


def accept (east : Bool) (line : Line) (a b : Loc) : Bool :=
  (DisjointCoreTwoPhase.Scan.side line a == !east) &&
  (DisjointCoreTwoPhase.Scan.side line b == east) && beyondBit line a b

def pair (vs : List Loc) (a b : Loc) := ∃ pre post, vs = pre ++ a :: b :: post

theorem accept_iff {a b : Loc} {vs : List Loc} (ok : Accurate τ line vs)
    (seq : pair vs a b) (hit : line.exitAt τ p)
    (lt : (line.a.eval τ).1 < (line.b.eval τ).1) (ord : (a.eval τ).1 < (b.eval τ).1) :
    accept high line a b = true ↔
      Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ) ∧
      edgeHeight (a.eval τ) (b.eval τ) p.1 ≤ p.2 := by
  obtain ⟨x,y,e⟩ := seq
  have ma : a ∈ vs := by simp [e]
  have mb : b ∈ vs := by simp [e]
  rw [← test_iff lt (ok.1 a ma) (ok.1 b mb),← ok.2 a ma b mb p hit lt ord]
  simp [test,accept]

variable {data : Data} {sd : Bool} {lo hi : Loc} {vs : List Loc}
  {z : SiteData}

def revised (z : SiteData) (east : Bool) (line : Line) (a b : Loc) :=
  DisjointCoreTwoPhase.Scan.finished z east line a (some b) none

theorem decision (edit : v.Valid V T)
    (left : v.leftEnd = some (lo.eval τ)) (right : v.rightEnd = some (hi.eval τ))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (shrink : upperClosure T ⊆ upperClosure V)
    (chain : ChainAt (data.lane sd) τ T)
    (cut : ∃ pre post, data.lane sd = pre ++ lo :: (vs ++ hi :: post))
    (stored : (boundary z high).line = some line)
    (ok : Accurate τ line (lo :: (vs ++ [hi])))
    (before : (boundary z high).matches τ high (.selected c)) (same : c.origin = q.origin) :
    let rows := lo :: (vs ++ [hi])
    ((∀ a b, pair rows a b → accept high line a b ≠ true) →
      (boundary z high).matches τ high (.selected q)) ∧
    (∀ a b, pair rows a b → accept high line a b = true →
      Oriented data sd a b ∧
      (boundary (revised z high line a b) high).matches τ high (.selected q)) := by
  intro rows
  obtain ⟨kind,vertex,d,m,edge,org,hit⟩ := before
  obtain rfl := Option.some.inj (stored.symm.trans m)
  have origin : (endpoint high line.a line.b).eval τ = c.origin := by
    cases high <;> exact org
  have moved (diff : facing c high ≠ facing q high) :
      ∃ a b, pair rows a b ∧ accept high line a b = true ∧
        Adjacent (upperVertices T) (a.eval τ) (b.eval τ) ∧
        (facing q high).2 = edgeHeight (a.eval τ) (b.eval τ) (facing q high).1 := by
    obtain ⟨out,inside⟩ := moving same shrink diff
    obtain ⟨mid,height⟩ := damage edit left right inside out
    obtain ⟨a,b,seq,raw,span,meet⟩ := slice chain cut mid height
    have sw := ray_switch gp dis edge (origin.trans same) raw span meet
    exact ⟨a,b,seq,(accept_iff ok seq hit edge.2.2.1 raw.2.2.1).mpr
      ⟨sw,beyond sw raw.2.2.1 (closer same shrink) (on_ray edge origin).1
        (on_ray edge (origin.trans same)).1 meet⟩,raw,meet⟩
  constructor
  · intro none
    have eq : facing c high = facing q high := by
      by_contra diff
      obtain ⟨a,b,seq,yes,_⟩ := moved diff
      exact none _ _ seq yes
    exact ⟨kind,vertex.trans same,line,stored,edge,org.trans same,
      (show line.exitAt τ (facing q high) from eq ▸ (show line.exitAt τ (facing c high) from hit))⟩
  intro a b seq yes
  have ordered : ∃ pre post, data.lane sd = pre ++ a :: b :: post := by
    obtain ⟨pre,post,path⟩ := cut
    have shape : data.lane sd = pre ++ rows ++ post := by simp [rows,path]
    obtain ⟨x,y,e⟩ := seq
    exact ⟨pre++x,y++post,by rw [shape,e];simp⟩
  have adj := DisjointCoreCreate.Bridge.Consecutive.eval
    (p:=a) (q:=b) ordered chain.order
  obtain ⟨sw,above⟩ := (accept_iff ok seq hit edge.2.2.1 adj.2.2.1).mp yes
  have meet : (facing q high).2 = edgeHeight (a.eval τ) (b.eval τ) (facing q high).1 := by
    by_cases eq : facing c high = facing q high
    · exact le_antisymm (upperEdge_support adj _ (raw q high))
        (eq ▸ (show edgeHeight (a.eval τ) (b.eval τ) (facing c high).1 ≤ (facing c high).2 from above))
    obtain ⟨u,d,seq',yes',adj',meet'⟩ := moved eq
    have sw' := ((accept_iff ok seq' hit edge.2.2.1 adj'.2.2.1).mp yes').1
    obtain ⟨h,j⟩ := Switch.unique edge.2.2.1 adj adj' sw sw'
    rwa [h,j]
  have geo : DisjointCoreTwoPhase.Scan.Geometry τ z high line a (some b) q :=
    ⟨edge,vertex.trans same,origin.trans same,contact edge.2.2.1 adj.2.2.1 meet sw⟩
  exact ⟨.inl ⟨rfl,ordered⟩,geo.matches⟩

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
