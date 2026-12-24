module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Locate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp DisjointCoreCreate.Anchors
namespace Scan
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
    {d : Line} {z : SiteData} {back : Bool} {τ : Params} {h f : Heap}
    {p q l r w stop : Word} {vs : List TaggedPoint} {lane : List Loc}

/-- The slice enumerates roof breakpoints starting beyond the origin.
Its preceding guard is strictly above the support at the start. -/
structure Aligned (τ : Params) (f : Heap) (back : Bool) (d : Line) (vs : List TaggedPoint)
    (lane : List Loc) (c : PointCertificate S T G) : Prop where
  data : Lane τ f back vs lane
  nonempty : vs ≠ []
  extreme : ∀ a ∈ lane, vs.getLast? = some a.point → side d a = true →
    ahead back c.origin (a.eval τ) ∧
    ∀ y ≤ (a.eval τ).2, ((a.eval τ).1,y) ∈ frontier (clippedRegion (upperClosure T) G)
  accurate : ∀ a ∈ lane, CorrectSign τ d a
  pieces : ∀ x, x ∈ lane ∨ SymbolicApply.TaggedPointRow f x.cache x.point → side d x = false → ∀ a b, Incident f back x a b →
    CorrectSign τ d a ∧ CorrectSign τ d b ∧
    (∀ pre post, vs = pre ++ x.point::post →
      ∃ y, (a,b) = (if back then (x,y) else (y,x)) ∧
        (y.point ∈ pre ∨ side d y = true)) ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1, let v := segmentAt (a.eval τ) (b.eval τ) u
      v ∈ frontier (clippedRegion (upperClosure T) G) ∧
      (orientReal (d.a.eval τ) (d.b.eval τ) v = 0 → ahead back c.origin v)

theorem Aligned.input (al : Aligned τ f back d vs lane c)
    (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (origin : (endpoint back d.a d.b).eval τ = c.origin)
    (vertex : (boundary z back).vertex.eval τ = c.origin)
    (ready : Ready h z back (rayLine d) p q l r w stop vs)
    (line : (boundary z back).line = some d) (rd : h.lookup d.addr = some (lineRow d))
    (head : z.addr ≠ d.addr) (other : (boundary z back).addr ≠ d.addr)
    (inc : Seed.Contains f h) (free : z.addr ∉ f) (off : (boundary z back).addr ∉ f)
    (onLane : On lane (if back then r else l))
    (wall : ∀ x ∈ lane, ∀ row, f.lookup x.addr = some row → row (link back) = stop → row 7 = .nil)
    (path : Path f back stop (if back then r else l) vs) :
    ∃ a b, RayInput h z back d a b p q l r w stop vs ∧ Geometry τ z back d a b c ∧
      ∀ u ∈ b, Before τ a u := by
  obtain ⟨a,b,hit,ord,desc⟩ := locate path inc al.nonempty d al.data onLane wall
  refine ⟨a,b,⟨ready,line,rd,head,other,f,inc,free,off,hit⟩,
    Bracket.geometry ?_ edge origin vertex,ord⟩
  rcases desc with ⟨rfl,m,pos,last⟩|⟨v,x,rfl,m,link,neg,pre,post,eq,all⟩
  · exact ⟨al.accurate a m,pos,al.extreme a m last pos⟩
  obtain ⟨sa,sv,order,front⟩ := al.pieces x m neg _ _ link
  obtain ⟨y,e,prior⟩ := order pre post eq
  have pos : side d y = true := prior.elim (all _) id
  refine ⟨sa,sv,?_,front⟩
  cases back <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] at e <;>
    simp [e.1,e.2,neg,pos]

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
