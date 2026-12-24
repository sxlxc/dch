module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Descriptor
public import DCH.Unified.Merger.DisjointCoreCreate.ExitMatch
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

def installHit (e : BoundRec) (d : Line) (a : Loc) (b : Option Loc) (rt : Option ℕ) :=
  {e with kind := Kind.established, line := some (record d a b rt)}

def finished (z : SiteData) (back : Bool) (d : Line) (a : Loc) (b : Option Loc) (rt : Option ℕ) :=
  if back then {z with hi := installHit z.hi d a b rt}
  else {z with lo := installHit z.lo d a b rt}

def Contact (t : Params) (z : Point) (a : Loc) (b : Option Loc) (d : Line) :=
  match b with
  | none => z.1 = (a.eval t).1
  | some v => orientReal (a.eval t) (v.eval t) z = 0 ∧
    orientReal (d.a.eval t) (d.b.eval t) (a.eval t) ≠
      orientReal (d.a.eval t) (d.b.eval t) (v.eval t)

theorem intersection {p q u v z : Point} (one : orientReal p q z = 0)
    (two : orientReal u v z = 0) (cross : orientReal p q u ≠ orientReal p q v) :
    let m := homMeet p q u v
    m.2.2 ≠ 0 ∧ (m.1 / m.2.2, m.2.1 / m.2.2) = z := by
  have nz : (homMeet p q u v).2.2 ≠ 0 := by
    rw [show (homMeet p q u v).2.2 = orientReal p q v - orientReal p q u by
      simp only [homMeet,homCross,homLine,orientReal];ring]
    exact sub_ne_zero.mpr cross.symm
  refine ⟨nz,Prod.ext ((div_eq_iff nz).mpr ?_) ((div_eq_iff nz).mpr ?_)⟩
  · simp only [homMeet,homCross,homLine]
    unfold orientReal at one two
    linear_combination (q.1-p.1)*two - (v.1-u.1)*one
  simp only [homMeet,homCross,homLine]
  unfold orientReal at one two
  linear_combination (u.2-v.2)*one - (p.2-q.2)*two

variable {z : SiteData} {back : Bool} {d : Line} {a : Loc} {b : Option Loc}
  {S T : Finset Point} {G : Finset Shortcut} {t : Params} {c : PointCertificate S T G}

structure Geometry (t : Params) (z : SiteData) (back : Bool) (d : Line)
    (a : Loc) (b : Option Loc) (c : PointCertificate S T G) : Prop where
  edge : Adjacent (upperVertices S) (d.a.eval t) (d.b.eval t)
  vertex : (boundary z back).vertex.eval t = c.origin
  origin : (endpoint back d.a d.b).eval t = c.origin
  contact : Contact t (if back then c.left else c.right) a b d

theorem Geometry.matches {rt : Option ℕ} (geom : Geometry t z back d a b c) :
    (boundary (finished z back d a b rt) back).matches t back (.selected c) := by
  have eq : boundary (finished z back d a b rt) back = installHit (boundary z back) d a b rt :=
    by cases back <;> rfl
  rw [eq]
  refine ⟨rfl,geom.vertex,record d a b rt,rfl,geom.edge,?_,a,rfl,?_⟩
  · rw [← geom.origin]; cases back <;> rfl
  let x := if back then c.left else c.right
  have height : x.2 = lineYAt (d.a.eval t) (d.b.eval t) x.1 :=
    exit_height geom.edge geom.origin
  cases b with
  | none => exact ⟨geom.contact,height⟩
  | some v =>
    have hit := geom.contact
    exact intersection (p:=d.a.eval t) (q:=d.b.eval t) (z:=x) (by
      unfold orientReal
      rw [height,lineYAt]
      field_simp [(sub_pos.mpr geom.edge.2.2.1).ne']
      ring) hit.1 hit.2

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
