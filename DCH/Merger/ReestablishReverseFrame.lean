module

public import DCH.Merger.ReestablishPaidOpen
public import DCH.Merger.SpliceBypass
import Mathlib.Tactic

/-! Outside the replacement anchors the two source links, and hence both
shadow tests, remain exact. Reverse equality records keep their actual
source edge and selected certificates keep both actual exit points. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter OracleArray
variable {S V T : Finset Point} {K : Finset Shortcut} {v : SpliceView} {l r : Point}
local notation "C" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "Rev" => EdgeEquality V S K
local notation "Old" => SiteEnd V S K
local notation "End" => SiteEnd T S K

structure ReverseWing (v : SpliceView) (V T : Finset Point) (l r : Point) (rightSide : Bool) where
  edit : v.Valid V T
  left : v.leftEnd=some l
  right : v.rightEnd=some r

namespace ReverseWing
variable {d : Bool} (w : ReverseWing v V T l r d)

def Before (x : ℝ) := if d then r.1<x else x<l.1
include w

/-- A strict exterior column has exactly the same two neighbors. -/
theorem neighbors {z : Point} (vertex : z∈upperVertices T) (out : Before (l:=l) (r:=r) (d:=d) z.1) :
    ∃ n : Neighbors, n.point=z ∧ n.Valid V ∧ n.Valid T := by
  cases d
  · exact w.edit.before_left_target w.left (upperVertices_subset _ vertex) out
  · exact w.edit.after_right_target w.right (upperVertices_subset _ vertex) out

theorem retained {z : Point} (vertex : z∈upperVertices V) (out : Before (l:=l) (r:=r) (d:=d) z.1) : z∈upperVertices T := by
  apply retained_vertex w.edit vertex
  intro eq
  cases d
  · exact (lt_irrefl z.1) (out.trans ((w.edit.old_left_link w.left).2.2.1.trans_eq (congrArg Prod.fst eq.symm)))
  · exact (lt_irrefl z.1) (((congrArg Prod.fst eq).trans_lt (w.edit.old_right_link w.right).2.2.1).trans out)

theorem directions {p q : Point} (old : VertexRays V p) (new : VertexRays T q) (same : p=q)
    (out : Before (l:=l) (r:=r) (d:=d) p.1) : old.toRight=new.toRight ∧ old.toLeft=new.toLeft := by
  subst q
  obtain ⟨n,at_,a,b⟩ := w.neighbors new.vertex out
  have lv := old.directions_congr (n.siteInput a).ray at_.symm
  have rv := (n.siteInput b).ray.directions_congr new at_
  exact ⟨lv.1.trans rv.1,lv.2.trans rv.2⟩

theorem edge (e : Rev) (out : Before (l:=l) (r:=r) (d:=d) e.point.1) : Adjacent (upperVertices T) e.l e.r := by
  cases d
  · change e.point.1<l.1 at out
    have lr := e.edge.2.2.2 l (w.edit.old_left_link w.left).1 (e.column.1.trans out)
    have surv (z : Point) (h : z∈upperVertices V) (le : z.1≤l.1) := retained_vertex w.edit h
      (fun eq => (le.trans_lt (w.edit.old_left_link w.left).2.2.1).ne (congrArg Prod.fst eq))
    refine ⟨surv _ e.edge.1 (e.column.1.trans out).le,surv _ e.edge.2.1 lr,e.edge.2.2.1,?_⟩
    intro z hz lt
    apply le_of_not_gt
    intro bad
    obtain ⟨n,eq,old,_⟩ := w.edit.before_left_target w.left (upperVertices_subset _ hz) (bad.trans_le lr)
    exact bad.not_ge (e.edge.2.2.2 z (eq ▸ old.vertex) lt)
  · change r.1<e.point.1 at out
    have rl : r.1≤e.l.1 := le_of_not_gt (fun lt => (out.trans e.column.2).not_ge (e.edge.2.2.2 r (w.edit.old_right_link w.right).2.1 lt))
    have surv (z : Point) (h : z∈upperVertices V) (le : r.1≤z.1) := retained_vertex w.edit h
      (fun eq => ((w.edit.old_right_link w.right).2.2.1.trans_le le).ne (congrArg Prod.fst eq.symm))
    refine ⟨surv _ e.edge.1 rl,surv _ e.edge.2.1 (out.trans e.column.2).le,e.edge.2.2.1,?_⟩
    intro z hz lt
    obtain ⟨n,eq,old,_⟩ := w.edit.after_right_target w.right (upperVertices_subset _ hz) (rl.trans_lt lt)
    exact e.edge.2.2.2 z (eq ▸ old.vertex) lt

def crossing (e : Rev) (out : Before (l:=l) (r:=r) (d:=d) e.point.1) : EdgeEquality T S K :=
  ⟨e.point,e.l,e.r,w.edge e out,e.along,e.column,e.facing⟩

/-- Carry over both ray times. The links prove that they hit the same
positions on the stationary clipped chain. -/
def selected (p : C) (out : Before (l:=l) (r:=r) (d:=d) p.origin.1) : New := by
  let ray := (VertexRays.exists_at (w.retained p.rays.vertex out)).some
  have keep := w.directions p.rays ray rfl out
  exact ⟨p.origin,ray,p.inside,p.leftTime,p.rightTime,p.leftPos,p.rightPos,
    by simpa only [VertexRays.leftPoint,←keep.1] using p.leftExit,
    by simpa only [VertexRays.rightPoint,←keep.2] using p.rightExit⟩

theorem left_exit (p : C) (out : Before (l:=l) (r:=r) (d:=d) p.origin.1) : (w.selected p out).left=p.left := by
  let s := w.selected p out
  exact congrArg (fun m => match m with | none => (p.origin.1,p.origin.2+p.leftTime) | some t => (p.origin.1-p.leftTime,p.origin.2-p.leftTime*t)) (w.directions p.rays s.rays rfl out).1.symm

theorem right_exit (p : C) (out : Before (l:=l) (r:=r) (d:=d) p.origin.1) : (w.selected p out).right=p.right := by
  let s := w.selected p out
  exact congrArg (fun m => match m with | none => (p.origin.1,p.origin.2+p.rightTime) | some t => (p.origin.1+p.rightTime,p.origin.2+p.rightTime*t)) (w.directions p.rays s.rays rfl out).2.symm

def endpoint (p : Old) (out : Before (l:=l) (r:=r) (d:=d) p.point.1) : End :=
  match p with | .selected s => .selected (w.selected s out) | .equality e => .equality (w.crossing e out)

@[simp] theorem point (p : Old) (out : Before (l:=l) (r:=r) (d:=d) p.point.1) : (w.endpoint p out).point=p.point := by cases p <;> rfl

theorem colors (a : SiteInput V) (b : SiteInput T) (eq : a.p=b.p) (out : Before (l:=l) (r:=r) (d:=d) a.p.1) (red blue : Option Point) :
    a.test red blue=b.test red blue := by
  have h := w.directions a.ray b.ray eq out
  simp only [SiteInput.test,h.1,h.2,eq]

end ReverseWing
end DCH.Merger.Historical
