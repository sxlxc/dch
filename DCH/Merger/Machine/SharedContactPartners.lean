module

public import DCH.Merger.SharedContactVertices
public import DCH.Merger.SpliceClipArray
public import DCH.Merger.Machine.PhysicalChain
import Mathlib.Tactic

/-! Obtain the opposite source occurrence of a newly shared vertex from
the endpoints carried by an equality record. Long collinear overlaps are
handled by the generating edges, including when the shared vertex is
strictly inside the whole overlap. Repeated requests agree on the address. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open Overlay Set
open scoped Classical

theorem fresh_iff {v : SpliceView} {T U : Finset Point} (valid : v.Valid T U) {p : Point}
    (vertex : p∈UpperChain U) : v.InEdit p.1 ↔ p∈v.fresh := by
  refine ⟨?_,valid.fresh_column p⟩
  intro inside
  have mk := valid.after.increasing
  change (v.prefixPart++v.leftEnd.toList++v.fresh++v.rightEnd.toList++v.suffixPart).Pairwise _ at mk
  rw [←valid.after.canonical] at vertex
  simp only [SpliceView.newList,List.mem_append] at vertex
  rcases vertex with (((pre|l)|m)|r)|post
  · cases pos : v.leftEnd with
    | none => simp [valid.left pos] at pre
    | some z =>
      have inc := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp mk).1).1).1
      exact ((inside.1 z pos).asymm ((List.pairwise_append.mp inc).2.2 p pre z (by simp [pos]))).elim
  · exact ((inside.1 p (Option.mem_toList.mp l)).false).elim
  · exact m
  · exact ((inside.2 p (Option.mem_toList.mp r)).false).elim
  · cases pos : v.rightEnd with
    | none => simp [valid.right pos] at post
    | some z =>
      have lt := (List.pairwise_append.mp mk).2.2 z (List.mem_append_right _ (show z∈v.rightEnd.toList by simp [pos])) p post
      exact ((inside.2 z pos).asymm lt).elim

/-- Endpoints that survive clipping retain a source shell. A synthetic
cutting point may have no source shell. -/
structure Ends where
  lo : Option Cell
  hi : Option Cell

def Ends.cells (e : Ends) := e.lo.toList++e.hi.toList

structure Ends.Rep (links : Ends) (edge : Edge) (src : List Cell) : Prop where
  lower : ∀ c∈links.lo,c∈src ∧ c.point=edge.l
  upper : ∀ c∈links.hi,c∈src ∧ c.point=edge.r
  original : ∀ c∈src,(c.point=edge.l → links.lo=some c) ∧ (c.point=edge.r → links.hi=some c)

theorem Ends.Rep.mem {links edge src} (rep : Ends.Rep links edge src) (x : Cell) :
    x∈links.cells ↔ x∈src ∧ (x.point=edge.l ∨ x.point=edge.r) := by
  constructor
  · intro m;rcases List.mem_append.mp m with m|m
    · obtain ⟨hm,e⟩ := rep.lower x (Option.mem_toList.mp m);exact ⟨hm,.inl e⟩
    · obtain ⟨hm,e⟩ := rep.upper x (Option.mem_toList.mp m);exact ⟨hm,.inr e⟩
  · rintro ⟨m,l|r⟩
    · exact List.mem_append_left _ (Option.mem_toList.mpr ((rep.original x m).1 l))
    · exact List.mem_append_right _ (Option.mem_toList.mpr ((rep.original x m).2 r))

structure Row where
  edges : Edge×Edge
  left : Ends
  right : Ends

def Row.pairs (r : Row) := r.left.cells.flatMap fun l => r.right.cells.map (l,·)

def inPacket (v : SpliceView) (x : ℝ) :=
  v.leftEnd.all (fun l => decide (l.1<x)) && v.rightEnd.all (fun r => decide (x<r.1))

theorem inPacket_spec (v : SpliceView) (x : ℝ) : inPacket v x=true ↔ v.InEdit x := by
  cases l : v.leftEnd <;> cases r : v.rightEnd <;> simp [inPacket,SpliceView.InEdit,l,r]

/-- The two neighbor columns are fixed during the pass. Each contact
requires at most four coordinate comparisons and four packet tests. -/
def Row.jobs (v : SpliceView) (r : Row) := r.pairs.filter fun ab =>
  inPacket v ab.1.point.1 && decide (ab.1.point=ab.2.point)

def jobs (v : SpliceView) (rs : List Row) := rs.flatMap (Row.jobs v)

theorem Row.jobs_length (v : SpliceView) (r : Row) : (r.jobs v).length≤4 := by
  apply (List.length_filter_le ..).trans
  obtain ⟨m,⟨l,a⟩,⟨b,c⟩⟩ := r
  cases l <;> cases a <;> cases b <;> cases c <;> simp [pairs,Ends.cells]

theorem jobs_length (v : SpliceView) (rs : List Row) : (jobs v rs).length≤4*rs.length := by
  induction rs with
  | nil => simp [jobs]
  | cons r rs ih =>
    have n := r.jobs_length v
    change (r.jobs v++jobs v rs).length≤_
    rw [List.length_append,List.length_cons,Nat.mul_succ]
    omega

/-- Refined contact rows cover the edited open slab. The opposite chain
enters this interface only through the source links on the two endpoints. -/
structure LocalRows (v : SpliceView) (rs : List Row) (A B : Finset Point) (H K : Finset Shortcut)
    (src other : List Cell) : Prop where
  left : ∀r∈rs,r.left.Rep r.edges.1 src
  right : ∀r∈rs,r.right.Rep r.edges.2 other
  covers : ∀m∈meetings (UpperChain (discretize A H)) (UpperChain (discretize B K)),∀p∈v.fresh,m.c.On p →
    ∃r∈rs,r.edges=(m.a,m.b)

theorem jobs_exact {v : SpliceView} {T A B : Finset Point} {H K : Finset Shortcut} {src other : List Cell} {rs : List Row}
    (valid : v.Valid T A) (aCuts : ∀k∈H,k.Local (upperClosure B) (upperClosure A))
    (bCuts : ∀k∈K,k.Local (upperClosure A) (upperClosure B))
    (asc : src.map Cell.point=UpperChain A) (bsc : other.map Cell.point=UpperChain B)
    (rows : LocalRows v rs A B H K src other) (x y : Cell) :
    (x,y)∈jobs v rs ↔ x∈src ∧ y∈other ∧ x.point∈v.fresh ∧ x.point=y.point := by
  constructor
  · intro inc
    obtain ⟨r,hm,m⟩ := List.mem_flatMap.mp inc
    obtain ⟨pair,ok⟩ := List.mem_filter.mp m
    obtain ⟨a,ha,o⟩ := List.mem_flatMap.mp pair
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp o
    obtain ⟨ex,ey⟩ := Prod.mk.inj eq
    subst a;subst b
    have xc := ((rows.left r hm).mem x).mp ha
    have yc := ((rows.right r hm).mem y).mp hb
    obtain ⟨window,same⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨xc.1,yc.1,(fresh_iff valid (asc ▸ List.mem_map_of_mem (f:=Cell.point) xc.1)).mp ((inPacket_spec ..).mp window),of_decide_eq_true same⟩
  · rintro ⟨xm,ym,fresh,eq⟩
    have ax := mem_upperChain.mp (asc ▸ List.mem_map_of_mem (f:=Cell.point) xm)
    have bx := mem_upperChain.mp (bsc ▸ List.mem_map_of_mem (f:=Cell.point) ym)
    obtain ⟨⟨m,mm,on⟩,ends⟩ := shared_contact_edges aCuts bCuts ax (eq ▸ bx)
    obtain ⟨r,rm,match_⟩ := rows.covers m mm x.point fresh on
    obtain ⟨l,u⟩ := ends m mm on
    have a := ((rows.left r rm).mem x).mpr ⟨xm,by rwa [match_]⟩
    have b := ((rows.right r rm).mem y).mpr ⟨ym,by rwa [match_,←eq]⟩
    exact List.mem_flatMap.mpr ⟨r,rm,List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨x,a,List.mem_map_of_mem b⟩,Bool.and_eq_true_iff.mpr ⟨(inPacket_spec ..).mpr (valid.fresh_column x.point fresh),decide_eq_true eq⟩⟩⟩

end DCH.Merger.Physical.SharedHandle.ContactPartners
