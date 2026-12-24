module

public import DCH.Merger.ClippedPacketFingers
public import DCH.Merger.ShortcutExtentWrites
import Mathlib.Tactic

/-! Recover the clipped predecessor of an original source vertex directly
from its owner. A surviving uncut vertex is its own predecessor. An owned
vertex uses the actual ends of its moving cut, including a source vertex
at a vertical extreme of the entire chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

def facePoint (k : Shortcut) (x : ℝ) : Point := (x,k.height x)

theorem extent_end {B : Set Point} {k : Shortcut} {lo hi x : ℝ}
    (support : ∀p∈B,p.2≤k.height p.1) (dom : k.extent B=Icc lo hi)
    (width : lo≤hi) (last : x=lo ∨ x=hi) : facePoint k x∈B.extremePoints ℝ := by
  have on (y : ℝ) : facePoint k y∈B ↔ y∈Icc lo hi := Set.ext_iff.mp dom y
  refine ⟨(on x).mpr (by rcases last with rfl|rfl <;> simp [width]),?_⟩
  intro a ha b hb seg
  obtain ⟨u,v,hu,hv,total,line⟩ := seg
  have col := congrArg Prod.fst line
  have height := congrArg Prod.snd line
  change u*a.1+v*b.1=x at col
  change u*a.2+v*b.2=k.height x at height
  have affine : u*k.height a.1+v*k.height b.1=k.height x := by
    simp only [Shortcut.height_as_affine]
    linear_combination edgeSlope k.left k.right*col+(k.left.2-edgeSlope k.left k.right*k.left.1)*total
  have aa := support _ ha
  have bb := support _ hb
  have ay : a.2=k.height a.1 := aa.antisymm (by
    by_contra! lt; linarith [mul_lt_mul_of_pos_left lt hu,mul_le_mul_of_nonneg_left bb hv.le])
  have by_ : b.2=k.height b.1 := bb.antisymm (by
    by_contra! lt; linarith [mul_lt_mul_of_pos_left lt hv,mul_le_mul_of_nonneg_left aa hu.le])
  have ar := (on a.1).mp (by simpa only [facePoint,←ay,Prod.mk.eta] using ha)
  have br := (on b.1).mp (by simpa only [facePoint,←by_,Prod.mk.eta] using hb)
  have ax : a.1=x := by
    rcases last with rfl|rfl
    · apply le_antisymm _ ar.1
      by_contra! gt
      nlinarith [mul_pos hu (sub_pos.mpr gt),mul_nonneg hv.le (sub_nonneg.mpr br.1),congrArg (·*x) total]
    · apply le_antisymm ar.2
      by_contra! gt
      nlinarith [mul_pos hu (sub_pos.mpr gt),mul_nonneg hv.le (sub_nonneg.mpr br.2),congrArg (·*x) total]
  exact Prod.ext ax (ay.trans (congrArg k.height ax))

/-- The point returned by the owner lookup is an actual chain row,
and it maximizes the abscissa among the clipped vertices at or before
the query column. -/
def Predecessor (D : Finset Point) (x : ℝ) (p : Point) : Prop :=
  p∈UpperChain D ∧ p.1≤x ∧ ∀q∈UpperChain D,q.1≤x → q.1≤p.1

def predecessorOf (v : MarkedVertex) (get : Shortcut→CutGuard) : Point :=
  match v.owner with
  | none => v.p
  | some k =>
    let g := get k
    facePoint k (if v.p.1<g.hi then g.lo else g.hi)

theorem owner_predecessor {T : Finset Point} {H : Finset Shortcut} {g : CutGuard} {k : Shortcut} (hk : k∈H)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun s => s.extent (upperClosure T)))
    (dom : k.extent (upperClosure T)=Icc g.lo g.hi) {x : ℝ} (inside : x∈Icc g.lo g.hi) :
    Predecessor (discretize T H) x (facePoint k (if x<g.hi then g.lo else g.hi)) := by
  let D := discretize T H
  have closed := (k.extent_survives hk sep).trans dom
  have support (p : Point) (m : p∈clippedRegion (upperClosure T) H) := (mem_clippedRegion.mp m).2 k hk
  have extreme (y : ℝ) (m : y=g.lo ∨ y=g.hi) : facePoint k y∈upperVertices D := by
    simpa only [D,upperVertices,discretize_exact] using extent_end support closed g.width m
  by_cases before : x<g.hi
  · rw [ite_eq_left before]
    refine ⟨mem_upperChain.mpr (extreme _ (.inl rfl)),inside.1,?_⟩
    intro q m qx
    by_contra! late
    have vertex : q∈upperVertices D := mem_upperChain.mp m
    have high := upperVertex_strictly_above_chord vertex (extreme _ (.inl rfl)).1 (extreme _ (.inr rfl)).1 late (qx.trans_lt before)
    have base : q∈clippedRegion (upperClosure T) H := (discretize_exact T H) ▸ vertex.1
    have line : k.height q.1≤edgeHeight (facePoint k g.lo) (facePoint k g.hi) q.1 := by
      rw [k.height_as_affine]
      apply edgeHeight_ge_in_slab (inside.1.trans_lt before) _ _ ⟨late.le,qx.trans before.le⟩
      · exact (k.height_as_affine _).symm.le
      · exact (k.height_as_affine _).symm.le
    exact (line.trans_lt high).not_ge (support q base)
  · have eq := inside.2.antisymm (le_of_not_gt before)
    rw [ite_eq_right before]
    exact ⟨mem_upperChain.mpr (extreme _ (.inr rfl)),eq.symm.le,fun _ _ qx => qx.trans_eq eq⟩

theorem predecessorOf_correct {T : Finset Point} {H guards} (v : MarkedVertex)
    (vert : v.p∈upperVertices T) (owner : v.Valid H)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun s => s.extent (upperClosure T)))
    (index : CreateShortcuts.Extents T H guards) (get : Shortcut→CutGuard)
    (addresses : ShortcutExtentRepair.Addressed guards get) :
    Predecessor (discretize T H) v.p.1 (predecessorOf v get) := by
  cases h : v.owner with
  | none =>
    have clipped := v.project_mem owner vert sep
    have extreme : v.p∈ClippedChain T H :=
      inter_extremePoints_subset_extremePoints_of_subset (show clippedRegion (upperClosure T) H⊆upperClosure T from fun _ mem => mem.1)
        ⟨by simpa [MarkedVertex.project,h] using clipped,vert⟩
    exact ⟨mem_upperChain.mpr (by simpa only [predecessorOf,h,upperVertices,discretize_exact,ClippedChain] using extreme),by simp [predecessorOf,h],
      fun _ _ hq => by simpa [predecessorOf,h] using hq⟩
  | some k =>
    obtain ⟨hk,cut⟩ := (owner _).mp h
    obtain ⟨g,gm,eq⟩ := (index.members k).mp hk
    have handle : get k=g := eq ▸ addresses g gm
    have dom : k.extent (upperClosure T)=Icc g.lo g.hi := eq ▸ index.geometry g gm
    have mem : v.p.1∈k.extent (upperClosure T) := by
      obtain ⟨y,vy,inside⟩ := vert.1
      exact ⟨y,cut.le.trans vy,inside⟩
    simpa only [predecessorOf,h,handle] using owner_predecessor hk sep dom (dom ▸ mem)

theorem Predecessor.cursor {D : Finset Point} {x : ℝ} {p : Point} (pred : Predecessor D x p) :
    ∃ cur : Reestablish.Cursor (UpperChain D) x,cur.before.head?=some p := by
  obtain ⟨P,Q,split⟩ := List.append_of_mem pred.1
  have asc := upperChain_increasing D
  rw [split] at asc
  obtain ⟨_,post,cross⟩ := List.pairwise_append.mp asc
  have lower (z : Point) (m : z∈p::P.reverse) : z.1≤x :=
    (List.mem_cons.mp m).elim (fun eq => eq ▸ pred.2.1)
      (fun cap => (cross _ (List.mem_reverse.mp cap) p List.mem_cons_self).le.trans pred.2.1)
  have upper (z : Point) (m : z∈Q) : x<z.1 := by
    by_contra! bad
    exact ((List.pairwise_cons.mp post).1 _ m).not_ge (pred.2.2 _ (split ▸ List.mem_append_right _ (.tail _ m)) bad)
  refine ⟨⟨p::P.reverse,Q,?_,lower,upper⟩,rfl⟩
  simpa only [List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append] using split

theorem cursor_parts {D : List Point} {x : ℝ} (c : Reestablish.Cursor D x) :
    (D.filter (fun p => decide (p.1≤x)))=c.before.reverse ∧ (D.filter (fun p => decide (x<p.1)))=c.after := by
  have split (f : Point→Bool) := congrArg (List.filter f) c.repr
  constructor
  · exact (split _).trans (by
      rw [List.filter_append,List.filter_eq_self.mpr (fun p m => decide_eq_true (c.lower _ (List.mem_reverse.mp m))),
        List.filter_eq_nil_iff.mpr (fun p m => by simp [not_le.mpr (c.upper _ m)]),List.append_nil])
  · exact (split _).trans (by
      rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun p m => by simp [not_lt.mpr (c.lower _ (List.mem_reverse.mp m))]),
        List.filter_eq_self.mpr (fun p m => decide_eq_true (c.upper _ m)),List.nil_append])

theorem cursor_unique {D x} (a b : Reestablish.Cursor D x) : a=b := by
  have left := (cursor_parts a).1.symm.trans (cursor_parts b).1
  have right := (cursor_parts a).2.symm.trans (cursor_parts b).2
  cases a;cases b;simp_all

end DCH.Merger.ApplyShortcuts
