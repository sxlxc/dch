module

public import DCH.Merger.ClippedOwnerFinger
public import DCH.Merger.ApplyShortcuts
import Mathlib.Tactic

/-! A source edge meets the clipped chain at the endpoints of a single face. One of its labelled rows suffices to locate any surviving contact, including the second endpoint. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay ApplyShortcuts Reestablish
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q v : Point} {L R D : List Point} {x : ℝ}
local notation "B" => clippedRegion (upperClosure T) H

def Contact (l r p : Point) : Prop :=
  p.1∈Ico l.1 r.1 ∧ p.2=edgeHeight l r p.1

theorem adjacent {e : Edge} (m : e∈edges (UpperChain T)) (lt : e.l.1<e.r.1) :
    Adjacent (upperVertices T) e.l e.r := by
  have a := (edge_shape (upperChain_increasing T) m).2.resolve_left (fun h => lt.ne (congrArg Prod.fst h))
  simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using a

theorem domain (edge : Adjacent (upperVertices T) l r) (on_ : Contact l r q) (present : q∈B) :
    let k : Shortcut := ⟨l,r,edge.2.2.1⟩
    ∃a b : ℝ,k.extent B=Icc a b ∧ q.1∈Icc a b := by
  let k : Shortcut := ⟨l,r,edge.2.2.1⟩
  have hit : q.1∈k.extent B := by
    change (q.1,edgeHeight l r q.1)∈B
    rw [←on_.2]
    exact present
  have same : k.extent B=lineDomain B (edgeSlope l r) (l.2-edgeSlope l r*l.1) := by
    ext y
    change (y,k.height y)∈B ↔ _
    rw [k.height_as_affine]
    rfl
  rw [same] at hit
  change ∃a b : ℝ,k.extent B=Icc a b ∧ _
  rw [same]
  cases retained H edge with
  | missing empty => rw [empty] at hit;exact hit.elim
  | point y dom => exact ⟨y,y,by rw [dom,Icc_self],by rwa [Icc_self,←dom]⟩
  | edge e _ _ dom => exact ⟨_,_,dom,dom ▸ hit⟩

theorem reach (edge : Adjacent (upperVertices T) l r) (on_ : Contact l r q) (present : q∈B) :
    ∃p∈ClippedChain T H,Contact l r p ∧ p.1≤q.1 := by
  let k : Shortcut := ⟨l,r,edge.2.2.1⟩
  obtain ⟨a,b,dom,lo,hi⟩ := domain edge on_ present
  have vertex : facePoint k a∈ClippedChain T H :=
    extent_end (fun _ h => upperEdge_support edge _ h.1) dom (lo.trans hi) (.inl rfl)
  have low : a∈Icc l.1 r.1 := by
    change a∈Icc k.left.1 k.right.1
    rw [←k.extent_of_vertices edge.1 edge.2.1]
    exact vertex.1.1
  exact ⟨_,vertex,⟨⟨low.1,lo.trans_lt on_.1.2⟩,rfl⟩,lo⟩

theorem empty_between (edge : Adjacent (upperVertices T) l r)
    (a : Contact l r p) (b : Contact l r q) (vp : p∈B) (vq : q∈B)
    (visible : v∈ClippedChain T H) (pv : p.1<v.1) (vq' : v.1<q.1) : False := by
  let k : Shortcut := ⟨l,r,edge.2.2.1⟩
  have high := upperEdge_support edge _ visible.1.1
  rw [←discretize_exact] at vp vq
  have vert : v∈upperVertices (discretize T H) := by
    rw [upperVertices,discretize_exact]
    exact visible
  exact (SpliceView.above_intermediate k pv vq' vp vq vert a.2.ge b.2.ge).not_ge high

theorem endpoints (edge : Adjacent (upperVertices T) l r)
    (vertex : p∈ClippedChain T H) (hp : Contact l r p) :
    ∃a b : Point,∀q∈ClippedChain T H,Contact l r q → q=a ∨ q=b := by
  let k : Shortcut := ⟨l,r,edge.2.2.1⟩
  obtain ⟨u,w,dom,lo,hi⟩ := domain edge hp vertex.1
  have tip (z : ℝ) (pos : z=u ∨ z=w) : facePoint k z∈ClippedChain T H :=
    extent_end (fun _ h => upperEdge_support edge _ h.1) dom (lo.trans hi) pos
  refine ⟨facePoint k u,facePoint k w,?_⟩
  intro z alive hz
  have h : z.1∈Icc u w := by
    rw [←dom]
    change (z.1,edgeHeight l r z.1)∈B
    rw [←hz.2];exact alive.1
  rcases h.1.eq_or_lt with e|lt
  · exact Or.inl (Prod.ext e.symm (hz.2.trans (congrArg (edgeHeight l r) e.symm)))
  rcases h.2.eq_or_lt with e|gt
  · exact Or.inr (Prod.ext e (hz.2.trans (congrArg (edgeHeight l r) e)))
  have upper := upperEdge_support edge _ alive.1.1
  let D := discretize T H
  have same : upperClosure D=B := discretize_exact ..
  have now : z∈upperVertices D := by rw [upperVertices,same];exact alive
  have before : facePoint k u∈upperClosure D := same.symm ▸ (tip _ (.inl rfl)).1
  have after : facePoint k w∈upperClosure D := same.symm ▸ (tip _ (.inr rfl)).1
  exact ((SpliceView.above_intermediate k (a:=facePoint k u) (b:=facePoint k w) lt gt before after
    now le_rfl le_rfl).not_ge upper).elim

end SourceFace

end DCH.Merger
