module

public import DCH.Merger.FaceCover
public import DCH.Merger.Boundary
import Mathlib.Tactic

/-! A finite polygonal representation of the clipped outer region, also when
its cutting points have moved into old edge interiors. Retain the endpoints
of the faces on the original supporting lines and on the shortcut lines.
Their number is linear in the number of original edges and shortcuts. -/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

namespace LineFace
variable {B : Set Point} {m b : ℝ}

def endpoints : LineFace B m b → Finset Point
  | .missing _ => ∅
  | .point x _ => {(x,m*x+b)}
  | .edge e _ _ _ => {e.a,e.b}

theorem endpoints_card (f : LineFace B m b) : f.endpoints.card ≤ 2 := by
  cases f <;> simp [endpoints]
  exact (Finset.card_insert_le ..).trans_eq (by simp)

theorem endpoints_mem (f : LineFace B m b) : (f.endpoints : Set Point) ⊆ B := by
  intro p hp
  cases f with
  | missing => simp [endpoints] at hp
  | point x dom =>
    obtain rfl : p=(x,m*x+b) := by simpa [endpoints] using hp
    exact (show x ∈ lineDomain B m b from dom ▸ mem_singleton x)
  | edge e _ _ _ =>
    rcases (by simpa [endpoints] using hp : p=e.a ∨ p=e.b) with rfl | rfl
    · exact e.leftMem
    · exact e.rightMem

theorem generates (f : LineFace B m b) (convex : Convex ℝ B) {p : Point} (inside : p ∈ B)
    (on : p.2 = m*p.1+b) : p ∈ upperClosure f.endpoints := by
  have x : p.1 ∈ lineDomain B m b := by change (p.1,m*p.1+b)∈B; rwa [←on]
  cases f with
  | missing none => rw [none] at x; exact x.elim
  | point t only =>
    rw [only,mem_singleton_iff] at x
    apply subset_upperClosure
    exact Finset.mem_singleton.mpr (Prod.ext x (by simpa only [←x] using on))
  | edge e hm hb dom =>
    rw [dom] at x
    have seg := (e.graph_mem convex x).1
    rw [hm,hb,←on] at seg
    apply (convex_upperClosure _).segment_subset _ _ seg
    · apply subset_upperClosure; simp [endpoints]
    · apply subset_upperClosure; simp [endpoints]

end LineFace
namespace Merger.Overlay
variable (T : Finset Point) (H : Finset Shortcut)
local notation "B" => clippedRegion (upperClosure T) H

def originalFaceEnds (e : Edge) : Finset Point :=
  if adj : Adjacent (upperVertices T) e.l e.r then (retained H adj).endpoints
  else if e.l ∈ B then {e.l} else ∅

def discretize : Finset Point :=
  ((edges (UpperChain T)).toFinset.biUnion (originalFaceEnds T H)) ∪
    H.attach.biUnion (fun s => (s.val.face (T := T) s.property).endpoints)

theorem discretize_card : (discretize T H).card ≤ 2*((UpperChain T).length+H.card) := by
  have bound {α : Type} (s : Finset α) (f : α → Finset Point) (small : ∀ a, (f a).card ≤ 2) :
      (s.biUnion f).card ≤ s.card*2 := by
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun a (_ : a ∈ s) => small a)).trans_eq (by simp))
  have left := bound (edges (UpperChain T)).toFinset (originalFaceEnds T H) (fun e => by
    unfold originalFaceEnds
    split
    · exact LineFace.endpoints_card _
    · split <;> simp)
  have right := bound H.attach (fun s => (s.val.face (T := T) s.property).endpoints) (fun _ => LineFace.endpoints_card _)
  have size := List.toFinset_card_le (edges (UpperChain T))
  simp only [edges_length,Finset.card_attach] at size right
  exact (Finset.card_union_le ..).trans (show _ ≤ 2*((UpperChain T).length+H.card) by omega)

theorem discretize_subset : (discretize T H : Set Point) ⊆ B := by
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  · obtain ⟨e,_,h⟩ := Finset.mem_biUnion.mp h
    unfold originalFaceEnds at h
    split at h
    · exact LineFace.endpoints_mem _ h
    · split at h
      next kept => exact (Finset.mem_singleton.mp h) ▸ kept
      next => simp at h
  · obtain ⟨c,_,h⟩ := Finset.mem_biUnion.mp h
    exact LineFace.endpoints_mem _ h

/-- The represented finite chain generates the full closed region, including
both vertical end rays and the degenerate empty and one-column cases. -/
theorem discretize_exact : upperClosure (discretize T H) = B := by
  apply Set.Subset.antisymm
  · rintro p ⟨y,le,inside⟩
    have higher := convexHull_min (discretize_subset T H) (convex_clippedRegion (convex_upperClosure T) H) inside
    exact clipped_below higher rfl le
  · intro p hp
    have ⟨orig,cut⟩ := mem_clippedRegion.mp hp
    have ⟨domain,below⟩ := closure_iff_roof.mp orig
    let list := UpperChain T
    let ys := insert (roof list p.1) (H.image fun c => c.height p.1)
    let y := ys.min' (Finset.insert_nonempty ..)
    have ymem : y ∈ ys := Finset.min'_mem ..
    have low (z) (hz : z ∈ ys) : y ≤ z := ys.min'_le _ hz
    have y₀ : y ≤ roof list p.1 := low _ (Finset.mem_insert_self ..)
    have y₁ (s) (hs : s ∈ H) : y ≤ s.height p.1 := low _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
    have inClip : (p.1,y) ∈ B := mem_clippedRegion.mpr ⟨closure_iff_roof.mpr ⟨domain,y₀⟩,y₁⟩
    have pbelow : p.2 ≤ y := by
      apply Finset.le_min'
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact below
      · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
        exact cut _ hc
    suffices z : (p.1,y) ∈ upperClosure (discretize T H) by
      obtain ⟨u,hu,mem⟩ := z; exact ⟨u,pbelow.trans hu,mem⟩
    rcases Finset.mem_insert.mp ymem with yeq|active
    · obtain ⟨e,he,on⟩ := (graph_roof (upperChain_increasing T) (p.1,y)).mpr ⟨domain,yeq⟩
      have incl : (originalFaceEnds T H e : Set Point) ⊆ discretize T H :=
        fun z hz => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,hz⟩)
      apply upperClosure_mono incl
      rcases (edge_shape (upperChain_increasing T) he).2 with degen|adj
      · have hx := on.1
        rw [←degen] at hx
        have eq := Edge.at_left on (hx.2.antisymm hx.1)
        have vert := eq ▸ inClip
        apply subset_upperClosure
        have bad : ¬Adjacent (upperVertices T) e.l e.r := fun h => h.2.2.1.ne (congrArg Prod.fst degen)
        simp only [originalFaceEnds,bad,↓reduceDIte,vert,↓reduceIte,Finset.mem_coe,Finset.mem_singleton]
        exact eq
      · have good : Adjacent (upperVertices T) e.l e.r := by
          simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using adj
        simp only [originalFaceEnds,good,↓reduceDIte]
        apply (retained H good).generates (convex_clippedRegion (convex_upperClosure T) H) inClip
        have height := on.2
        dsimp [edgeHeight] at height ⊢
        linarith
    · obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp active
      have sub : ((c.face (T := T) hc).endpoints : Set Point) ⊆ discretize T H :=
        fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨c,hc⟩,Finset.mem_attach ..,hz⟩)
      apply upperClosure_mono sub
      apply (c.face hc).generates (convex_clippedRegion (convex_upperClosure T) H) inClip
      exact eq.symm.trans (c.height_as_affine _)

end Merger.Overlay
end DCH
