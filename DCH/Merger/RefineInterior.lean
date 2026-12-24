module

public import DCH.Merger.RefineRows
import Mathlib.Tactic

/-! Refine an ordinary simple site with selected endpoints. Every
refinement uses the public tree splitter. On suspension a tangent gap
completes that piece. On selection the two returned open splitters become
the child sites, both including the pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "B" => clippedRegion (upperClosure T) H

inductive Refines (read : ℝ → SiteInput S) : (p q : C) → (xs : List ℝ) → TreeSplitter.Closed ℝ xs →
    List C → ℕ → Prop
  | suspend {p q xs} {s later : TreeSplitter.Closed ℝ xs} (c : ProtectedColoring xs.length)
      (colors : SiteBits read p q xs c) (ord : xs.Pairwise (· < ·)) (hm : s.colors.Shrinks c)
      (called : (s.query ord c hm).val = .pause later) (gap : Nonempty (TangentGap p q)) :
      Refines read p q xs s [] 1
  | select {p q xs} {s : TreeSplitter.Closed ℝ xs} (c : ProtectedColoring xs.length)
      (colors : SiteBits read p q xs c) (ord : xs.Pairwise (· < ·)) (hm : s.colors.Shrinks c)
      {left right : TreeSplitter.Open ℝ} {x : ℝ} (v : C)
      (called : (s.query ord c hm).val = .split left x right)
      (origin : v.origin = (read x).p) (key : v.origin.1 = x)
      (sepL : p.right.1 < v.left.1) (sepR : v.right.1 < q.left.1)
      {a b : List C} {m n : ℕ}
      (first : Refines read p v left.items (TreeSplitter.close left) a m)
      (second : Refines read v q right.items (TreeSplitter.close right) b n) :
      Refines read p q xs s (a ++ v::b) (m+n+1)

/-- Every subdivision consumes one previously unselected input from
the interior. The selected extents are in directed disjoint order.
The final adjacency list carries a tangent certificate across each gap. -/
theorem Refines.certificate {read : ℝ → SiteInput S} {p q : C} {xs s added calls}
    (h : Refines read p q xs s added calls) (sep : p.right.1 < q.left.1) :
    calls = 2*added.length+1 ∧
      (p::(added++[q])).IsChain (fun a b => a.right.1 < b.left.1 ∧ Nonempty (TangentGap a b)) := by
  induction h with
  | suspend _ _ _ _ _ gap => simp [sep,gap]
  | @select p q xs s c colors ord hm left right x v called org key hL hR a b m n first second ih ih' =>
    obtain ⟨costA,coverA⟩ := ih hL
    obtain ⟨costB,coverB⟩ := ih' hR
    constructor
    · simp only [List.length_append,List.length_cons]; omega
    · simpa only [List.append_assoc,List.cons_append] using
        (List.isChain_cons_split.mpr ⟨coverA,coverB⟩)

private theorem index_before {xs : List ℝ} (ord : xs.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (h : xs[i] < xs[j]) : i < j := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact lt
  · exact h.false.elim
  · exact (h.asymm (ord.rel_getElem_of_lt hj hi gt)).elim

/-- Given a full simple streak, the geometric query and the actual split or
suspended cursor recursively produce the certificates. The initial state
may be a resumed splitter with the supplied shrinking geometric coloring. -/
theorem refineInterior {read : ℝ → SiteInput S} (p q : C) (xs : List ℝ)
    (s : TreeSplitter.Closed ℝ xs) (h : SiteRows read p.origin q.origin xs)
    (sep : p.right.1 < q.left.1) (inside : ∀ x ∈ xs, (read x).p ∈ interior B)
    (c : ProtectedColoring xs.length) (colors : SiteBits read p q xs c) (hm : s.colors.Shrinks c) :
    ∃ added calls, Refines read p q xs s added calls := by
  classical
  have ordered : p.origin.1 < q.origin.1 := p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1)
  let response := s.query h.sorted c hm
  have sound := response.property
  cases observed : response.val with
  | pause later =>
    rw [observed] at sound
    have all (v : Point) (r : VertexRays S v) (range : v.1 ∈ Icc p.origin.1 q.origin.1) :
        rightShadowTest r p.right ∨ leftShadowTest r q.left := by
      have hv := h.complete v r.vertex range
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hv
      have geom : (read xs[i]).p = v := eq ▸ h.lookup r.vertex range
      obtain ⟨sl,sr⟩ := (read xs[i]).ray.directions_congr r geom
      have no := mt (colors.uncolored i hi).mpr (sound.2 (i+1))
      simp only [rightShadowTest,leftShadowTest,sl,sr,geom] at no ⊢
      exact Classical.byContradiction (fun neg => no (not_or.mp neg))
    exact ⟨[],1,.suspend c colors h.sorted hm observed (coveredSite_gap p q ordered sep all)⟩
  | split l x r =>
    rw [observed] at sound
    obtain ⟨k,found,hl,hr,tip,_⟩ := sound
    obtain ⟨hk,kn⟩ := found.real
    cases k with
    | zero => omega
    | succ i =>
      have hi : i < xs.length := by omega
      simp only [Nat.succ_sub_one] at hr
      have elem : xs[i] = x := by
        rw [hl,List.take_succ_eq_append_getElem hi,List.getLast?_append] at tip
        simpa using tip
      have hit := List.getElem_mem hi
      obtain ⟨noL,noR⟩ := (colors.uncolored i hi).mp found
      obtain ⟨v,org,sepL,sepR⟩ := uncoveredPivot_select p q (read xs[i]).ray (inside _ hit) noL noR
      have key : v.origin.1 = xs[i] := (congrArg Prod.fst org).trans (h.key _ hit)
      obtain ⟨fl,fr⟩ := h.split hi
      have rowsL : SiteRows read p.origin v.origin l.items := by rw [org,hl]; exact fl
      have rowsR : SiteRows read v.origin q.origin r.items := by rw [org,hr]; exact fr
      have allL (y : ℝ) (hy : y ∈ l.items) := inside y (List.mem_of_mem_take (hl ▸ hy))
      have allR (y : ℝ) (hy : y ∈ r.items) := inside y (List.mem_of_mem_drop (hr ▸ hy))
      have left := p.origin_mem.2.trans_lt (sepL.trans_le v.origin_mem.1)
      have right := v.origin_mem.2.trans_lt (sepR.trans_le q.origin_mem.1)
      have pm := h.complete p.origin p.rays.vertex ⟨le_rfl,ordered.le⟩
      have qm := h.complete q.origin q.rays.vertex ⟨ordered.le,le_rfl⟩
      obtain ⟨j,hj,hp⟩ := List.mem_iff_getElem.mp pm
      obtain ⟨k,hk,hq⟩ := List.mem_iff_getElem.mp qm
      have lt₁ := index_before h.sorted hj hi (hp ▸ key ▸ left)
      have lt₂ := index_before h.sorted hi hk (hq ▸ key ▸ right)
      have smallerL : l.items.length < xs.length := by simp [hl]; omega
      have smallerR : r.items.length < xs.length := by simp [hr]; omega
      obtain ⟨cL,hL⟩ := rowsL.coloring p v
      obtain ⟨cR,hR⟩ := rowsR.coloring v q
      obtain ⟨a,m,first⟩ := refineInterior p v l.items (TreeSplitter.close l) rowsL sepL allL cL hL
        (TreeSplitter_close_shrinks l cL)
      obtain ⟨b,n,second⟩ := refineInterior v q r.items (TreeSplitter.close r) rowsR sepR allR cR hR
        (TreeSplitter_close_shrinks r cR)
      exact ⟨_,_,.select c colors h.sorted hm v observed (elem ▸ org) (key.trans elem) sepL sepR first second⟩
termination_by xs.length

end DCH.Merger
