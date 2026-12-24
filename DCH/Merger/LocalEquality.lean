module

public import DCH.Merger.Equality
import Mathlib.Tactic

/-! # Local crossing repair at an interior splice

The edited side contributes only the edges from the retained predecessor to
the retained successor. On the opposite side, only edges meeting that slab
and the two end rays can contribute. The interface takes linked subranges
and keeps the unaffected records as a separate list.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

/-- Consecutive edges through a list up to the final given anchor. -/
def edgeRun : List Point → Point → List Edge
  | [], _ => []
  | a::L, r =>
    let b := L.headD r
    ⟨a,b⟩ :: edgeRun L r

@[simp] theorem edgeRun_length (L : List Point) (r : Point) : (edgeRun L r).length = L.length := by
  induction L <;> simp_all [edgeRun]

theorem edges_append (L : List Point) (r : Point) (suffix : List Point) :
    edges (L ++ r::suffix) = edgeRun L r ++ edges (r::suffix) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons b L => simpa only [List.cons_append,edges,edgeRun,List.cons_append,List.headD_cons,
        List.cons.injEq,true_and] using ih

theorem edgeRun_endpoints {L : List Point} {r : Point} {e : Edge} (he : e ∈ edgeRun L r) :
    e.l ∈ L ∧ e.r ∈ L++[r] := by
  induction L with
  | nil => simp [edgeRun] at he
  | cons a L ih =>
    rcases List.mem_cons.mp he with rfl|he
    · refine ⟨by simp,?_⟩
      cases L <;> simp
    · obtain ⟨h₁,h₂⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h₁,List.mem_cons_of_mem _ h₂⟩

private theorem patch_span {l r : Point} {L : List Point}
    (h : (l::(L++[r])).Pairwise (fun a b => a.1 < b.1)) {p : Point}
    (hp : Graph (edgeRun (l::L) r) p) : p.1 ∈ Icc l.1 r.1 := by
  obtain ⟨e,he,hm⟩ := hp
  obtain ⟨hl,hr⟩ := edgeRun_endpoints he
  have weak : (l::(L++[r])).Pairwise (fun a b => a.1 ≤ b.1) := h.imp fun hx => hx.le
  have hleft : e.l ∈ l::(L++[r]) := by simpa using (List.mem_append_left [r] hl)
  have h₁ : l.1 ≤ e.l.1 := weak.rel_head_of_rel_head_head hleft le_rfl
  have h₂ := weak.rel_getLast_of_rel_getLast_getLast (show e.r ∈ l::(L++[r]) from hr) (by rfl)
  change e.r.1 ≤ (((l::L)++[r]).getLast _).1 at h₂
  simp only [List.getLast_concat] at h₂
  exact ⟨h₁.trans hm.1.1,hm.1.2.trans h₂⟩

/-- A local piece is either on the finite partner edge window or on one of
the partner's end rays. The call performs one intersection per visited pair. -/
def repair (patch window : List Edge) (rays : List Point) : List EqualityPiece × ℕ :=
  let visits := sweep patch window
  let finite := visits.filterMap (fun e => (intersect e.1 e.2).map EqualityPiece.finite)
  (finite ++ meetPairs rayEdge rays patch,visits.length+rays.length*patch.length)

private theorem graph_append (A B : List Edge) (p : Point) :
    Graph (A++B) p ↔ Graph A p ∨ Graph B p := by simp [Graph]; grind

theorem repair_correct (patch window : List Edge) (rays : List Point)
    (pa : patch.Pairwise Edge.Before) (pb : window.Pairwise Edge.Before)
    (va : ∀ e ∈ patch, e.Valid) (vb : ∀ e ∈ window, e.Valid) (p : Point) :
    (∃ e ∈ (repair patch window rays).1, e.On p) ↔ Graph patch p ∧
      (Graph window p ∨ ∃ a ∈ rays, Ray a p) := by
  have hs := sweep_spec patch window pa pb va vb p
  simp only [repair,List.mem_append,List.mem_filterMap,Option.map_eq_some_iff,
    meetPairs,List.mem_flatMap]
  constructor
  · rintro ⟨c,(⟨e,he,d,hd,rfl⟩|⟨a,ha,e,he,hh⟩),hc⟩
    · obtain ⟨hp,hw⟩ := hs.mp ⟨_,he,(intersect_spec ..).mp ⟨d,hd,hc⟩⟩
      exact ⟨hp,.inl hw⟩
    · obtain ⟨hr,hp⟩ := (rayEdge_spec ..).mp ⟨c,hh,hc⟩
      exact ⟨⟨e,he,hp⟩,.inr ⟨a,ha,hr⟩⟩
  · rintro ⟨hp,hw|⟨a,ha,hr⟩⟩
    · obtain ⟨e,he,hh⟩ := hs.mpr ⟨hp,hw⟩
      obtain ⟨d,hd,hc⟩ := (intersect_spec ..).mpr hh
      exact ⟨_,.inl ⟨e,he,d,hd,rfl⟩,hc⟩
    · obtain ⟨e,he,hp⟩ := hp
      obtain ⟨c,hc,hh⟩ := (rayEdge_spec ..).mpr ⟨hr,hp⟩
      exact ⟨_,.inr ⟨a,ha,e,he,hc⟩,hh⟩

/-- The two exterior runs of the partner have already passed or have not
reached the replacement slab. These are inequalities at linked range ends. -/
structure Window (B : List Edge) (lo hi : ℝ) where
  before : List Edge
  middle : List Edge
  after : List Edge
  split : B = before ++ middle ++ after
  left : ∀ e ∈ before, e.r.1 < lo
  right : ∀ e ∈ after, hi < e.l.1

theorem Window.graph {B : List Edge} {lo hi : ℝ} (w : Window B lo hi) {p : Point}
    (hp : p.1 ∈ Icc lo hi) : Graph w.middle p ↔ Graph B p := by
  conv_rhs => rw [w.split,graph_append,graph_append]
  constructor
  · exact fun h => .inl (.inr h)
  · rintro ((⟨e,he,h⟩|h)|⟨e,he,h⟩)
    · exact ((w.left e he).not_ge (hp.1.trans h.1.2)).elim
    · exact h
    · exact ((w.right e he).not_ge (h.1.1.trans hp.2)).elim

/-- Correct incremental replacement with an untouched prefix, suffix and
two end rays. The retained rows belong to features outside the new edge run.
The premise on those rows depends only on the retained features. -/
theorem repair_splice {S T : Finset Point} {pre L post : List Point} {l r : Point}
    (newChain : UpperChain S = pre ++ l::(L ++ r::post))
    (win : Window (edges (UpperChain T)) l.1 r.1)
    (retained : List EqualityPiece)
    (kept : ∀ p, (∃ c ∈ retained, c.On p) ↔ (Graph (edgeRun pre l) p ∨
      Graph (edges (r::post)) p ∨ EndRay (UpperChain S) p) ∧ p ∈ upperHull T) :
    let res := repair (edgeRun (l::L) r) win.middle (endRays (UpperChain T))
    (∀ p, ((∃ c ∈ retained, c.On p) ∨ ∃ c ∈ res.1, c.On p) ↔
      p ∈ upperHull S ∧ p ∈ upperHull T) ∧ res.2 ≤ 3*(L.length+1)+win.middle.length := by
  let patch := edgeRun (l::L) r
  have split : edges (UpperChain S) = edgeRun pre l ++ (patch ++ edges (r::post)) := by
    rw [newChain,edges_append]
    rw [show l::(L++r::post) = (l::L) ++ r::post from rfl,edges_append]
  obtain ⟨vs,os⟩ := edges_ordered (upperChain_increasing S)
  obtain ⟨vt,ot⟩ := edges_ordered (upperChain_increasing T)
  rw [split] at os vs
  rw [win.split] at ot vt
  have hsp : (l::(L++[r])).Pairwise (fun a b => a.1 < b.1) := by
    have sorted := upperChain_increasing S
    rw [newChain] at sorted
    have s := (List.pairwise_append.mp sorted).2.1
    rw [show l::(L++r::post) = (l::(L++[r]))++post by simp] at s
    exact (List.pairwise_append.mp s).1
  have ordP := (List.pairwise_append.mp (List.pairwise_append.mp os).2.1).1
  have ordW := (List.pairwise_append.mp (List.pairwise_append.mp ot).1).2.1
  have validP : ∀ e ∈ patch, e.Valid := fun e he => vs e (by simp [he])
  have validW : ∀ e ∈ win.middle, e.Valid := fun e he => vt e (by simp [he])
  constructor
  · intro p
    rw [kept,repair_correct patch win.middle _ ordP ordW validP validW,upperHull_iff_graph_or_ray p
      (S := S),split,graph_append,graph_append]
    have b := upperHull_iff_graph_or_ray (S := T) p
    rw [endRay_iff (upperChain_increasing T)] at b
    have window (h : Graph patch p) := win.graph (patch_span hsp h)
    by_cases h : Graph patch p
    · rw [window h,b]
      tauto
    · tauto
  · have cost := sweep_linear patch win.middle
    have n : patch.length = L.length+1 := by simp [patch]
    have rays : (endRays (UpperChain T)).length ≤ 2 := by
      by_cases he : UpperChain T = [] <;> simp [endRays,endColumns,he]
    have mul := Nat.mul_le_mul_right patch.length rays
    change (sweep patch win.middle).length + (endRays (UpperChain T)).length * patch.length ≤ _
    omega

end DCH.Merger.Overlay
