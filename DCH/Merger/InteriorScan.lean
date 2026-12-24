module

public import DCH.Merger.BatchExits
import Mathlib.Tactic

/-! # The candidate input stream for static certificate creation

On the common interior columns, the next query advances the outer cursor
only when it passes the edge's right endpoint. The comparison with the
edge height then classifies the query as inside, on, or above the roof.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

def insideColumns (L : List Point) (x : ℝ) : Bool :=
  match endColumns L with
  | [a,b] => decide (a < x ∧ x < b)
  | _ => false

theorem insideColumns_iff {L : List Point} (hs : L.Pairwise (fun p q => p.1 < q.1)) (x : ℝ) :
    insideColumns L x = true ↔ InnerSpan L x := by
  by_cases empty : L = []
  · simp [empty,insideColumns,endColumns,InnerSpan]
  have weak : L.Pairwise (fun p q => p.1 ≤ q.1) := hs.imp fun h => h.le
  simp only [insideColumns,endColumns,empty,↓reduceDIte,decide_eq_true_eq,InnerSpan]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨⟨_,List.head_mem empty,hl⟩,⟨_,List.getLast_mem empty,hr⟩⟩
  · rintro ⟨⟨p,hp,hl⟩,⟨q,hq,hr⟩⟩
    exact ⟨lt_of_le_of_lt (weak.rel_head_of_rel_head_head hp le_rfl) hl,
      lt_of_lt_of_le hr (weak.rel_getLast_of_rel_getLast_getLast hq le_rfl)⟩

def classify : List Point → List Edge → List Point × ℕ
  | [], _ => ([],0)
  | _::_, [] => ([],0)
  | p::P, e::E =>
    if e.r.1 < p.1 then
      let (result,k) := classify (p::P) E
      (result,k+1)
    else
      let (result,k) := classify P (e::E)
      (if p.2 < edgeHeight e.l e.r p.1 then p::result else result,k+1)
termination_by X E => X.length+E.length
decreasing_by all_goals simp

private theorem classify_spec (X : List Point) (E : List Edge) (y : ℝ → ℝ)
    (sorted : X.Pairwise (fun p q => p.1 ≤ q.1)) (ord : E.Pairwise Edge.Before)
    (valid : ∀ e ∈ E, e.Valid)
    (cover : ∀ p ∈ X, ∃ e ∈ E, p.1 ∈ Icc e.l.1 e.r.1)
    (consistent : ∀ e ∈ E, ∀ p ∈ X, p.1 ∈ Icc e.l.1 e.r.1 → edgeHeight e.l e.r p.1 = y p.1) :
    (classify X E).1 = X.filter (fun p => decide (p.2 < y p.1)) ∧
    (classify X E).2 ≤ X.length+E.length := by
  cases X with
  | nil => simp [classify]
  | cons p X =>
    cases E with
    | nil => simpa using cover p (by simp)
    | cons e E =>
      by_cases past : e.r.1 < p.1
      · have tailCover (q : Point) (hq : q ∈ p::X) : ∃ u ∈ E, q.1 ∈ Icc u.l.1 u.r.1 := by
          obtain ⟨u,hu,hw⟩ := cover q hq
          refine ⟨u,(List.mem_cons.mp hu).resolve_left ?_,hw⟩
          rintro rfl
          have le : p.1 ≤ q.1 := by
            rcases List.mem_cons.mp hq with rfl|h
            · rfl
            · exact (List.pairwise_cons.mp sorted).1 q h
          exact past.not_ge (le.trans hw.2)
        obtain ⟨result,cost⟩ := classify_spec (p::X) E y sorted (List.pairwise_cons.mp ord).2
          (fun u hu => valid u (List.mem_cons_of_mem _ hu)) tailCover (fun u hu => consistent u (List.mem_cons_of_mem _ hu))
        simp only [classify,past,↓reduceIte,result,true_and,List.length_cons]
        simp only [List.length_cons] at cost
        omega
      · obtain ⟨u,hu,hw⟩ := cover p (by simp)
        have hlo : e.l.1 ≤ p.1 := by
          rcases List.mem_cons.mp hu with rfl|hu
          · exact hw.1
          · have rel := (List.pairwise_cons.mp ord).1 u hu
            have hle : e.l.1 ≤ e.r.1 := by
              rcases valid e (by simp) with lt|eq
              · exact lt.le
              · exact (congrArg Prod.fst eq).le
            rcases rel with lt|eq
            · exact hle.trans (lt.le.trans hw.1)
            · exact hle.trans ((congrArg Prod.fst eq).le.trans hw.1)
        have hy := consistent e (by simp) p (by simp) ⟨hlo,le_of_not_gt past⟩
        obtain ⟨result,cost⟩ := classify_spec X (e::E) y (List.pairwise_cons.mp sorted).2 ord valid
          (fun u hu => cover u (List.mem_cons_of_mem _ hu))
          (fun u hu q hq => consistent u hu q (List.mem_cons_of_mem _ hq))
        simp only [classify,past,↓reduceIte,result,hy,List.filter_cons,List.length_cons]
        simp only [List.length_cons] at cost
        constructor
        · by_cases yes : p.2 < y p.1 <;> simp [yes]
        · omega
termination_by X.length+E.length
decreasing_by all_goals subst_vars; simp

def candidatesInside (P L : List Point) : List Point × ℕ :=
  let bounds := endColumns L
  let eligible := P.filter (fun p => match bounds with
    | [a,b] => decide (a < p.1 ∧ p.1 < b)
    | _ => false)
  let (out,tests) := classify eligible (edges L)
  (out,P.length+tests)

theorem candidatesInside_spec (P : List Point) (T : Finset Point)
    (ordered : P.Pairwise (fun a b => a.1 ≤ b.1)) :
    let result := candidatesInside P (UpperChain T)
    result.1 = P.filter (fun p => decide (p ∈ interior (upperClosure T))) ∧
    result.2 ≤ 2*P.length+(UpperChain T).length := by
  classical
  let L := UpperChain T
  let X := P.filter (fun p => insideColumns L p.1)
  have hL := upperChain_increasing T
  have ox := ordered.filter (fun p => insideColumns L p.1)
  obtain ⟨valid,ord⟩ := edges_ordered hL
  have cover (p : Point) (hp : p ∈ X) : ∃ e ∈ edges L, p.1 ∈ Icc e.l.1 e.r.1 := by
    have inner := (insideColumns_iff hL _).mp (List.mem_filter.mp hp).2
    obtain ⟨⟨a,ha,hl⟩,⟨b,hb,hr⟩⟩ := inner
    obtain ⟨e,he,hm⟩ := (graph_roof hL (p.1,roof L p.1)).mpr ⟨⟨⟨a,ha,hl.le⟩,⟨b,hb,hr.le⟩⟩,rfl⟩
    exact ⟨e,he,hm.1⟩
  have consistent (e : Edge) (he : e ∈ edges L) (p : Point) (_hp : p ∈ X)
      (hx : p.1 ∈ Icc e.l.1 e.r.1) : edgeHeight e.l e.r p.1 = roof L p.1 :=
    ((graph_roof hL (p.1,edgeHeight e.l e.r p.1)).mp ⟨e,he,hx,rfl⟩).2
  obtain ⟨res,n⟩ := classify_spec X (edges L) (roof L) ox ord valid cover consistent
  change (classify X (edges L)).1 = _ ∧ P.length+(classify X (edges L)).2 ≤ _
  constructor
  · rw [res]
    dsimp [X]
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp [L,insideColumns_iff hL,interior_iff_roof,and_comm]
  · rw [edges_length] at n
    have length : X.length ≤ P.length := List.length_filter_le ..
    change _ ≤ 2*P.length+L.length
    omega

end DCH.Merger.Overlay
