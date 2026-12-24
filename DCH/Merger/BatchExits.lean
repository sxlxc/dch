module

public import DCH.Merger.RayScan
import Mathlib.Tactic

/-! # Computing both directional exit streams

Every probe first tests the at most two vertical pieces. The remaining hits
are weakly ordered on the finite roof, where a single forward scan suffices.
Merging the answers restores the original ray order, including shared
columns on either downward end ray.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

/-- A ray with known geometric answer. Only the probe enters the algorithm. -/
abbrev RayAnswer := Probe × Point

def early (rays : List Point) (r : Probe) : Option Point :=
  rays.findSome? fun a => hit r (.down a)

private theorem early_sound {A : List Point} {r : Probe} {p : Point} (h : early A r = some p) :
    r.On p ∧ ∃ a ∈ A, Ray a p := by
  induction A with
  | nil => simp [early] at h
  | cons a A ih =>
    cases e : hit r (.down a) with
    | some q =>
      have eq : q=p := by simpa [early,e] using h
      obtain ⟨hv,hr⟩ := hit_sound (f := .down a) True.intro e
      exact eq ▸ ⟨hv,a,by simp,hr⟩
    | none =>
      obtain ⟨hv,q,hq,hp⟩ := ih (by simpa [early,e] using h)
      exact ⟨hv,q,List.mem_cons_of_mem _ hq,hp⟩

private theorem early_complete {A : List Point} {r : Probe} {p : Point}
    (h : r.On p) (hitRay : ∃ a ∈ A, Ray a p) : ∃ q, early A r = some q := by
  induction A with
  | nil => simp at hitRay
  | cons a A ih =>
    cases e : hit r (.down a) with
    | some q => simp [early,e]
    | none =>
      obtain ⟨b,hb,hp⟩ := hitRay
      rcases List.mem_cons.mp hb with rfl|hb
      · obtain ⟨q,hq⟩ := hit_complete (f := .down b) h hp
        simp [e] at hq
      · simpa [early,e] using ih ⟨b,hb,hp⟩

def fill : List (Option Point) → List Point → Option (List Point)
  | [], [] => some []
  | [], _::_ => none
  | (some p)::slots, rest => (fill slots rest).map (p::·)
  | none::_, [] => none
  | none::slots, p::rest => (fill slots rest).map (p::·)

private theorem fill_spec (answers : List RayAnswer) (initial : Probe → Option Point)
    (good : ∀ a ∈ answers, ∀ p, initial a.1 = some p → p = a.2) :
    fill (answers.map fun a => initial a.1)
      ((answers.filter fun a => (initial a.1).isNone).map Prod.snd) = some (answers.map Prod.snd) := by
  induction answers with
  | nil => rfl
  | cons a A ih =>
    have rest := ih (fun b hb => good b (List.mem_cons_of_mem _ hb))
    cases e : initial a.1 with
    | none => simp [e,fill,rest]
    | some p =>
      have eq := good a (by simp) p e
      simp [e,fill,rest,eq]

def wholeScan (L : List Point) (R : List Probe) : Option (List Point) × ℕ :=
  let stop := early (endRays L)
  let checked := R.map (fun r => (r,stop r))
  let unresolved := (checked.filter fun a => a.2.isNone).map Prod.fst
  let (result,n) := scan unresolved ((edges L).map Piece.edge)
  (result.bind (fill (checked.map Prod.snd)),n+2*R.length)

theorem wholeScan_correct (T : Finset Point) (answers : List RayAnswer)
    (ordered : answers.Pairwise (fun u v => u.2.1 ≤ v.2.1))
    (solution : ∀ a ∈ answers, a.1.On a.2 ∧ a.2 ∈ upperHull T ∧
      ∀ p, a.1.On p → p ∈ upperHull T → p = a.2) :
    let result := wholeScan (UpperChain T) (answers.map Prod.fst)
    result.1 = some (answers.map Prod.snd) ∧ result.2 ≤ 3*answers.length+(UpperChain T).length := by
  let L := UpperChain T
  let rays := endRays L
  let stop := early rays
  let pending := answers.filter (fun a => (stop a.1).isNone)
  let F := (edges L).map Piece.edge
  have sorted := upperChain_increasing T
  have frontier (p : Point) : p ∈ upperHull T ↔ Graph (edges L) p ∨ ∃ a ∈ rays, Ray a p := by
    rw [upperHull_iff_graph_or_ray,endRay_iff sorted]
  have good (a : RayAnswer) (ha : a ∈ answers) (p : Point) (he : stop a.1 = some p) : p = a.2 := by
    obtain ⟨hr,hy⟩ := early_sound he
    exact (solution a ha).2.2 p hr ((frontier p).mpr (.inr hy))
  have pending_mem {a : RayAnswer} (ha : a ∈ pending) :
      a ∈ answers ∧ stop a.1 = none := by simpa [pending] using ha
  have cover (p : Point) (hp : p ∈ pending.map Prod.snd) : ∃ f ∈ F, f.On p := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hin,hn⟩ := pending_mem ha
    obtain ⟨hr,hf,_⟩ := solution a hin
    rcases (frontier _).mp hf with ⟨e,he,hp⟩|h
    · exact ⟨_,List.mem_map.mpr ⟨_,he,rfl⟩,hp⟩
    · obtain ⟨p,hp⟩ := early_complete hr h
      exact (by rw [show early rays a.1 = none from hn] at hp; contradiction)
  have loc := located_of_sorted _ F (List.pairwise_map.mpr (ordered.filter _)) (edge_pieces_ordered sorted) cover
  have valid (f : Piece) (hf : f ∈ F) : f.Valid := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    exact (edges_ordered sorted).1 e he
  have reps : List.Forall₂ (Represents F) (pending.map Prod.fst) (pending.map Prod.snd) := by
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro a ha
    obtain ⟨hr,_,hu⟩ := solution a (pending_mem ha).1
    refine ⟨hr,fun p hp ⟨f,hf,hm⟩ => hu p hp ((frontier p).mpr (.inl ?_))⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    exact ⟨e,he,hm⟩
  obtain ⟨result,visits⟩ := scan_correct _ _ _ loc valid reps
  have hfilter : (((answers.map Prod.fst).map fun r => (r,stop r)).filter
      (fun a => a.2.isNone)).map Prod.fst = pending.map Prod.fst := by
    simp [pending,List.filter_map,List.map_map,Function.comp_def]
  change ((scan _ F).1.bind _) = _ ∧ (scan _ F).2+2*_ ≤ _
  rw [hfilter,result]
  constructor
  · simpa [List.map_map,Function.comp_def] using fill_spec answers stop good
  · have hp : pending.length ≤ answers.length := List.length_filter_le ..
    have hflen : F.length = (UpperChain T).length := by simp [F,L]
    rw [List.length_map,hflen] at visits
    simp only [List.length_map]
    omega

variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅

def probeOf (c : C) (right : Bool) : Probe :=
  ⟨c.origin,if right then c.rays.toLeft else c.rays.toRight,right⟩

def exitOf (c : C) (right : Bool) : Point := if right then c.right else c.left

private theorem right_at (c : C) (t : ℝ) : (probeOf c true).atTime t = c.rays.rightPoint t := by
  cases h : c.rays.toLeft <;> simp [probeOf,Probe.atTime,VertexRays.rightPoint,h]

private theorem left_at (c : C) (t : ℝ) : (probeOf c false).atTime t = c.rays.leftPoint t := by
  cases h : c.rays.toRight <;> simp [probeOf,Probe.atTime,VertexRays.leftPoint,h]

private theorem actual_exit (c : C) (right : Bool) :
    (probeOf c right).On (exitOf c right) ∧ exitOf c right ∈ upperHull T ∧
    ∀ p, (probeOf c right).On p → p ∈ upperHull T → p = exitOf c right := by
  have eq : clippedRegion (upperClosure T) ∅ = upperClosure T := by simp [clippedRegion]
  obtain ⟨a,_,b,_,_,hf,_,hg⟩ := c.rays.exits c.inside
  have hl := c.leftExit
  have hr := c.rightExit
  rw [eq] at hl hr hf hg
  cases right
  · refine ⟨⟨c.leftTime,c.leftPos.le,left_at ..⟩,hl,?_⟩
    rintro p ⟨t,ht,rfl⟩ hit
    rw [left_at] at hit ⊢
    rw [((hf _ ht).mp hit).trans ((hf _ c.leftPos.le).mp hl).symm]
    rfl
  · refine ⟨⟨c.rightTime,c.rightPos.le,right_at ..⟩,hr,?_⟩
    rintro p ⟨t,ht,rfl⟩ hit
    rw [right_at] at hit ⊢
    rw [((hg _ ht).mp hit).trans ((hg _ c.rightPos.le).mp hr).symm]
    rfl

/-- Apply the numerical scan to actual vertex rays. Weak monotonicity of
exit abscissas follows from the geometry of ordered neighboring supports. -/
theorem compute_exits (T : Finset Point) (cs : List (PointCertificate S T ∅))
    (sorted : cs.Pairwise (fun a b => a.origin.1 < b.origin.1)) (right : Bool) :
    let res := wholeScan (UpperChain T) (cs.map fun c => probeOf c right)
    res.1 = some (cs.map fun c => exitOf c right) ∧
      res.2 ≤ 3*cs.length+(UpperChain T).length := by
  let ans := cs.map fun c => (probeOf c right,exitOf c right)
  have ord : ans.Pairwise (fun u v => u.2.1 ≤ v.2.1) := by
    apply List.pairwise_map.mpr (sorted.imp ?_)
    intro a b h
    cases right
    · exact a.left_exit_mono b h
    · exact a.right_exit_mono b h
  have solution (a : RayAnswer) (ha : a ∈ ans) : a.1.On a.2 ∧ a.2 ∈ upperHull T ∧
      ∀ p, a.1.On p → p ∈ upperHull T → p = a.2 := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact actual_exit c right
  simpa [ans,List.map_map,Function.comp_def] using wholeScan_correct T ans ord solution

end DCH.Merger.Overlay
