module

public import DCH.Unified.Merger.MergerInit.Markers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

open DCH.MarkerGap

/-- The unconsumed suffix starts at the first origin outside the upper
bound. It is passed directly to the following band. -/
def takeBand (g : SymGap) (ms : List Marker) :=
  readWhile (fun m : Marker => symLtX m.origin g.hi) ms

def keepBand (g : SymGap) (ms : List Marker) :=
  ms.filter (fun m => symLtX g.lo m.origin)

def place : List SymGap → List Marker → List Gaps.Band
  | [],_ => []
  | g::gs,ms =>
    let p := takeBand g ms
    ⟨g.lo,g.hi,(keepBand g p.taken).map Marker.exits⟩ :: place gs p.rest

variable {U : Finset Point} {t : Params} {ms : List Marker} {vs : List Selected}

theorem takeBand_spec (cmp : Accurate U t) (rows : List.Forall₂ (Agrees U t) ms vs)
    {g : SymGap} (hi : Eligible U t g.hi) :
    let p := readWhile (fun v : Selected => decide (v.origin.1 < g.hi.evalX t)) vs
    List.Forall₂ (Agrees U t) (takeBand g ms).taken p.taken ∧
    List.Forall₂ (Agrees U t) (takeBand g ms).rest p.rest := by
  unfold takeBand
  induction rows with
  | nil => exact ⟨.nil,.nil⟩
  | @cons m v xs ys a b ih =>
    simp only [readWhile,cmp _ _ a.origin hi,a.atOrigin,decide_eq_true_eq]
    split
    · exact ⟨.cons a ih.1,ih.2⟩
    exact ⟨.nil,.cons a b⟩

theorem keepBand_spec (cmp : Accurate U t) (rows : List.Forall₂ (Agrees U t) ms vs)
    {g : SymGap} (lo : Eligible U t g.lo) :
    List.Forall₂ (Agrees U t) (keepBand g ms)
      (vs.filter (fun v => decide (g.lo.evalX t < v.origin.1))) := by
  unfold keepBand
  induction rows with
  | nil => exact .nil
  | cons a _ ih =>
    simp only [List.filter_cons,cmp _ _ lo a.origin,a.atOrigin,decide_eq_true_eq]
    split
    · exact .cons a ih
    exact ih

def SafeGap (U : Finset Point) (t : Params) (g : SymGap) :=
  Eligible U t g.lo ∧ Eligible U t g.hi

theorem split_safe (rows : List.Forall₂ (Agrees U t) ms vs)
    {x y : SymX} (a : Eligible U t x) (b : Eligible U t y) :
    ∀ g ∈ Gaps.split x y (ms.map Marker.exits), SafeGap U t g := by
  induction rows generalizing x with
  | nil => simp [Gaps.split,SafeGap,a,b]
  | cons h _ ih =>
    intro g m
    simp only [List.map_cons,Marker.exits,Gaps.split,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact ⟨a,h.left⟩
    · exact ⟨h.left,h.right⟩
    exact ih h.right _ m

theorem exits_match (rows : List.Forall₂ (Agrees U t) ms vs) :
    List.Forall₂ (fun (e : Gaps.Exit) (v : Selected) =>
      e.1.evalX t = v.left.1 ∧ e.2.evalX t = v.right.1) (ms.map Marker.exits) vs := by
  induction rows with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.atLeft,h.atRight⟩ ih

theorem place_spec {gs : List SymGap} {bs : List ColumnBand} (V : List Selected)
    (cmp : Accurate U t) (rows : List.Forall₂ (Agrees U t) ms vs)
    (sorted : vs.Pairwise (fun p q => p.origin.1 < q.origin.1))
    (safe : ∀ g ∈ gs, SafeGap U t g)
    (match_ : List.Forall₂ (Span t) gs bs)
    (order : bs.Pairwise (fun p q => p.2 ≤ q.1))
    (live : ∀ b ∈ bs, vs.filter (inBand b) = V.filter (inBand b)) :
    (∀ g ∈ (place gs ms).flatMap Gaps.Band.gaps, SafeGap U t g) ∧
    List.Forall₂ (Gaps.Band.Matches t V) (place gs ms) bs := by
  induction match_ generalizing ms vs with
  | nil => exact ⟨by simp [place],.nil⟩
  | @cons g b gs bs ok _ ih =>
    obtain ⟨_,rfl⟩ := ok
    obtain ⟨a,z⟩ := safe g List.mem_cons_self
    let test := fun v : Selected => decide (v.origin.1 < g.hi.evalX t)
    let p := readWhile test vs
    obtain ⟨x,y⟩ := takeBand_spec cmp rows (g:=g) z
    have hp : p.taken = vs.filter test ∧ p.rest = vs.filter (fun v => !test v) :=
      readWhile_spec test vs sorted (by simp [test];grind)
    have kept := keepBand_spec cmp x (g:=g) a
    have eq : p.taken.filter (fun v => decide (g.lo.evalX t < v.origin.1)) =
        V.filter (inBand (g.eval t)) := by
      rw [hp.1,List.filter_filter,← live _ List.mem_cons_self]
      apply List.filter_congr
      intro v _
      apply Bool.eq_iff_iff.mpr
      simp [test,inBand,SymGap.eval];grind
    have next (b : ColumnBand) (hb : b ∈ bs) :
        p.rest.filter (inBand b) = V.filter (inBand b) := by
      rw [hp.2,List.filter_filter,← live _ (.tail _ hb)]
      apply List.filter_congr
      intro v _
      have le : g.hi.evalX t ≤ b.1 := (List.pairwise_cons.mp order).1 _ hb
      simp [test,inBand];grind
    have s : p.rest.Pairwise (fun x y => x.origin.1 < y.origin.1) := hp.2 ▸ sorted.filter _
    obtain ⟨f,tail⟩ := ih y s (fun _ m => safe _ (.tail _ m)) (List.pairwise_cons.mp order).2 next
    rw [place,List.flatMap_cons]
    constructor
    · intro k m
      rcases List.mem_append.mp m with m|m
      · exact split_safe kept a z k m
      exact f k m
    exact .cons ⟨rfl,rfl,eq ▸ exits_match kept⟩ tail

end DCH.Unified.Merger.MergerInit
