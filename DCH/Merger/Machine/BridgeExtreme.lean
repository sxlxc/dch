module

public import DCH.Merger.Machine.BridgeContinuity
public import DCH.Merger.EventAttribution

/-! The right end of the union is recovered in constant time from
the two source tails, including vertical ties and empty sources. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def later (p q : Point) := p.1<q.1 ∨ (p.1=q.1 ∧ p.2<q.2)

def lastOf {α : Type} (point : α→Point) : Option α → Option α → Option α
  | none, b => b
  | a, none => a
  | some a, some b => some (if later (point a) (point b) then b else a)

def LastAt (S : Finset Point) (p : Point) :=
  p∈S ∧ ∀ q∈S,q.1≤p.1 ∧ (q.1=p.1 → q.2≤p.2)

theorem lastAt_iff {S : Finset Point} {p : Point} : (UpperChain S).getLast?=some p ↔ LastAt S p := by
  change Overlay.endpoint (UpperChain S) false=some p ↔ _
  rw [Overlay.endpoint_spec]
  constructor
  · rintro ⟨v,ext⟩
    exact ⟨upperVertices_subset _ v,fun q hq => ⟨ext q hq,fun eq => upperVertex_top v
      (show (p.1,q.2)∈upperClosure S by simpa only [←eq] using subset_upperClosure (↑S : Set Point) hq)⟩⟩
  · rintro ⟨m,top⟩
    obtain ⟨⟨a,ha,_⟩,_⟩ := vertex_span_of_inputs m m
    have ne : UpperChain S≠[] := List.ne_nil_of_mem (mem_upperChain.mpr ha)
    let q := (UpperChain S).getLast ne
    have end_ : Overlay.endpoint (UpperChain S) false=some q := List.getLast?_eq_some_getLast ne
    obtain ⟨v,ext⟩ := (Overlay.endpoint_spec _ _).mp end_
    have mq := upperVertices_subset _ v
    have x := (ext p m).antisymm (top q mq).1
    have y := upperVertex_top v (show (q.1,p.2)∈upperClosure S by simpa only [←x] using subset_upperClosure (↑S : Set Point) m)
    have eq : p=q := Prod.ext x (y.antisymm ((top q mq).2 x.symm))
    exact eq ▸ ⟨v,ext⟩

theorem no_last {S : Finset Point} (h : (UpperChain S).getLast?=none) : S=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨⟨q,hq,_⟩,_⟩ := vertex_span_of_inputs hp hp
  exact List.ne_nil_of_mem (mem_upperChain.mpr hq) (List.getLast?_eq_none_iff.mp h)

theorem centerLast {S T : Finset Point} :
    lastOf id (UpperChain S).getLast? (UpperChain T).getLast?=(UpperChain (S∪T)).getLast? := by
  cases l : (UpperChain S).getLast? with
  | none => have := no_last l;subst S;simp [lastOf]
  | some a =>
    cases r : (UpperChain T).getLast? with
    | none => have := no_last r;subst T;simp [lastOf,l]
    | some b =>
      obtain ⟨sa,hh⟩ := lastAt_iff.mp l
      obtain ⟨tb,kk⟩ := lastAt_iff.mp r
      have join {U V : Finset Point} {x y : Point} (mx : x∈U) (dom : ∀ q∈U,q.1≤x.1 ∧ (q.1=x.1 → q.2≤x.2))
          (other : ∀ q∈V,q.1≤y.1 ∧ (q.1=y.1 → q.2≤y.2)) (le : y.1≤x.1) (hi : y.1=x.1 → y.2≤x.2) : LastAt (U∪V) x := by
        refine ⟨Finset.mem_union_left _ mx,?_⟩
        intro z hz
        rcases Finset.mem_union.mp hz with h|h
        · exact dom z h
        · obtain ⟨zy,zy'⟩ := other z h
          refine ⟨zy.trans le,?_⟩
          intro eq
          have yx : y.1=x.1 := le.antisymm (eq ▸ zy)
          exact (zy' (eq.trans yx.symm)).trans (hi yx)
      by_cases cmp : later a b
      · simp only [lastOf,id_eq,cmp,↓reduceIte]
        apply Eq.symm
        rw [Finset.union_comm]
        apply lastAt_iff.mpr (join tb kk hh _ _)
        · unfold later at cmp;rcases cmp with h|h <;> linarith
        · intro e;unfold later at cmp;rcases cmp with h|h <;> linarith
      · simp only [lastOf,id_eq,cmp,↓reduceIte]
        apply Eq.symm
        apply lastAt_iff.mpr (join sa hh kk _ _)
        · unfold later at cmp;push Not at cmp;exact cmp.1
        · intro e;unfold later at cmp;exact le_of_not_gt (fun lt => cmp (.inr ⟨e.symm,lt⟩))

end DCH.Merger.Physical.BridgeCode
