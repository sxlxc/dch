module

public import DCH.Merger.LocalFour
public import DCH.Merger.UncutArc
public import DCH.Merger.ExchangeReady
import Mathlib.Tactic

/-! Turn the supported-edge statement of the shortcut sweep into
the four-segment condition for the actual discretized chain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Seeding
open Exchange MarkerGap
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {e f : EdgeEquality S T G} {x y : EdgeEquality T S K}
  {l h z : ℝ}

def Four (T : Finset Point) (G : Finset Shortcut) (l h : ℝ) (E : Finset Point) :=
  let R := clippedRegion (upperClosure T) G
  ∀ (ab bc cd de : SupportedEdge R), ab.b=bc.a → bc.b=cd.a → cd.b=de.a →
    bc.a∈ClippedChain T G → bc.b∈ClippedChain T G → cd.b∈ClippedChain T G →
    l≤bc.a.1 → cd.b.1≤h → ∃q∈E,q∈segment ℝ bc.a bc.b ∨ q∈segment ℝ cd.a cd.b

private theorem line {U : Finset Point} (n : ℕ) (hn : n+1<(UpperChain U).length) :
    Adjacent (upperVertices U) ((UpperChain U)[n]'(by omega)) (UpperChain U)[n+1] := by
  let L := UpperChain U
  have ord := upperChain_increasing U
  have it (i : ℕ) (hi : i<L.length) : L[i]∈upperVertices U := mem_upperChain.mp (List.getElem_mem hi)
  have start : n<L.length := Nat.lt_of_succ_lt hn
  refine ⟨it n start,it _ hn,ord.rel_getElem_of_lt start hn (by omega),?_⟩
  intro p hp lt
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (mem_upperChain.mpr hp)
  rcases lt_trichotomy j (n+1) with le|eq|gt
  · rcases (Nat.le_of_lt_succ le).eq_or_lt with rfl|below
    · exact lt.false.elim
    · exact (lt.asymm (ord.rel_getElem_of_lt hj start below)).elim
  · subst j
    rfl
  · exact (ord.rel_getElem_of_lt hn hj gt).le

private theorem support (i : ℕ) (hi : i+1<(UpperChain A).length) :
    ∃u : SupportedEdge (clippedRegion (upperClosure T) G),u.a=((UpperChain A)[i]'(by omega)) ∧
      u.b=(UpperChain A)[i+1] := by
  have ex : ∃u : SupportedEdge (clippedRegion (upperClosure A) ∅),
      u.a=((UpperChain A)[i]'(by omega)) ∧ u.b=(UpperChain A)[i+1] :=
    ⟨.ofAdjacent (line i hi),rfl,rfl⟩
  rw [clipped_empty_eq,discretize_exact] at ex
  exact ex

theorem Four.segments {E F : Finset Point} (rule : Four T G l h E) (included : E⊆F) :
    SpliceView.FourSegments (UpperChain A) F (Icc l h) := by
  let L := UpperChain A
  have ord := upperChain_increasing A
  have live (n : ℕ) (hn : n<L.length) : L[n]∈ClippedChain T G := by
    have m := mem_upperChain.mp (List.getElem_mem hn : L[n]∈UpperChain A)
    simpa only [ClippedChain,upperVertices,discretize_exact] using m
  intro i hi range
  have hl : i+4<L.length := hi
  obtain ⟨ab,_,b⟩ := support (G:=G) (T:=T) i (by omega)
  obtain ⟨bc,b',c⟩ := support (G:=G) (T:=T) (i+1) (by omega)
  obtain ⟨cd,c',d⟩ := support (G:=G) (T:=T) (i+2) (by omega)
  obtain ⟨de,d',_⟩ := support (G:=G) (T:=T) (i+3) hi
  have order {j k : ℕ} (hj : j<L.length) (hk : k<L.length) (lt : j<k) : L[j].1<L[k].1 :=
    ord.rel_getElem_of_lt hj hk lt
  have one := range (show L[i+1].1∈Icc (L[i]'(by omega)).1 L[i+4].1 from
    ⟨(order (by omega) (by omega) (by omega)).le,(order (by omega) hi (by omega)).le⟩)
  have three := range (show L[i+3].1∈Icc (L[i]'(by omega)).1 L[i+4].1 from
    ⟨(order (by omega) (by omega) (by omega)).le,(order (by omega) hi (by omega)).le⟩)
  obtain ⟨q,m,hq⟩ := rule ab bc cd de (b.trans b'.symm) (c.trans c'.symm) (d.trans d'.symm)
    (by rw [b']; exact live _ _) (by rw [c]; exact live _ _) (by rw [d]; exact live _ _)
    (by rw [b']; exact one.1) (by rw [d]; exact three.2)
  refine ⟨q,included m,?_⟩
  rcases hq with hq|hq
  · exact ⟨i+1,by omega,by rwa [b',c] at hq⟩
  · exact ⟨i+2,by omega,by rwa [c',d] at hq⟩

end Seeding

end DCH.Merger
