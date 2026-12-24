module

public import DCH.Unified.Merger.CertRefine.Tape
public import DCH.Unified.Merger.CertRefine.Credit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open Overlay Seeding SymbolicCreate

def columns (b : Batch) := (selectBands b.bands b.selections).1

/-- Recover the witnesses erased by the column sweep, including the
nonnegative widths that are needed by the symbolic gap scan. -/
theorem initialGaps {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point))
    (dis : Disjoint A.toFinset B.toFinset) {b : Directional A B legal.1}
    (run : b.Runs) (correct : b.Correct) :
    ∃ gs : List (MarkerGap A.toFinset B.toFinset ∅),
      gs.map (fun m => (m.lo.1,m.hi.1)) = columns b.out ∧
      gs.Pairwise (fun m n => m.hi.1 ≤ n.lo.1) ∧
      (∀ m ∈ gs, m.lo.1 ≤ m.hi.1) ∧
      gs.length ≤ 4 * (1 + A.length + B.length) := by
  obtain ⟨Q,maximal,sel,_,sorted,len⟩ := initializeSelected_full legal
  have init := run.start
  simp only [initialReal,sel,Option.some.injEq] at init
  let V := Q.map Selected.ofCertificate
  have labels : b.out.selections = V := congrArg Batch.selections init.symm
  have ha : A = UpperChain A.toFinset := legal.1
  have hb : B = UpperChain B.toFinset := legal.2
  have ord : b.out.bands.Pairwise (fun a c => a.2 ≤ c.1) := by
    rw [correct.actual,ha,hb]
    exact realBands_order gp dis
  have reg (z) (m : z ∈ b.out.bands) :
      Ordinary (S:=A.toFinset) (T:=B.toFinset) (H:=∅) z := by
    rw [correct.actual] at m
    obtain ⟨u,v,pair,w,o,rfl⟩ := mem_realBands.mp m
    exact gate_ordinary gp dis (ha ▸ hb ▸ pair) w o
  have width (z) (m : z ∈ b.out.bands) : z.1 ≤ z.2 := by
    obtain ⟨_,_,rfl,lt,_⟩ := reg z m
    exact lt.le
  let f := fun z : ColumnBand => gapColumns z.1 z.2 (V.filter (inBand z))
  have eq : columns b.out = b.out.bands.flatMap f := by
    rw [columns,labels]
    exact selectBands_eq _ _ ord width (List.pairwise_map.mpr sorted)
  obtain ⟨order,wd,gs,map⟩ := collect_gaps (S:=A.toFinset) (T:=B.toFinset) (H:=∅)
    b.out.bands f ord (by
      intro z m
      obtain ⟨l,r,rfl,lt,inside⟩ := reg z m
      obtain ⟨tile,⟨xs,hx,_⟩,_⟩ := scan_streak maximal sorted l r lt inside
      exact ⟨tile,xs,hx⟩)
  refine ⟨gs,map.trans eq.symm,List.pairwise_map.mp (map ▸ order),
    fun m hm => wd _ (map ▸ List.mem_map_of_mem hm),?_⟩
  have bound := (selectBands_cost b.out.bands V).2
  have n : gs.length = (selectBands b.out.bands V).1.length := by
    rw [← labels]
    change gs.length = (columns b.out).length
    rw [eq,← map,List.length_map]
  have nb : b.out.bands.length ≤ (gates A B).length := by
    rw [correct.actual,realBands,List.length_map]
    exact (List.length_filter_le ..).trans (neighbors_length _)
  have nv : V.length = Q.length := List.length_map ..
  have g := gates_length A B
  have m := meetings_linear A B
  omega

/-- With no old cuts the marker pass is empty. The geometry below
applies to every set of exterior markers, in particular to the endpoints
of a certified streak, even when these are intersections. -/
structure InitialFamily (S T : Finset Point) (gs : List (MarkerGap S T ∅))
    (cuts : List Shortcut) : Prop where
  renewed : ∀ E, cuts.toFinset = MarkerGap.renewed gs.toFinset E
  active : ∀ k ∈ cuts.toFinset, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)
  apart : (cuts.toFinset : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))
  preserved : ∀ E : Finset Point, (∀ m ∈ gs.toFinset, ∀ q ∈ E, q.1 ∉ m.slab) →
    ∀ p ∈ E, p ∈ frontier (clippedRegion (upperClosure T) ∅) →
      p ∈ frontier (clippedRegion (upperClosure T) cuts.toFinset)
  four : ∀ E : Finset Point, (∀ m ∈ gs.toFinset, ∀ q ∈ E, q.1 ∉ m.slab) →
    MarkerGap.Covers gs.toFinset E → CreateShortcuts.Four T cuts.toFinset E
  sources : CreateShortcuts.Sources ⟨[],cuts,0⟩ [] gs ∅

theorem initialFamily {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point))
    (dis : Disjoint A.toFinset B.toFinset) {b : Directional A B legal.1}
    (run : b.Runs) (correct : b.Correct) :
    ∃ gs : List (MarkerGap A.toFinset B.toFinset ∅),
      gs.map (fun m => (m.lo.1,m.hi.1)) = columns b.out ∧
      gs.length ≤ 4 * (1 + A.length + B.length) ∧
      InitialFamily A.toFinset B.toFinset gs b.out.cuts := by
  obtain ⟨gs,cols,ord,width,len⟩ := initialGaps legal gp dis run correct
  have hb : B = UpperChain B.toFinset := legal.2
  have inc : B.Pairwise (fun p q => p.1 < q.1) := hb ▸ upperChain_increasing _
  have old : CreateShortcuts.Extents B.toFinset ∅ [] := ⟨.nil,by simp,by simp⟩
  have empty : ((∅ : Finset Shortcut) : Set Shortcut).PairwiseDisjoint
      (fun k => k.extent (upperClosure B.toFinset)) := by simp
  obtain ⟨family,_,_,_,_,_,src⟩ := CreateShortcuts.create_correct [] [] B gs old .nil inc
    ord width (fun _ _ p _ => by
      have m : p ∈ B ↔ p ∈ UpperChain B.toFinset := iff_of_eq (congrArg (fun l => p ∈ l) hb)
      exact m.trans mem_upperChain) (by simp) empty (by simp)
  have cuts : (MarkerGap.scan (gs.map fun m => (m.lo.1,m.hi.1)) B).1 = b.out.cuts := by
    rw [cols];exact Seed.initial_scan run
  simp only [CreateShortcuts.create,ShortcutGuardScan.scan,CreateShortcuts.Result.family,
    List.map_nil,List.toFinset_nil,Finset.empty_union,cuts] at family src
  have same (E : Finset Point) : b.out.cuts.toFinset = MarkerGap.renewed gs.toFinset E := by
    simpa [MarkerGap.renewed,MarkerGap.guarded] using family
  refine ⟨gs,cols,len,same,fun k h => correct.active k (List.mem_toFinset.mp h),
    correct.disjoint,?_,?_,⟨src.sub,src.kept,src.chords,src.order⟩⟩
  · intro E clear p hp front
    rw [same E]
    exact MarkerGap.renewed_frontier _ _ clear hp front
  intro E clear covers
  have sep := correct.disjoint
  rw [same E] at sep ⊢
  intro a va b vb c vc d vd e ve
  exact MarkerGap.renewed_four_columns covers sep clear va vb vc vd ve

end DCH.Unified.Merger.MergerBands
