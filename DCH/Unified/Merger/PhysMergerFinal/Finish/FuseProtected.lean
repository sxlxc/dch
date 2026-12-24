module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseState
import Mathlib.Tactic

/-! The shortcuts not entirely inside the open marker gap are precisely the
ones to protect. Their outside witnesses need not be materialized. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


def protectedCuts (gap : MarkerGap S T H) :=
  H.filter (fun k => ¬ k.extent (upperClosure T) ⊆ gap.slab)

theorem protect (gap : MarkerGap S T H) :
    ∃ E : Finset Point, guarded T H E = protectedCuts gap ∧ ∀ q ∈ E, q.1 ∉ gap.slab := by
  have exists_ (k) (m : k ∈ protectedCuts gap) :
      ∃ x ∈ k.extent (upperClosure T), x ∉ gap.slab := by
    exact Set.not_subset.mp (Finset.mem_filter.mp m).2
  choose x hx off using exists_
  let E := (protectedCuts gap).attach.image fun v => (x v.1 v.2,(0 : ℝ))
  have outside (q) (mq : q ∈ E) : q.1 ∉ gap.slab := by
    obtain ⟨⟨k,mk⟩,_,rfl⟩ := Finset.mem_image.mp mq
    exact off _ mk
  refine ⟨E,?_,outside⟩
  ext k
  constructor
  · intro m
    obtain ⟨inH,q,mq,hit⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨inH,fun sub => outside q mq (sub hit)⟩
  intro m
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,
    (x k m,0),Finset.mem_image.mpr ⟨⟨k,m⟩,Finset.mem_attach ..,rfl⟩,hx k m⟩

def matchesRun (gap : MarkerGap S T H) (τ : Params) (l r : Loc) (vs : List Loc) :=
  gap.eligible (protectedCuts gap) = l.eval τ :: vs.map (Loc.eval τ) ++ [r.eval τ]

theorem matchesRun.inside (run : matchesRun gap τ l r vs) :
    gap.lo.1 < (l.eval τ).1 ∧ (r.eval τ).1 < gap.hi.1 := by
  have hit (p) (mp : p ∈ l.eval τ :: vs.map (Loc.eval τ) ++ [r.eval τ]) : p.1 ∈ gap.slab := by
    rw [←run] at mp
    exact (mem_vertices.mp (List.mem_filter.mp mp).1).2
  exact ⟨(hit _ (by simp)).1,(hit _ (by simp)).2⟩

theorem matchesRun.guard (run : matchesRun gap τ l r vs) (nonempty : vs ≠ []) :
    ∃ k, gap.guardedCut (protectedCuts gap) = some k ∧
      k.left = l.eval τ ∧ k.right = r.eval τ := by
  have order : (gap.eligible (protectedCuts gap)).Pairwise (fun p q => p.1 < q.1) :=
    ((upperChain_increasing T).filter _).filter _
  rw [run,List.cons_append] at order
  have lt : (l.eval τ).1 < (r.eval τ).1 := (List.pairwise_cons.mp order).1 _ (by simp)
  refine ⟨⟨_,_,lt⟩,?_,rfl,rfl⟩
  rw [guardedCut,run]
  cases vs with
  | nil => contradiction
  | cons v vs => cases vs <;> simp [cutRun,lt]

theorem pass (gap : MarkerGap S T H)
    (apart : (↑(protectedCuts gap ∪ (gap.guardedCut (protectedCuts gap)).toFinset) :
      Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T))) :
    passes gap (protectedCuts gap ∪ (gap.guardedCut (protectedCuts gap)).toFinset) := by
  obtain ⟨E,eq,off⟩ := protect gap
  have same : renewed {gap} E =
      protectedCuts gap ∪ (gap.guardedCut (protectedCuts gap)).toFinset := by
    simp [renewed,eq]
  rw [←same] at apart ⊢
  intro p mp q mq r mr s ms t mt
  exact renewed_gap_spacing (Finset.mem_singleton_self _) apart off mp mq mr ms mt

theorem new_chord (run : gap.guardedCut (protectedCuts gap) = some w)
    (old : (↑H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T))) :
    w.effective T ∧ w.Local (upperClosure S) (upperClosure T) ∧ StrictLocal w S T ∧
      w.extent (upperClosure T) ⊆ gap.slab ∧
      (↑(insert w (protectedCuts gap)) : Set Shortcut).PairwiseDisjoint
        (fun u => u.extent (upperClosure T)) ∧
      passes gap (insert w (protectedCuts gap)) := by
  obtain ⟨E,eq,off⟩ := protect gap
  have spec := guardedCut_spec gap E off
  dsimp only at spec
  rw [eq,run] at spec
  obtain ⟨points,effective,legal,small,away⟩ := spec
  have apart : (↑(insert w (protectedCuts gap)) : Set Shortcut).PairwiseDisjoint
      (fun u => u.extent (upperClosure T)) := by
    intro u mu v mv diff
    rcases Finset.mem_insert.mp mu with rfl | hu <;> rcases Finset.mem_insert.mp mv with rfl | hv
    · contradiction
    · exact away v hv
    · exact (away u hu).symm
    exact old (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 diff
  refine ⟨effective,legal,Cuts.strictLocal_of_vertices
      (mem_vertices.mp (List.mem_filter.mp points.left).1).1
      (mem_vertices.mp (List.mem_filter.mp points.right).1).1 effective legal,small,apart,?_⟩
  simpa [run] using pass gap (by simpa [run] using apart)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
