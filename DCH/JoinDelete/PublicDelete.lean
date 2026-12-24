module

public import DCH.JoinDelete.Mark
import Mathlib.Tactic

/-! Public deletion and its amortized merger time before extractor
maintenance. The public live set uses the base marks. After the operation
the physical root again contains no visible tombstone. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

def livePoints {σ} (s : TraversalState σ) (live : Point → Bool) :=
  s.store.filter fun q => live q = true

def RootLive {σ} (s : TraversalState σ) (live : Point → Bool) : Prop :=
  ∀ q ∈ vertexFinset s.store, live q = true

theorem root_chain {σ} (s : TraversalState σ) (live) (h : RootLive s live) :
    UpperChain s.store = UpperChain (livePoints s live) := by
  have cl := closure_eq_of_vertices_live (filter_subset (fun p => live p = true) s.store)
    (fun q hq => mem_filter.mpr ⟨upperVertices_subset _ (mem_vertexFinset.mp hq),h q hq⟩)
  have eq : vertexFinset (livePoints s live) = vertexFinset s.store := by
    ext q
    simp only [mem_vertexFinset,livePoints,upperVertices,cl]
  unfold UpperChain
  rw [eq]

inductive PublicRun {σ} (ops : Operations σ) (live : Point → Bool) :
    TraversalState σ → Point → TraversalState σ → Bool → List Point → Prop
  | hidden (absent : p ∉ UpperChain s.store) : PublicRun ops live s p s false []
  | visible {s : TraversalState σ} (hit : p ∈ UpperChain s.store)
      (er : physicalRun ops (markBit live p) s.tree.height s p t raw)
      (flush : CleanRun (physicalRun ops (markBit live p) s.tree.height) (markBit live p)
        t raw [] u L.reverse v d g) : PublicRun ops live s p u true L

def TraversalState.bank {σ} (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) (s : TraversalState σ) : ℤ :=
  s.tree.potential φ + (C : ℤ) * s.tree.credit live

theorem public_delete {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (s : TraversalState σ) (ok : s.tree.Valid rep) (live : Point → Bool)
    (invariant : RootLive s live) (p : Point) (member : p ∈ livePoints s live) :
    let next := markBit live p
    ∃ t hit output, PublicRun ops live s p t hit output ∧ t.tree.Valid rep ∧ RootLive t next ∧
      livePoints t next = (livePoints s live).erase p ∧
      (hit = true ↔ p ∈ UpperChain (livePoints s live)) ∧
      output = newlyVisible (livePoints s live) ((livePoints s live).erase p) ∧
      (t.mergerTime:ℤ) + t.bank φ C next ≤ s.mergerTime + s.bank φ C live + 4*C := by
  let next := markBit live p
  let S := livePoints s live
  obtain ⟨stored,adj⟩ := mem_filter.mp member
  have marked := mark_bound rep s.tree ok live p adj
  change s.tree.credit next ≤ s.tree.credit live + (if p ∈ s.store then 4 else 0) at marked
  rw [ite_eq_left stored] at marked
  have same (q : Point) : next q = true ↔ q ≠ p ∧ live q = true := by
    by_cases e : q = p <;> simp [next,markBit,e]
  have data {t : TraversalState σ} (sub : t.store ⊆ s.store)
      (pres : ∀ q ∈ s.store, next q = true → q ∈ t.store) :
      livePoints t next = S.erase p := by
    ext q
    simp only [livePoints,S,mem_filter,mem_erase,same]
    constructor
    · rintro ⟨a,b,c⟩; exact ⟨b,sub a,c⟩
    · rintro ⟨a,b,c⟩; exact ⟨pres q b ((same q).mpr ⟨a,c⟩),a,c⟩
  have old := root_chain s live invariant
  by_cases hit : p ∈ UpperChain s.store
  · obtain ⟨t,u,raw,L,v,d,g,er,flush,vu,change,eqL,alive,budget,energy⟩ :=
      clean_root hs next s ok p hit
    have inv : RootLive u next := by
      intro q hq
      have mem := mem_upperChain.mpr (mem_vertexFinset.mp hq)
      by_cases before : q ∈ UpperChain s.store
      · exact (same q).mpr ⟨fun e => change.absent (e ▸ upperVertices_subset _ (mem_upperChain.mp mem)),
          invariant q (mem_vertexFinset.mpr (mem_upperChain.mp before))⟩
      · exact alive q (eqL ▸ List.mem_filter.mpr ⟨mem,by simpa using before⟩)
    have data' := data change.subset (fun q hq hl =>
      change.preserve q hq ((same q).mp hl).1 (.inl hl))
    have hnew := (root_chain u next inv).trans (congrArg UpperChain data')
    refine ⟨u,true,L,.visible hit er flush,vu,inv,data',by simp only [←old,iff_true_intro hit],?_,?_⟩
    · rw [eqL]; unfold newlyVisible; rw [old,hnew]
    · unfold TraversalState.Budget at budget
      have b : (u.mergerTime:ℤ)+u.tree.potential φ + (C:ℤ)*s.mergerUnits ≤
          s.mergerTime + s.tree.potential φ + (C:ℤ)*u.mergerUnits := by exact_mod_cast budget
      unfold TraversalState.energy at energy
      have e : (u.mergerUnits:ℤ)+u.tree.credit next ≤ s.mergerUnits+s.tree.credit live+4 := by omega
      have m := mul_le_mul_of_nonneg_left e (Int.natCast_nonneg C)
      unfold TraversalState.bank
      nlinarith
  · have inv : RootLive s next := fun q hq => (same q).mpr
        ⟨fun e => hit (e ▸ mem_upperChain.mpr (mem_vertexFinset.mp hq)),invariant q hq⟩
    have data' := data (t := s) Subset.rfl (fun _ h _ => h)
    have hnew := (root_chain s next inv).trans (congrArg UpperChain data')
    refine ⟨s,false,[],.hidden hit,ok,inv,data',by simp [←old,hit],?_,?_⟩
    · unfold newlyVisible; rw [←hnew,←old]; simp
    · have m := mul_le_mul_of_nonneg_left marked (Int.natCast_nonneg C)
      unfold TraversalState.bank
      nlinarith

end DCH.JoinDelete
