module

public import DCH.JoinDelete.InternalCredit
import Mathlib.Tactic

/-! Cost of recreating one extractor merger, including its entire replacement
leaf and the credit stored in the parent before and after the operation. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

private theorem count_filter (f : Point → Bool) (L : List Point) (h : L.Nodup) :
    (L.filter f).length = (L.toFinset.filter fun p => f p = true).card := by
  have eq : (L.filter f).toFinset = L.toFinset.filter (fun p => f p = true) := by ext; simp
  rw [←eq,List.toFinset_card_of_nodup (h.filter _)]

private theorem leaf_value {σ} (rep : σ → Inputs → LocatorTable → Prop) (live : Point → Bool)
    (L : List Point) (ok : (Node.leaf L : Node σ).Valid rep) :
    (Node.leaf L : Node σ).credit live =
      6*(L.toFinset.card : ℤ) + 4*((L.toFinset.filter (fun p => live p = false)).card : ℤ) := by
  change L = UpperChain L.toFinset at ok
  have nd := (upperChain_increasing L.toFinset).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [←ok] at nd
  have lc := count_filter live L nd
  have dc := count_filter (fun p => !live p) L nd
  simp only [Bool.not_eq_true'] at dc
  have count := count_partition live L
  simp only [Node.credit,levelCredit,leafCredit,←ok,List.toFinset_card_of_nodup nd]
  unfold liveCount deadCount at *
  omega

theorem extractor_leaf_cost {σ} (rep : σ → Inputs → LocatorTable → Prop) (live : Point → Bool)
    (A B : List Point) (va : (Node.leaf A : Node σ).Valid rep) (vb : (Node.leaf B : Node σ).Valid rep)
    (P : Finset Point) (eq : B.toFinset = A.toFinset ∪ P) :
    (Node.leaf B : Node σ).credit live ≤ (Node.leaf A : Node σ).credit live + 10*(P.card : ℤ) := by
  rw [leaf_value rep live A va,leaf_value rep live B vb,eq,filter_union]
  have size := card_union_le A.toFinset P
  have marked := card_union_le (A.toFinset.filter (fun p => live p = false)) (P.filter (fun p => live p = false))
  have bound := card_le_card (filter_subset (fun p => live p = false) P)
  omega

/-- Both the ordered outer chain and its live physical population are
preserved even if hidden tombstones are purged recursively. -/
theorem levelCredit_relocate {live S T} (eq : UpperChain T = UpperChain S) (sub : T ⊆ S)
    (keep : ∀ q ∈ S, live q = true → q ∈ T) : levelCredit live T = levelCredit live S := by
  have same : T.filter (fun p => live p = true) = S.filter (fun p => live p = true) := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => ⟨sub h.1,h.2⟩,fun h => ⟨keep q h.1 h.2,h.2⟩⟩
  simp only [levelCredit,same,eq]

def Node.totalCredit {σ} (live : Point → Bool) (s : Node σ) := s.credit live + 3*s.internalCredit live

/-- The unit counter charges the whole new input lists, one creation and
the moves themselves. The merger-time estimate also charges the potential
of the new merger and retires the old one. -/
theorem recreate_cost {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (live : Point → Bool) (s : TraversalState σ) (X : List Point) (m loc)
    (proper : s.tree.proper = true) (valid : (Node.fork s.tree (.leaf X) m loc).Valid rep)
    (hx : X.toFinset ⊆ vertexFinset (s.store ∪ X.toFinset))
    (trigger : (vertexFinset s.store).card + 3*X.toFinset.card < 2*(vertexFinset (s.store ∪ X.toFinset)).card) :
    let S := s.store ∪ X.toFinset
    let V := vertexFinset S
    let L := (UpperChain S).filter fun p => decide (p ∉ X.toFinset)
    let old : TraversalState σ := ⟨.fork s.tree (.leaf X) m loc,s.mergerTime,s.mergerUnits⟩
    ∃ t ans loc', BatchMove ops live s L t ∧
      ops.create (UpperChain t.store) (UpperChain V) ans ∧
      let z : TraversalState σ := ⟨.fork t.tree (.leaf (UpperChain V)) ans.state loc',
        t.mergerTime + ans.time,t.mergerUnits + 1 + (UpperChain t.store).length + (UpperChain V).length⟩
      z.tree.Valid rep ∧ UpperChain z.store = UpperChain S ∧ z.store ⊆ S ∧
      (∀ q ∈ S, live q = true → q ∈ z.store) ∧
      old.Budget φ C z ∧
      (z.mergerUnits : ℤ) + z.tree.totalCredit live + L.length ≤ old.mergerUnits + old.tree.totalCredit live ∧
      ans.output = (UpperChain S).map loc'.locate := by
  let S := s.store ∪ X.toFinset
  let P := vertexFinset s.store ∩ vertexFinset S
  let V := vertexFinset S
  let L := (UpperChain S).filter fun p => decide (p ∉ X.toFinset)
  obtain ⟨vs,vx,dis,_⟩ := valid
  obtain ⟨t,ans,loc',moved,_,call,vz,chain,budget,sub,keep,energy,cost,out⟩ :=
    recreate hs live s vs X.toFinset dis hx trigger
  have splitV : X.toFinset ∪ P = V := (extract_relocate s.store X.toFinset dis hx).2.1
  have vstore : (UpperChain V).toFinset = V := by
    rw [show UpperChain V = UpperChain S from upperChain_vertices S,upperChain_toFinset]
  have fresh : L.toFinset = P := by
    ext q
    have eq : q ∈ V ↔ q ∈ X.toFinset ∨ q ∈ P := by rw [←splitV,mem_union]
    have exclusive : q ∈ X.toFinset → q ∉ P := fun h hm => disjoint_left.mp dis
      (upperVertices_subset _ (mem_vertexFinset.mp (mem_inter.mp hm).1)) h
    change q ∈ ((UpperChain S).filter _).toFinset ↔ q ∈ P
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    have hg : q ∈ UpperChain S ↔ q ∈ V := by simp [V]
    simpa only [List.mem_toFinset] using (show (q ∈ UpperChain S ∧ q ∉ X.toFinset) ↔ q ∈ P by tauto)
  have len : L.length = P.card := by
    rw [←fresh,List.toFinset_card_of_nodup]
    exact ((upperChain_increasing S).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
  have leaf := extractor_leaf_cost rep live X (UpperChain V) vx vz.2.1 P (vstore.trans splitV.symm)
  have internal := moved.internal_drop proper
  change t.tree.internalCredit live + 4*(L.length : ℤ) ≤ s.tree.internalCredit live at internal
  have root := levelCredit_relocate chain sub keep
  refine ⟨t,ans,loc',moved,call,vz,?_,?_,?_,?_,?_,out⟩
  · change UpperChain (t.store ∪ (UpperChain V).toFinset) = _; rwa [vstore]
  · change t.store ∪ (UpperChain V).toFinset ⊆ _; rwa [vstore]
  · change ∀ q ∈ S, live q = true → q ∈ t.store ∪ (UpperChain V).toFinset; rwa [vstore]
  · unfold TraversalState.Budget at *
    simp only [Node.potential,Nat.mul_add,Nat.mul_one]
    simp only [Nat.mul_add,Nat.mul_one] at cost
    omega
  · change _ + (Node.fork t.tree (.leaf (UpperChain V)) ans.state loc').totalCredit live + (L.length : ℤ) ≤ _
    simp only [Node.totalCredit,Node.credit,Node.internalCredit] at *
    change levelCredit live (t.tree.store ∪ V) = levelCredit live (s.tree.store ∪ X.toFinset) at root
    simp only [Node.store,vstore,root,Nat.cast_add,Nat.cast_one,add_zero] at *
    change _ + 2*(P.card : ℤ) + 1 + t.energy live ≤ s.energy live at energy
    unfold TraversalState.energy at energy
    rw [len] at internal ⊢
    omega

end DCH.JoinDelete
