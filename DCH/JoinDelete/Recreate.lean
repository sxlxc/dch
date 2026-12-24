module

public import DCH.JoinDelete.Extract
import Mathlib.Tactic

/-! CheckExtractor at one node (§3.2). The child purges tombstones during
relocation. The live union and visible representatives of the even node
survive the subsequent merger creation. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

/-- In one rebuilding operation, 3 units per extracted vertex cover its
new leaf occurrence. Further units pay for the new merger's inputs. -/
theorem recreate {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (live : Point → Bool) (s : TraversalState σ) (valid : s.tree.Valid rep)
    (X : Finset Point) (dis : Disjoint s.store X) (hx : X ⊆ vertexFinset (s.store ∪ X))
    (trigger : (vertexFinset s.store).card + 3*X.card < 2*(vertexFinset (s.store ∪ X)).card) :
    let P := vertexFinset s.store ∩ vertexFinset (s.store ∪ X)
    let V := vertexFinset (s.store ∪ X)
    let L := (UpperChain (s.store ∪ X)).filter fun p => decide (p ∉ X)
    ∃ t ans loc, BatchMove ops live s L t ∧ t.tree.Valid rep ∧
      ops.create (UpperChain t.store) (UpperChain V) ans ∧
      (Node.fork t.tree (.leaf (UpperChain V)) ans.state loc).Valid rep ∧
      UpperChain (t.store ∪ V) = UpperChain (s.store ∪ X) ∧
      s.Budget φ C t ∧ t.store ∪ V ⊆ s.store ∪ X ∧
      (∀ q ∈ s.store ∪ X, live q = true → q ∈ t.store ∪ V) ∧
      (UpperChain t.store).length + (UpperChain V).length + 2*P.card + 1 +
        t.energy live ≤ s.energy live ∧
      ans.time + φ ans.state ≤ C*(1+(UpperChain t.store).length+(UpperChain V).length) ∧
      ans.output = (UpperChain (s.store ∪ X)).map loc.locate := by
  let P := vertexFinset s.store ∩ vertexFinset (s.store ∪ X)
  let V := vertexFinset (s.store ∪ X)
  let L := (UpperChain (s.store ∪ X)).filter fun p => decide (p ∉ X)
  have hpC : P ⊆ s.store := fun q h => upperVertices_subset _ (mem_vertexFinset.mp (mem_inter.mp h).1)
  have disP := dis.symm.mono_right hpC
  have splitV : X ∪ P = V := (extract_relocate s.store X dis hx).2.1
  have members : L.toFinset = P := by
    ext q
    have eq : q ∈ V ↔ q ∈ X ∨ q ∈ P := by rw [←splitV,mem_union]
    have hq : q ∈ L ↔ q ∈ V ∧ q ∉ X := by simp [L,V]
    rw [List.mem_toFinset,hq,eq]
    have hn : q ∈ X → q ∉ P := fun h => disjoint_left.mp disP h
    tauto
  have nd : L.Nodup := ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
  obtain ⟨t,moved,vt,bud,sub,excl,keep,delta⟩ := batch_move hs live s valid L nd
    (fun q h => (mem_inter.mp (members ▸ List.mem_toFinset.mpr h : q ∈ P)).1)
  have sep : Disjoint t.store V := by
    rw [←splitV,Finset.disjoint_union_right]
    exact ⟨dis.mono_left sub, members ▸ excl⟩
  have allSub : t.store ∪ V ⊆ s.store ∪ X :=
    union_subset (sub.trans subset_union_left) (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))
  have clos := closure_eq_of_vertices_live allSub (show V ⊆ t.store ∪ V from subset_union_right)
  have vertices : vertexFinset (t.store ∪ V) = V := by
    ext p; simp only [mem_vertexFinset,V,upperVertices,clos]
  have chain : UpperChain (t.store ∪ V) = UpperChain (s.store ∪ X) := by
    unfold UpperChain; rw [vertices]
  let I := inputsAt false t.store V
  have il : I.Legal := by simp [I,Inputs.Legal,inputsAt]
  obtain ⟨ans,call⟩ := hs.create_total I il
  obtain ⟨loc,rp,out,cost,_⟩ := hs.create_correct I il _ call
  have eV : vertexFinset V = V := by
    have e := congrArg List.toFinset (upperChain_vertices (s.store ∪ X))
    simp only [upperChain_toFinset] at e
    exact e
  have storeV : (Node.leaf (UpperChain V) : Node σ).store = V := by simp [Node.store,eV]
  have vv : (Node.leaf (UpperChain V) : Node σ).Valid rep := by simp [Node.Valid]
  have newValid : (Node.fork t.tree (.leaf (UpperChain V)) ans.state loc).Valid rep := by
    refine ⟨vt,vv,by rw [storeV]; exact sep,?_⟩
    rw [storeV]; exact rp
  refine ⟨t,ans,loc,moved,vt,call,newValid,chain,bud,allSub,?_,?_,cost,?_⟩
  · intro q hq alive
    by_cases vis : q ∈ V
    · exact mem_union_right _ vis
    · have hC := (mem_union.mp hq).resolve_right fun h => vis (hx h)
      refine mem_union_left _ (keep q hC (fun h => vis ?_) (.inl alive))
      exact (mem_inter.mp (members ▸ List.mem_toFinset.mpr h : q ∈ P)).2
  · have tHidden : vertexFinset t.store \ (vertexFinset s.store \ P) =
        vertexFinset t.store \ vertexFinset s.store := by
      ext p
      have miss : p ∈ vertexFinset t.store → p ∉ P := fun h => disjoint_left.mp
        (members ▸ excl : Disjoint t.store P) (upperVertices_subset _ (mem_vertexFinset.mp h))
      simp only [mem_sdiff]; tauto
    have ndU (A : Finset Point) := (upperChain_increasing A).imp (fun h e => h.ne (congrArg Prod.fst e))
    have len (A : Finset Point) : (UpperChain A).length = (vertexFinset A).card := by
      rw [←upperChain_toFinset]; exact (List.toFinset_card_of_nodup (ndU A)).symm
    have fresh : (newlyVisible s.store t.store).toFinset = vertexFinset t.store \ vertexFinset s.store := by
      ext p; simp [newlyVisible]
    have size := extractor_rebuild_charge s.store X t.store dis hx trigger
    change (X ∪ P).card + (vertexFinset t.store).card < 3*P.card+
      (vertexFinset t.store \ (vertexFinset s.store \ P)).card at size
    have lenP : L.length = P.card := by rw [←members,List.toFinset_card_of_nodup nd]
    have lenF := List.toFinset_card_of_nodup ((ndU t.store).filter
      (fun p => decide (p ∉ UpperChain s.store)))
    change (newlyVisible s.store t.store).toFinset.card = (newlyVisible s.store t.store).length at lenF
    rw [fresh] at lenF
    rw [tHidden,splitV] at size
    rw [lenP] at delta
    rw [len,len,eV]
    change (vertexFinset t.store).card + V.card + 2*P.card + 1 + t.energy live ≤ s.energy live
    rw [lenF] at size
    omega
  · simpa [I,inputsAt_visible,chain] using out

end DCH.JoinDelete
