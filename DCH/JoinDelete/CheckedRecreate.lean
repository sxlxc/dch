module

public import DCH.JoinDelete.CheckedBatch
import Mathlib.Tactic

/-! Running CheckExtractor after the recursive deletion and tombstone
flush. Moves run the complete operation on the smaller left subtree;
the old root report remains valid across this rebuilding. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

def extractList (S X : Finset Point) := (UpperChain (S ∪ X)).filter fun p => decide (p ∉ X)

def needsExtraction (S X : Finset Point) := (vertexFinset S).card + 3*X.card < 2*(vertexFinset (S ∪ X)).card

def Form.Needs {σ} (f : Form) (s : Node σ) : Prop :=
  match f, s with
  | .branch true _ _, .fork a b _ _ => needsExtraction a.store b.store
  | _, _ => False

inductive CheckRun {σ} (ops : Operations σ) (f : Form) (child : PhysicalStep σ) :
    TraversalState σ → TraversalState σ → Prop
  | keep (settled : ¬ f.Needs s.tree) : CheckRun ops f child s s
  | rebuild {c : TraversalState σ} {X : List Point} {m loc}
      (needed : f.Needs (.fork c.tree (.leaf X) m loc))
      (batch : MoveRun child c (extractList c.store X.toFinset) t)
      (call : ops.create (UpperChain t.store) (UpperChain (vertexFinset (c.store ∪ X.toFinset))) ans)
      (loc' : LocatorTable) :
      CheckRun ops f child ⟨.fork c.tree (.leaf X) m loc,c.mergerTime,c.mergerUnits⟩
        ⟨.fork t.tree (.leaf (UpperChain (vertexFinset (c.store ∪ X.toFinset)))) ans.state loc',
          t.mergerTime + ans.time,t.mergerUnits + 1 + (UpperChain t.store).length +
            (UpperChain (vertexFinset (c.store ∪ X.toFinset))).length⟩

structure Settled {σ} (f : Form) (rep : σ → Inputs → LocatorTable → Prop)
    (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) (s t : TraversalState σ) : Prop where
  valid : t.tree.Valid rep
  fits : f.Fits true t.tree
  chain : UpperChain t.store = UpperChain s.store
  sub : t.store ⊆ s.store
  keep : ∀ q ∈ s.store, live q = true → q ∈ t.store
  budget : s.Budget φ C t
  energy : t.fullEnergy live ≤ s.fullEnergy live

theorem extractList_set {S X : Finset Point} (dis : Disjoint S X) (hx : X⊆vertexFinset (S∪X)) :
    (extractList S X).toFinset=vertexFinset S∩vertexFinset (S∪X) := by
  let V := vertexFinset (S∪X)
  let P := vertexFinset S∩V
  have splitV : X∪P=V := (extract_relocate S X dis hx).2.1
  ext q
  have eq : q∈V ↔ q∈X ∨ q∈P := by rw [←splitV,mem_union]
  have member : q∈extractList S X ↔ q∈V ∧ q∉X := by simp [V,extractList]
  have away : q∈X → q∉P := fun h hm => disjoint_left.mp dis
    (upperVertices_subset _ (mem_vertexFinset.mp (mem_inter.mp hm).1)) h
  change q∈(extractList S X).toFinset ↔ q∈P
  rw [List.mem_toFinset,member,eq];tauto

theorem extractList_nodup (S X : Finset Point) : (extractList S X).Nodup :=
  ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)).filter _

/-- The paper's extractor potential pays for the move batch and the actual
new merger. The final table is the one published by that creation. -/
theorem settled_after_create {σ f rep φ C live} (s t : TraversalState σ) (X : List Point) (m loc)
    (v : (Node.fork s.tree (.leaf X) m loc).Valid rep)
    (fit : (Form.branch true f .leaf).Fits false (.fork s.tree (.leaf X) m loc))
    (need : needsExtraction s.store X.toFinset)
    (batch : BatchBound f rep φ C live s (extractList s.store X.toFinset) t)
    (ans : CallResult σ) (loc' : LocatorTable)
    (rp : rep ans.state (inputsAt false t.store (vertexFinset (s.store∪X.toFinset))) loc')
    (cost : ans.time+φ ans.state≤C*(1+(UpperChain t.store).length+(UpperChain (vertexFinset (s.store∪X.toFinset))).length)) :
    let V := vertexFinset (s.store∪X.toFinset)
    Settled (.branch true f .leaf) rep φ C live ⟨.fork s.tree (.leaf X) m loc,s.mergerTime,s.mergerUnits⟩
      ⟨.fork t.tree (.leaf (UpperChain V)) ans.state loc',t.mergerTime+ans.time,
        t.mergerUnits+1+(UpperChain t.store).length+(UpperChain V).length⟩ := by
  let S := s.store ∪ X.toFinset
  let P := vertexFinset s.store ∩ vertexFinset S
  let V := vertexFinset S
  let L := extractList s.store X.toFinset
  obtain ⟨_,vx,dis,_⟩ := v
  obtain ⟨proper,_,hx,_⟩ := fit.2.2 rfl
  change X.toFinset ⊆ vertexFinset (s.store ∪ X.toFinset) at hx
  have splitV : X.toFinset ∪ P = V := (extract_relocate s.store X.toFinset dis hx).2.1
  have members : L.toFinset=P := extractList_set dis hx
  have len : L.length=P.card := by rw [←members,List.toFinset_card_of_nodup (extractList_nodup ..)]
  obtain ⟨vt,ft,budget,sub,excl,keep,delta⟩ := batch
  change t.fullEnergy live+(newlyVisible s.store t.store).length+removalUnits f*L.length≤s.fullEnergy live at delta
  have sep : Disjoint t.store V := by
    rw [←splitV,Finset.disjoint_union_right]
    exact ⟨dis.mono_left sub, members ▸ excl⟩
  have allSub : t.store ∪ V ⊆ S :=
    union_subset (sub.trans subset_union_left) (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))
  have clos := closure_eq_of_vertices_live allSub (show V ⊆ t.store ∪ V from subset_union_right)
  have vertices : vertexFinset (t.store ∪ V) = V := by ext p; simp only [mem_vertexFinset,V,upperVertices,clos]
  have chain : UpperChain (t.store ∪ V) = UpperChain S := by unfold UpperChain; rw [vertices]
  have keepAll (q : Point) (hq : q ∈ S) (alive : live q = true) : q ∈ t.store ∪ V := by
    by_cases vis : q ∈ V
    · exact mem_union_right _ vis
    · have hC := (mem_union.mp hq).resolve_right fun h => vis (hx h)
      refine mem_union_left _ (keep q hC (fun h => vis ?_) (.inl alive))
      exact (mem_inter.mp (members ▸ List.mem_toFinset.mpr h : q ∈ P)).2
  have vstore : (UpperChain V).toFinset = V := by rw [show UpperChain V = UpperChain S from upperChain_vertices S,upperChain_toFinset]
  have vv : (Node.leaf (UpperChain V) : Node σ).Valid rep := by simp [Node.Valid]
  let parent := Node.fork t.tree (.leaf (UpperChain V)) ans.state loc'
  have valid : parent.Valid rep := by
    refine ⟨vt,vv,?_,?_⟩
    · change Disjoint t.store (UpperChain V).toFinset; rwa [vstore]
    · change rep _ (inputsAt false t.store (UpperChain V).toFinset) _; rwa [vstore]
  have root := levelCredit_relocate chain allSub keepAll
  have fitNew : (Form.branch true f .leaf).Fits true parent := by
    refine ⟨ft,True.intro,fun _ => ⟨ft.proper.trans (fit.1.proper.symm.trans proper),rfl,?_,?_⟩⟩
    · change (UpperChain V).toFinset ⊆ vertexFinset (t.store ∪ (UpperChain V).toFinset)
      rw [vstore,vertices]
    · change _ → 2*(vertexFinset (t.store ∪ (UpperChain V).toFinset)).card ≤ _ + 3*(UpperChain V).toFinset.card
      rw [vstore,vertices]; omega
  have parentS : parent.store = t.store ∪ V := by change _ ∪ (UpperChain V).toFinset = _; rw [vstore]; rfl
  refine ⟨valid,fitNew,?_,?_,?_,?_,?_⟩
  · change UpperChain parent.store = UpperChain S; rwa [parentS]
  · change parent.store ⊆ S; rwa [parentS]
  · change ∀ q ∈ S, live q = true → q ∈ parent.store; rwa [parentS]
  · change t.mergerTime + ans.time + parent.potential φ + C*s.mergerUnits ≤ s.mergerTime + (Node.fork s.tree (.leaf X) m loc).potential φ + C*(t.mergerUnits + 1 + (UpperChain t.store).length + (UpperChain V).length)
    unfold TraversalState.Budget at budget
    change ans.time + φ ans.state ≤ C*(1+(UpperChain t.store).length + (UpperChain V).length) at cost
    simp only [parent,Node.potential,Nat.mul_add,Nat.mul_one] at *
    omega
  · have miss : vertexFinset t.store \ (vertexFinset s.store \ P) = vertexFinset t.store \ vertexFinset s.store := by
      ext p
      have no : p ∈ vertexFinset t.store → p ∉ P := fun h => disjoint_left.mp
        (members ▸ excl : Disjoint t.store P) (upperVertices_subset _ (mem_vertexFinset.mp h))
      simp only [mem_sdiff]; tauto
    have size := extractor_rebuild_charge s.store X.toFinset t.store dis hx need
    change (X.toFinset ∪ P).card + (vertexFinset t.store).card < 3*P.card+
      (vertexFinset t.store \ (vertexFinset s.store \ P)).card at size
    rw [miss,splitV,←newlyVisible_length] at size
    have sizeV : (UpperChain V).length = V.card := by rw [show UpperChain V = UpperChain S from upperChain_vertices S, chain_length]
    have leaf := extractor_leaf_cost rep live X (UpperChain V) vx vv P (vstore.trans splitV.symm)
    have units : removalUnits f = 17 := by simp [removalUnits,←fit.1.proper,proper]
    rw [units,len] at delta
    have rootEq : levelCredit live (t.tree.store ∪ (UpperChain V).toFinset) =
      levelCredit live (s.tree.store ∪ X.toFinset) := by rw [vstore]; exact root
    change ((t.mergerUnits + 1 + (UpperChain t.store).length + (UpperChain V).length : ℕ) : ℤ) + parent.totalCredit live ≤ s.mergerUnits + (Node.fork s.tree (.leaf X) m loc).totalCredit live
    unfold TraversalState.fullEnergy at delta
    dsimp only [parent]
    simp only [Node.totalCredit,Node.internalCredit,Node.credit,Node.store,rootEq,Nat.cast_add,Nat.cast_one,add_zero] at *
    rw [sizeV,chain_length]
    omega

theorem checked_recreate {σ step f rep φ C live ops} (hs : Spec (σ := σ) ops rep φ C)
    (ih : Finishes step f rep φ C live)
    (s : TraversalState σ) (X : List Point) (m loc)
    (v : (Node.fork s.tree (.leaf X) m loc).Valid rep)
    (fit : (Form.branch true f .leaf).Fits false (.fork s.tree (.leaf X) m loc))
    (need : needsExtraction s.store X.toFinset) :
    let old : TraversalState σ := ⟨.fork s.tree (.leaf X) m loc,s.mergerTime,s.mergerUnits⟩
    ∃ z, CheckRun ops (.branch true f .leaf) step old z ∧ Settled (.branch true f .leaf) rep φ C live old z := by
  let V := vertexFinset (s.store∪X.toFinset)
  let L := extractList s.store X.toFinset
  have members := extractList_set v.2.2.1 (fit.2.2 rfl).2.2.1
  obtain ⟨t,moved,ok,shape,budget,sub,absent,keep,energy⟩ := move_checked ih s v.1 fit.1 L (extractList_nodup ..)
    (fun q h => (mem_inter.mp (members ▸ List.mem_toFinset.mpr h : q∈vertexFinset s.store∩V)).1)
  let I := inputsAt false t.store V
  have legal : I.Legal := by simp [I,Inputs.Legal,inputsAt]
  obtain ⟨ans,call⟩ := hs.create_total I legal
  obtain ⟨loc',rp,_,cost,_⟩ := hs.create_correct I legal _ call
  exact ⟨_,.rebuild (f:=.branch true f .leaf) (X:=X) (c:=s) (m:=m) (loc:=loc) need moved call loc',
    settled_after_create s t X m loc v fit need ⟨ok,shape,budget,sub,absent,keep,energy⟩ ans loc' rp cost⟩

end DCH.JoinDelete
