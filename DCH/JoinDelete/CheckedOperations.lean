module

public import DCH.JoinDelete.CheckedTraversal
public import DCH.JoinDelete.PublicDelete
import Mathlib.Tactic

/-! Public Join and Delete with recursively maintained extractors. Costs
combine the merger calls and the list/occurrence units in those calls.
The lookup of a physical occurrence uses the specified occurrence path. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

/-- The nonnegative bank and the two work counters in one expression. -/
def TraversalState.account {σ} (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) (s : TraversalState σ) : ℤ :=
  s.mergerTime + s.tree.potential φ + s.mergerUnits + ((C:ℤ)+1)*s.tree.totalCredit live

theorem account_le {σ φ C live} {s t : TraversalState σ} (b : s.Budget φ C t)
    (e : t.fullEnergy live ≤ s.fullEnergy live) : t.account φ C live ≤ s.account φ C live := by
  unfold TraversalState.Budget at b
  have b' : (t.mergerTime:ℤ) + t.tree.potential φ + (C:ℤ)*s.mergerUnits ≤
    s.mergerTime + s.tree.potential φ + (C:ℤ)*t.mergerUnits := by exact_mod_cast b
  unfold TraversalState.fullEnergy at e
  have m := mul_le_mul_of_nonneg_left e (Int.natCast_nonneg C)
  unfold TraversalState.account
  nlinarith

inductive DeleteRun {σ} (ops : Operations σ) (f : Form) (live : Point → Bool) :
    TraversalState σ → Point → TraversalState σ → Bool → List Point → Prop
  | hidden (absent : p ∉ UpperChain s.store) : DeleteRun ops f live s p s false []
  | visible (run : CheckedRun.atForm ops (markBit live p) f s p t L) : DeleteRun ops f live s p t true L

theorem checked_delete_subset {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (f : Form) (s : TraversalState σ) (valid : s.tree.Valid rep) (fit : f.Fits true s.tree)
    (live : Point → Bool) (oldLive : RootLive s live) (p : Point) (member : p ∈ livePoints s live) :
    let next := markBit live p
    ∃ t hit out, DeleteRun ops f live s p t hit out ∧ t.tree.Valid rep ∧ f.Fits true t.tree ∧
      RootLive t next ∧ livePoints t next = (livePoints s live).erase p ∧
      (hit = true ↔ p ∈ UpperChain (livePoints s live)) ∧
      out = newlyVisible (livePoints s live) ((livePoints s live).erase p) ∧
      t.store ⊆ s.store ∧ t.account φ C next ≤ s.account φ C live + 4*((C:ℤ)+1) := by
  let next := markBit live p
  let S := livePoints s live
  obtain ⟨stored,adj⟩ := mem_filter.mp member
  have marked := mark_bound rep s.tree valid live p adj
  change s.tree.credit next ≤ s.tree.credit live + (if p ∈ s.store then 4 else 0) at marked
  rw [ite_eq_left stored] at marked
  have internal := internalCredit_mark s.tree live adj
  change s.tree.internalCredit next ≤ s.tree.internalCredit live at internal
  have tot : s.tree.totalCredit next ≤ s.tree.totalCredit live + 4 := by unfold Node.totalCredit; omega
  have markAccount : s.account φ C next ≤ s.account φ C live + 4*((C:ℤ)+1) := by
    have m := mul_le_mul_of_nonneg_left tot (by positivity : 0 ≤ (C:ℤ)+1)
    unfold TraversalState.account
    linarith
  have same (q : Point) : next q = true ↔ q ≠ p ∧ live q = true := by
    by_cases e : q = p <;> simp [next,markBit,e]
  have data {t : TraversalState σ} (sub : t.store ⊆ s.store)
      (pres : ∀ q ∈ s.store, next q = true → q ∈ t.store) :
      livePoints t next = S.erase p := by
    ext q
    simp only [livePoints,S,mem_filter,mem_erase,same]
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,sub a,c⟩,fun ⟨a,b,c⟩ => ⟨pres q b ((same q).mpr ⟨a,c⟩),a,c⟩⟩
  have old := root_chain s live oldLive
  by_cases hit : p ∈ UpperChain s.store
  · obtain ⟨t,out,run,res⟩ := checked_traversal hs next f s valid fit p hit
    have change := res.clean.removal
    have inv : RootLive t next := by
      intro q hq
      have mem := mem_upperChain.mpr (mem_vertexFinset.mp hq)
      by_cases before : q ∈ UpperChain s.store
      · exact (same q).mpr ⟨fun e => change.absent (e ▸ upperVertices_subset _ (mem_vertexFinset.mp hq)),
          oldLive q (mem_vertexFinset.mpr (mem_upperChain.mp before))⟩
      · exact res.clean.survivors q (List.mem_filter.mpr ⟨mem,by simpa using before⟩)
    have data' := data change.subset (fun q hq hl =>
      change.preserve q hq ((same q).mp hl).1 (.inl hl))
    have hnew := (root_chain t next inv).trans (congrArg UpperChain data')
    have energy := res.energy
    have k := removalUnits_ge f
    refine ⟨t,true,out,.visible run,res.valid,res.fits,inv,data',by simp only [←old,iff_true_intro hit],?_,change.subset,
      (account_le res.budget (by omega : t.fullEnergy next ≤ s.fullEnergy next)).trans markAccount⟩
    rw [res.report]; unfold newlyVisible; rw [old,hnew]
  · have inv : RootLive s next := fun q hq => (same q).mpr
        ⟨fun e => hit (e ▸ mem_upperChain.mpr (mem_vertexFinset.mp hq)),oldLive q hq⟩
    have data' := data (t := s) Subset.rfl (fun _ h _ => h)
    have hnew := (root_chain s next inv).trans (congrArg UpperChain data')
    refine ⟨s,false,[],.hidden hit,valid,fit,inv,data',by simp [←old,hit],?_,Subset.rfl,markAccount⟩
    unfold newlyVisible; rw [←hnew,←old]; simp

theorem checked_delete {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (f : Form) (s : TraversalState σ) (valid : s.tree.Valid rep) (fit : f.Fits true s.tree)
    (live : Point → Bool) (oldLive : RootLive s live) (p : Point) (member : p ∈ livePoints s live) :
    let next := markBit live p
    ∃ t hit out, DeleteRun ops f live s p t hit out ∧ t.tree.Valid rep ∧ f.Fits true t.tree ∧
      RootLive t next ∧ livePoints t next = (livePoints s live).erase p ∧
      (hit = true ↔ p ∈ UpperChain (livePoints s live)) ∧
      out = newlyVisible (livePoints s live) ((livePoints s live).erase p) ∧
      t.account φ C next ≤ s.account φ C live + 4*((C:ℤ)+1) := by
  obtain ⟨t,hit,out,run,v,ft,rt,data,seen,result,_,cost⟩ := checked_delete_subset hs f s valid fit live oldLive p member
  exact ⟨t,hit,out,run,v,ft,rt,data,seen,result,cost⟩

/-- Create the two new parent mergers, then check the extractor. The
budget charges one visit to each supplied chain entry and one per call. -/
def joinRoot {σ} (a b : TraversalState σ) (m e : CallResult σ) (lm le : LocatorTable) : TraversalState σ :=
  ⟨.fork (.fork a.tree b.tree m.state lm) (.leaf []) e.state le,
    a.mergerTime + b.mergerTime + m.time + e.time,
    a.mergerUnits + b.mergerUnits + 2 + (UpperChain a.store).length + (UpperChain b.store).length +
      (UpperChain (a.store ∪ b.store)).length⟩

inductive JoinRun {σ} (ops : Operations σ) (live : Point → Bool) (l r : Form)
    (a b : TraversalState σ) : TraversalState σ → Prop
  | join (one : ops.create (UpperChain a.store) (UpperChain b.store) m)
      (two : ops.create (UpperChain (a.store ∪ b.store)) [] e)
      (check : CheckRun ops (l.join r) (CheckedRun.atForm ops live (.branch false l r))
        (joinRoot a b m e lm le) t) : JoinRun ops live l r a b t

theorem checked_join {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (l r : Form) (a b : TraversalState σ)
    (va : a.tree.Valid rep) (vb : b.tree.Valid rep) (fl : l.Fits true a.tree) (fr : r.Fits true b.tree)
    (dis : Disjoint a.store b.store) (live : Point → Bool) (ha : RootLive a live) (hb : RootLive b live) :
    let S := livePoints a live ∪ livePoints b live
    ∃ t, JoinRun ops live l r a b t ∧ t.tree.Valid rep ∧ (l.join r).Fits true t.tree ∧
      RootLive t live ∧ livePoints t live = S ∧ UpperChain t.store = UpperChain S ∧
      t.account φ C live ≤ a.account φ C live + b.account φ C live + ((C:ℤ)+1)*(2+66*S.card) := by
  let U := a.store ∪ b.store
  let S := livePoints a live ∪ livePoints b live
  have visible : ∀ q ∈ vertexFinset U, live q = true := fun q h =>
    (mem_union.mp (vertices_union_subset _ _ h)).elim (ha q) (hb q)
  have eqS : U.filter (fun p => live p = true) = S := by simp [U,S,livePoints,filter_union]
  obtain ⟨m,e,lm,le,one,two,valid,store,_,cost,credit⟩ := create_join hs a.tree b.tree va vb dis live ha hb
  let s := joinRoot a b m e lm le
  change s.tree.Valid rep at valid
  change s.store = U at store
  have fit : (l.join r).Fits false s.tree := by
    refine ⟨⟨fl,fr,by simp [Form.RootOK]⟩,True.intro,fun _ => ⟨rfl,rfl,?_,by simp⟩⟩
    exact (empty_subset _ : (∅ : Finset Point) ⊆ _)
  obtain ⟨t,check,res⟩ := check_branch hs true (g := .leaf)
    (checked_traversal hs live (.branch false l r)) s valid fit
  have outer : UpperChain t.store = UpperChain U := res.chain.trans (congrArg UpperChain store)
  have geom : vertexFinset t.store = vertexFinset U := by
    simpa only [upperChain_toFinset] using congrArg List.toFinset outer
  have inv : RootLive t live := fun q h => visible q (geom ▸ h)
  have data : livePoints t live = S := by
    rw [←eqS,←store]
    ext q
    simp only [livePoints,mem_filter]
    exact ⟨fun h => ⟨res.sub h.1,h.2⟩,fun h => ⟨res.keep q h.1 h.2,h.2⟩⟩
  have loops : (UpperChain a.store).length + (UpperChain b.store).length + (UpperChain U).length ≤ 2*S.card := by
    have bound (z : TraversalState σ) (h : RootLive z live) : (UpperChain z.store).length ≤ (livePoints z live).card :=
      (chain_length z.store) ▸ card_le_card (fun _ hv => mem_filter.mpr ⟨upperVertices_subset _ (mem_vertexFinset.mp hv),h _ hv⟩)
    have ab := Finset.card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _) :
      Disjoint (livePoints a live) (livePoints b live))
    have root : (UpperChain U).length ≤ S.card := by
      rw [chain_length,←eqS]
      exact card_le_card (fun _ h => mem_filter.mpr ⟨upperVertices_subset _ (mem_vertexFinset.mp h),visible _ h⟩)
    dsimp only [S] at *
    have aa := bound a ha; have bb := bound b hb
    omega
  have i := internalCredit_join a.tree b.tree m.state lm e.state le live ha hb
  change s.tree.internalCredit live ≤ a.tree.internalCredit live + b.tree.internalCredit live + 16*((U.filter _).card:ℤ) at i
  change s.tree.credit live ≤ a.tree.credit live + b.tree.credit live + 16*((U.filter _).card:ℤ) at credit
  rw [eqS] at i credit
  have total : s.tree.totalCredit live ≤ a.tree.totalCredit live + b.tree.totalCredit live + 64*(S.card:ℤ) := by
    unfold Node.totalCredit; omega
  change m.time+φ m.state+e.time+φ e.state ≤ C*(2+2*(U.filter _).card) at cost
  rw [eqS] at cost
  have cost' : (m.time:ℤ) + φ m.state + e.time + φ e.state ≤ (C:ℤ)*(2+2*S.card) := by exact_mod_cast cost
  have account : s.account φ C live ≤ a.account φ C live + b.account φ C live + ((C:ℤ)+1)*(2+66*S.card) := by
    have pay := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ (C:ℤ)+1)
    unfold TraversalState.account
    change _ + _ + _ + ((C:ℤ)+1)*s.tree.totalCredit live ≤ _
    simp only [s,joinRoot,Node.potential,Nat.cast_add,add_zero] at *
    change (UpperChain a.store).length + (UpperChain b.store).length + (UpperChain (a.store ∪ b.store)).length ≤ 2*S.card at loops
    push_cast at *
    nlinarith only [pay,cost',show ((UpperChain a.store).length:ℤ) + (UpperChain b.store).length +
      (UpperChain (a.store ∪ b.store)).length ≤ 2*S.card by exact_mod_cast loops]
  exact ⟨t,.join one two check,res.valid,res.fits,inv,data,(root_chain t live inv).trans (congrArg UpperChain data),
    (account_le res.budget res.energy).trans account⟩

end DCH.JoinDelete
