module

public import DCH.JoinDelete.Credit
import Mathlib.Tactic

/-! Bottom-up execution of the removal path, with recursive tombstone
removal at every level (§3.2, before CheckExtractor). The merger
operations and their potential are those of Theorem 4. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Merger Finset

def Node.potential {σ} (φ : σ → ℕ) : Node σ → ℕ
  | .leaf _ => 0
  | .fork a b m _ => a.potential φ + b.potential φ + φ m

@[simp] theorem forkAt_potential {σ} (φ : σ → ℕ) (d : Bool) (a b : Node σ) (m loc) :
    (forkAt d a b m loc).potential φ = a.potential φ + b.potential φ + φ m := by
  cases d <;> simp [forkAt,Node.potential,add_comm]

/-- The two counters accumulate actual merger times and their input/output
budgets. Leaf and locator-list overhead is accounted for separately. -/
structure TraversalState (σ : Type) where
  tree : Node σ
  mergerTime : ℕ
  mergerUnits : ℕ

def TraversalState.store {σ} (s : TraversalState σ) := s.tree.store

def TraversalState.Budget {σ} (φ : σ → ℕ) (C : ℕ) (s t : TraversalState σ) : Prop :=
  t.mergerTime + t.tree.potential φ + C*s.mergerUnits ≤
    s.mergerTime + s.tree.potential φ + C*t.mergerUnits

theorem TraversalState.Budget.trans {σ φ C} {s t u : TraversalState σ}
    (a : s.Budget φ C t) (b : t.Budget φ C u) : s.Budget φ C u := by
  unfold TraversalState.Budget at *; omega

abbrev PhysicalStep (σ : Type) := TraversalState σ → Point → TraversalState σ → List Point → Prop

/-- Geometric postcondition of the child removal and its complete flush. -/
structure CleanRemoval (live : Point → Bool) (S T : Finset Point) (p : Point) : Prop where
  visible : p ∈ UpperChain S
  removal : Removal live S T p
  survivors : ∀ q ∈ newlyVisible S T, live q = true

theorem CleanRun.live_output {σ : Type} {step : PhysicalStep σ} {live s t ps acc out v d g}
    (run : CleanRun step live s ps acc t out v d g) :
    (∀ q ∈ acc, live q = true) → ∀ q ∈ out, live q = true := by
  induction run with
  | nil => exact id
  | keep h _ ih => intro ha; exact ih (by simpa using And.intro h ha)
  | drop _ _ _ _ i j => exact fun ha => j (i ha)

/-- One descent takes the occurrence address at the current parent and
processes only its owning child. Read the returned addresses in order.
The choice of side and the leaf cut are specified by the occurrence path. -/
inductive Visit {σ : Type} (ops : Operations σ) (live : Point → Bool) (child : PhysicalStep σ) :
    PhysicalStep σ where
  | leaf (A B : List Point) (p : Point) (time units : ℕ) :
      Visit ops live child ⟨.leaf (A ++ p::B),time,units⟩ p ⟨.leaf (A++B),time,units⟩ []
  | up {d c sibling m loc p time units raw intermediate cleaned acc v deaths g}
      (sub : child ⟨c,time,units⟩ p intermediate raw)
      (flush : CleanRun child live intermediate raw [] cleaned acc v deaths g)
      (childResult : CleanRemoval live c.store cleaned.store p)
      {r : CallResult σ} (call : ops.replace m d (loc.locate p) acc.reverse r)
      {report : List Point} (readout : r.output.map (ops.read r.state) = report.map some)
      (loc' : LocatorTable) :
      Visit ops live child ⟨forkAt d c sibling m loc,time,units⟩ p
        ⟨forkAt d cleaned.tree sibling r.state loc',cleaned.mergerTime+r.time,
          cleaned.mergerUnits+(1+acc.length+r.output.length)⟩ report

/-- The height index bounds descent between mergers. Within each level,
the worklist performs any number of finite recursive physical erasures. -/
def physicalRun {σ} (ops : Operations σ) (live : Point → Bool) : ℕ → PhysicalStep σ
  | 0 => Visit ops live fun _ _ _ _ => False
  | h+1 => Visit ops live (physicalRun ops live h)

private theorem leaf_total {σ} (ops : Operations σ) (live : Point → Bool) (child : PhysicalStep σ)
    (A B : List Point) (p : Point) (time units : ℕ)
    (valid : A ++ p::B = UpperChain (A ++ p::B).toFinset) :
    let old : TraversalState σ := ⟨.leaf (A ++ p::B),time,units⟩
    let fresh : TraversalState σ := ⟨.leaf (A++B),time,units⟩
    (A++B = UpperChain fresh.store) ∧ Removal live old.store fresh.store p ∧
    Visit ops live child old p fresh (newlyVisible old.store fresh.store) := by
  let S := (A ++ p::B).toFinset
  let T := (A++B).toFinset
  have sorted := upperChain_increasing S
  rw [←valid] at sorted
  obtain ⟨_,b,ab⟩ := List.pairwise_append.mp sorted
  have absent : p ∉ T := by
    intro hm
    rcases List.mem_append.mp (List.mem_toFinset.mp hm) with hp|hp
    · exact (ab p hp p (by simp)).false
    · exact ((List.pairwise_cons.mp b).1 p hp).false
  have del : Removal live S T p := by
    refine ⟨?_,absent,?_⟩
    · dsimp [S,T]; intro q; simp; tauto
    · dsimp [S,T]; intro q; simp; tauto
  have empty : newlyVisible S T = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have hv := upperVertices_subset _ (mem_upperChain.mp hq)
    have old : q ∈ UpperChain S := valid ▸ List.mem_toFinset.mp (del.subset hv)
    simp [old]
  have hc := del.splice valid.symm
  rw [empty] at hc
  refine ⟨by change A ++ B = UpperChain T; simpa using hc.symm,del,?_⟩
  change Visit _ _ _ _ _ _ (newlyVisible S T)
  rw [empty]
  exact .leaf A B p time units

def TraversalState.energy {σ} (live : Point → Bool) (s : TraversalState σ) : ℤ :=
  s.mergerUnits + s.tree.credit live

/-- Postcondition for a raw removal. At this interface the parent can
still receive marked locators. The caller cleans them before proceeding. -/
def RemovesAt {σ} (step : PhysicalStep σ) (rep : σ → Inputs → LocatorTable → Prop)
    (live : Point → Bool) (φ : σ → ℕ) (C h : ℕ) : Prop :=
  ∀ s : TraversalState σ, s.tree.Valid rep → s.tree.height ≤ h → ∀ p ∈ UpperChain s.store,
    ∃ t, t.tree.Valid rep ∧ t.tree.height ≤ h ∧ s.Budget φ C t ∧
      RawCharge (TraversalState.energy live) live s t (newlyVisible s.store t.store) ∧
      step s p t (newlyVisible s.store t.store) ∧ Removal live s.store t.store p

theorem clean_child {σ child rep live φ C h} (ih : RemovesAt (σ := σ) child rep live φ C h)
    (s : TraversalState σ) (valid : s.tree.Valid rep) (height : s.tree.height ≤ h)
    (p : Point) (hit : p ∈ UpperChain s.store) :
    ∃ t u raw returned v d g,
      child s p t raw ∧ CleanRun child live t raw [] u returned.reverse v d g ∧
      u.tree.Valid rep ∧ u.tree.height ≤ h ∧ s.Budget φ C u ∧
      u.energy live + returned.length + 5 ≤ s.energy live ∧
      Removal live s.store u.store p ∧ returned = newlyVisible s.store u.store := by
  obtain ⟨t,vt,hh,budget,charge,run,del⟩ := ih s valid height p hit
  obtain ⟨A,B,cut⟩ := List.append_of_mem hit
  let allowed := fun u : TraversalState σ => u.tree.Valid rep ∧ u.tree.height ≤ h ∧ s.Budget φ C u
  let charged : PhysicalStep σ := fun a q z L => child a q z L ∧
    RawCharge (TraversalState.energy live) live a z L
  have total (u : TraversalState σ) (hu : allowed u) (q : Point) (hq : q ∈ UpperChain u.store)
      (_ : live q = false) : ∃ z, allowed z ∧ charged u q z (newlyVisible u.store z.store) ∧
        Removal live u.store z.store q := by
    obtain ⟨z,vz,hz,bz,cost,er,shrink⟩ := ih u hu.1 hu.2.1 q hq
    exact ⟨z,⟨vz,hz,hu.2.2.trans bz⟩,⟨er,cost⟩,shrink⟩
  obtain ⟨u,R,v,d,g,hu,flush,chain,_,sub,keep⟩ :=
    clean_total TraversalState.store live charged allowed total t ⟨vt,hh,budget⟩ _ [] A B (del.splice cut)
  obtain ⟨change,eq⟩ := del.after_clean cut chain sub keep
  have count := flush.charge (E := TraversalState.energy live) (fun _ _ _ _ h _ => h.2)
  unfold RawCharge at charge
  simp only [List.append_nil,List.length_reverse,List.length_nil,Nat.cast_zero,sub_zero] at count
  exact ⟨t,u,_,R,v,d,g,run,by simpa using flush.mapStep (g := child) (fun _ _ _ _ h => h.1),
    hu.1,hu.2.1,hu.2.2,by omega,change,eq⟩


private theorem up_total {σ ops rep φ C live h child} (hs : Spec (σ := σ) ops rep φ C)
    (ih : RemovesAt child rep live φ C h) (d : Bool) (c r : Node σ) (m loc time units)
    (valid : (forkAt d c r m loc).Valid rep) (height : (forkAt d c r m loc).height ≤ h+1)
    (p : Point) (hit : p ∈ UpperChain (c.store ∪ r.store)) (hc : p ∈ c.store) :
    let s : TraversalState σ := ⟨forkAt d c r m loc,time,units⟩
    ∃ t, t.tree.Valid rep ∧ t.tree.height ≤ h+1 ∧ s.Budget φ C t ∧ RawCharge (TraversalState.energy live) live s t (newlyVisible s.store t.store) ∧
      Visit ops live child s p t (newlyVisible s.store t.store) ∧ Removal live s.store t.store p := by
  obtain ⟨vc,vr,dis,rp⟩ := (forkAt_valid ..).mp valid
  have heights : c.height ≤ h ∧ r.height ≤ h := by simpa using height
  have hitC := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child subset_union_left hc (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  obtain ⟨t,u,raw,L,v,e,g,sub,flush,vu,hu,budget,energy,del,eqL⟩ :=
    clean_child ih ⟨c,time,units⟩ vc heights.1 p hitC
  let I := inputsAt d c.store r.store
  let J := inputsAt d u.store r.store
  obtain ⟨legal,eqJ⟩ := del.legal_call d hit hc
  rw [←eqL] at legal eqJ
  obtain ⟨ans,call⟩ := hs.replace_total _ _ _ rp _ _ _ legal
  obtain ⟨loc',rep',hout,_stable,cost,_peak⟩ := hs.replace_correct _ _ _ rp _ _ _ legal _ call
  change (inputsAt d c.store r.store).replace d p L = inputsAt d u.store r.store at eqJ
  rw [eqJ] at rep' hout
  let report := newlyVisible (c.store ∪ r.store) (u.store ∪ r.store)
  have report_eq : I.report J = report := by
    unfold Inputs.report I J report newlyVisible
    rw [inputsAt_visible,inputsAt_visible]
  have out : ans.output = report.map loc'.locate := by simpa only [←report_eq] using hout
  have readout : ans.output.map (ops.read ans.state) = report.map some := by
    rw [out,List.map_map]
    refine List.map_congr_left fun q hq => ?_
    apply (hs.locators _ _ _ rep').2
    rw [inputsAt_visible]
    exact (List.mem_filter.mp hq).1
  let z : TraversalState σ := ⟨forkAt d u.tree r ans.state loc',u.mergerTime + ans.time,
    u.mergerUnits + (1+L.reverse.length+ans.output.length)⟩
  have validZ : z.tree.Valid rep :=
    (forkAt_valid ..).mpr ⟨vu,vr,dis.mono_left del.subset,rep'⟩
  have hZ : z.tree.height ≤ h+1 := by simpa [z] using And.intro hu heights.2
  have bound : (TraversalState.mk (forkAt d c r m loc) time units).Budget φ C z := by
    simp only [TraversalState.Budget,z,forkAt_potential,List.length_reverse,Nat.mul_add] at *
    omega
  change L = newlyVisible c.store u.store at eqL
  have run : Visit ops live child ⟨forkAt d c r m loc,time,units⟩ p z report :=
    .up sub flush ⟨hitC,del,by rw [←eqL]; simpa using flush.live_output (by simp)⟩
      (by simpa using call) readout loc'
  have change := del.union (disjoint_left.mp dis hc)
  have delta := levelCredit_remove change hit
  have part := count_partition live report
  have length : ans.output.length = report.length := by simp [out]
  have pos : 0 ≤ liveCount live report := Int.natCast_nonneg _
  have energy' : RawCharge (TraversalState.energy live) live ⟨forkAt d c r m loc,time,units⟩ z report := by
    simp only [RawCharge,TraversalState.energy,z,forkAt_credit,List.length_reverse,Nat.cast_add,
      Nat.cast_one,length] at *
    change levelCredit live (u.tree.store ∪ r.store) + 4*liveCount live report + 4 =
      levelCredit live (c.store ∪ r.store) + 4*deadCount live report at delta
    omega
  refine ⟨z,validZ,hZ,bound,?_,?_,?_⟩
  · simpa [TraversalState.store,z,report] using energy'
  · change Visit _ _ _ _ _ z (newlyVisible (forkAt d c r m loc).store z.store)
    simpa [TraversalState.store,z,report] using run
  · simpa [TraversalState.store,z] using (del.union (disjoint_left.mp dis hc))

/-- Physical deletion before the extractor checks. Each parent runs its
actual merger operation on the cleaned child report. The sum of merger
potentials telescopes across every such call, including recursive calls
for tombstones. -/
theorem physicalRun_total {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (live : Point → Bool) (h : ℕ) :
    RemovesAt (physicalRun ops live h) rep live φ C h := by
  have leaf_bound (A B : List Point) (p : Point)
      (valid : A ++ p::B = UpperChain (A ++ p::B).toFinset)
      (time units : ℕ) :
      let s : TraversalState σ := ⟨.leaf (A++p::B),time,units⟩
      let t : TraversalState σ := ⟨.leaf (A++B),time,units⟩
      RawCharge (TraversalState.energy live) live s t (newlyVisible s.store t.store) := by
    obtain ⟨hc,del,_⟩ := leaf_total ops live (fun _ _ _ _ => False) A B p time units valid
    have hit : p ∈ UpperChain (A++p::B).toFinset := by rw [←valid]; simp
    have ch := levelCredit_remove del hit
    have sp := del.splice valid.symm
    rw [←hc] at sp
    have empty := List.append_cancel_left (List.append_cancel_right (show
      A ++ [] ++ B = A ++ newlyVisible _ _ ++ B by simpa using sp))
    dsimp only at *
    rw [←empty] at ch ⊢
    simp only [liveCount,deadCount,List.filter_nil,List.length_nil,Nat.cast_zero,mul_zero,add_zero] at ch
    have paid : leafCredit live (A++B) + 2 ≤ leafCredit live (A++p::B) := by
      cases status : live p <;> simp [leafCredit,liveCount,deadCount,status] <;> omega
    simp only [RawCharge,TraversalState.energy,Node.credit,liveCount,deadCount,List.filter_nil,
      List.length_nil,Nat.cast_zero,mul_zero,add_zero]
    change levelCredit live (A++B).toFinset + 4 = levelCredit live (A++p::B).toFinset at ch
    omega
  induction h with
  | zero =>
    rintro ⟨tree,time,units⟩ valid height p hit
    cases tree with
    | leaf L =>
      change p ∈ UpperChain L.toFinset at hit
      rw [←valid] at hit
      obtain ⟨A,B,rfl⟩ := List.append_of_mem hit
      obtain ⟨vc,del,run⟩ := leaf_total ops live (fun _ _ _ _ => False) A B p time units valid
      exact ⟨⟨.leaf (A++B),time,units⟩,vc,le_refl _,le_refl _,leaf_bound A B p valid time units,run,del⟩
    | fork l r m loc => simp [Node.height] at height
  | succ h ih =>
    rintro ⟨tree,time,units⟩ valid height p hit
    cases tree with
    | leaf L =>
      change p ∈ UpperChain L.toFinset at hit
      rw [←valid] at hit
      obtain ⟨A,B,rfl⟩ := List.append_of_mem hit
      obtain ⟨vc,del,run⟩ := leaf_total ops live (physicalRun ops live h) A B p time units valid
      exact ⟨⟨.leaf (A++B),time,units⟩,vc,Nat.zero_le _,le_refl _,leaf_bound A B p valid time units,run,del⟩
    | fork l r m loc =>
      change p ∈ UpperChain (l.store ∪ r.store) at hit
      rcases mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hit)) with left | right
      · exact up_total hs ih false l r m loc time units valid height p hit left
      · exact up_total hs ih true r l m loc time units valid height p (by rwa [union_comm]) right

/-- The root deletion flushes the raw output before publishing it. This pays
all merger input/output units, including every nested tombstone deletion,
from the physical tree's change in credit. No balance assumption on its
height is used. The operation here precedes extractor relocation. -/
theorem clean_root {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C)
    (live : Point → Bool) (s : TraversalState σ) (ok : s.tree.Valid rep)
    (p : Point) (hit : p ∈ UpperChain s.store) :
    let step := physicalRun ops live s.tree.height
    ∃ t u raw L v d g, step s p t raw ∧ CleanRun step live t raw [] u L.reverse v d g ∧
      u.tree.Valid rep ∧ Removal live s.store u.store p ∧ L = newlyVisible s.store u.store ∧
      (∀ q ∈ L, live q = true) ∧ s.Budget φ C u ∧
      u.energy live + L.length + 5 ≤ s.energy live := by
  let step := physicalRun ops live s.tree.height
  obtain ⟨t,u,raw,L,v,d,g,sub,flush,vu,_,bound,delta,rem,repL⟩ :=
    clean_child (physicalRun_total hs live s.tree.height) s ok le_rfl p hit
  have hall := flush.live_output (by simp)
  exact ⟨t,u,raw,L,v,d,g,sub,flush,vu,rem,repL,by simpa using hall,bound,delta⟩

end DCH.JoinDelete
