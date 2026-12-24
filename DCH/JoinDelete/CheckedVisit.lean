module

public import DCH.JoinDelete.CheckedRecreate
import Mathlib.Tactic

/-! Bottom-up replacement at one Join–Delete node. The child returns only
after its own extractors are settled. A merger's raw report can still
contain tombstones and is flushed at the current node. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

def sideStep {σ} (d : Bool) (left right : PhysicalStep σ) := if d then right else left

inductive PathRun {σ} (ops : Operations σ) (left right : PhysicalStep σ) : PhysicalStep σ
  | leaf (A B : List Point) (p : Point) (time units : ℕ) :
      PathRun ops left right ⟨.leaf (A++p::B),time,units⟩ p ⟨.leaf (A++B),time,units+1⟩ []
  | up {d c sibling m loc p time units t L}
      (child : sideStep d left right ⟨c,time,units⟩ p t L)
      {ans : CallResult σ} (replace : ops.replace m d (loc.locate p) L ans)
      {report : List Point} (readout : ans.output.map (ops.read ans.state) = report.map some)
      (loc' : LocatorTable) :
      PathRun ops left right ⟨forkAt d c sibling m loc,time,units⟩ p
        ⟨forkAt d t.tree sibling ans.state loc',t.mergerTime + ans.time,
          t.mergerUnits + (1 + L.length + ans.output.length)⟩ report

structure RawFinished {σ} (f : Form) (rep : σ → Inputs → LocatorTable → Prop)
    (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) (s : TraversalState σ)
    (p : Point) (t : TraversalState σ) (L : List Point) : Prop where
  valid : t.tree.Valid rep
  fits : f.Fits false t.tree
  shrink : Removal live s.store t.store p
  report : L = newlyVisible s.store t.store
  budget : s.Budget φ C t
  energy : t.fullEnergy live + liveCount live L + removalUnits f ≤
    s.fullEnergy live + removalUnits f * deadCount live L

def RawTotal {σ} (step : PhysicalStep σ) (f : Form) (rep : σ → Inputs → LocatorTable → Prop)
    (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) : Prop :=
  ∀ s, s.tree.Valid rep → f.Fits false s.tree → ∀ p ∈ UpperChain s.store,
    ∃ t L, step s p t L ∧ RawFinished f rep φ C live s p t L

theorem raw_leaf {σ} (ops : Operations σ) (left right : PhysicalStep σ) (rep φ C live) :
    RawTotal (PathRun ops left right) .leaf rep φ C live := by
  rintro ⟨tree,time,units⟩ valid fit p hit
  cases tree with
  | fork => contradiction
  | leaf L =>
    change p ∈ UpperChain L.toFinset at hit
    rw [←valid] at hit
    obtain ⟨A,B,rfl⟩ := List.append_of_mem hit
    let S := (A++p::B).toFinset
    let T := (A++B).toFinset
    have ordered := upperChain_increasing S
    rw [←valid] at ordered
    obtain ⟨_,o,cross⟩ := List.pairwise_append.mp ordered
    have absent : p ∉ T := by
      intro hm
      rcases List.mem_append.mp (List.mem_toFinset.mp hm) with h | h
      · exact (cross p h p (by simp)).false
      · exact ((List.pairwise_cons.mp o).1 p h).false
    have del : Removal live S T p := by
      refine ⟨?_,absent,?_⟩ <;> dsimp [S,T] <;> intro q <;> simp <;> tauto
    have empty : newlyVisible S T = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      have mem := upperVertices_subset _ (mem_upperChain.mp hq)
      have old : q ∈ UpperChain S := valid ▸ List.mem_toFinset.mp (del.subset mem)
      simp [old]
    have eq := del.splice valid.symm
    rw [empty,List.append_nil] at eq
    have hp : p ∈ UpperChain S := by rw [←valid]; simp
    have delta := levelCredit_remove del hp
    dsimp only at delta
    rw [empty] at delta
    simp only [liveCount,deadCount,List.filter_nil,List.length_nil,Nat.cast_zero,mul_zero,add_zero] at delta
    have leaf : leafCredit live (A++B) + 2 ≤ leafCredit live (A++p::B) := by
      cases h : live p <;> simp [leafCredit,liveCount,deadCount,h] <;> omega
    refine ⟨_,[],.leaf A B p time units,⟨eq.symm,True.intro,del,empty.symm,?_,?_⟩⟩
    · simp [TraversalState.Budget, Node.potential, Nat.mul_add]
    · simp only [TraversalState.fullEnergy,Node.totalCredit,Node.internalCredit,Node.credit,
        removalUnits,Form.proper,Bool.false_eq_true,ite_false,mul_zero,add_zero,
        liveCount,deadCount,List.filter_nil,List.length_nil,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
      dsimp only [S,T] at delta
      omega

theorem raw_parent_side {σ ops rep φ C live left right l r} (hs : Spec (σ := σ) ops rep φ C)
    (d check : Bool) (ih : Finishes (sideStep d left right) (Form.side d l r) rep φ C live)
    (c sibling : Node σ) (m loc time units)
    (valid : (forkAt d c sibling m loc).Valid rep)
    (fit : (Form.branch check l r).Fits false (forkAt d c sibling m loc))
    (p : Point) (hit : p ∈ UpperChain (c.store ∪ sibling.store)) (hc : p ∈ c.store) :
    let s : TraversalState σ := ⟨forkAt d c sibling m loc,time,units⟩
    ∃ t L, PathRun ops left right s p t L ∧ RawFinished (.branch check l r) rep φ C live s p t L := by
  obtain ⟨vc,vr,dis,rp⟩ := (forkAt_valid ..).mp valid
  have hitC := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child subset_union_left hc (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  obtain ⟨u,L,child,res⟩ := ih ⟨c,time,units⟩ vc (Form.child_fits fit) p hitC
  have del : Removal live c.store u.store p := res.clean.removal
  obtain ⟨legal,eqJ⟩ := del.legal_call d hit hc
  have eqL : L = newlyVisible c.store u.store := res.report
  rw [←eqL] at legal eqJ
  obtain ⟨ans,call⟩ := hs.replace_total _ _ _ rp _ _ _ legal
  obtain ⟨loc',rep',hout,_,cost,_⟩ := hs.replace_correct _ _ _ rp _ _ _ legal _ call
  change (inputsAt d c.store sibling.store).replace d p L = inputsAt d u.store sibling.store at eqJ
  rw [eqJ] at rep' hout
  let report := newlyVisible (c.store ∪ sibling.store) (u.store ∪ sibling.store)
  have report_eq : (inputsAt d c.store sibling.store).report (inputsAt d u.store sibling.store) = report := by
    unfold Inputs.report report newlyVisible
    rw [inputsAt_visible,inputsAt_visible]
  have out : ans.output = report.map loc'.locate := by rw [←report_eq]; exact hout
  have readout : ans.output.map (ops.read ans.state) = report.map some := by
    rw [out,List.map_map]
    refine List.map_congr_left fun q hq => ?_
    apply (hs.locators _ _ _ rep').2
    rw [inputsAt_visible]
    exact (List.mem_filter.mp hq).1
  let z : TraversalState σ := ⟨forkAt d u.tree sibling ans.state loc',u.mergerTime + ans.time,
    u.mergerUnits + (1 + L.length + ans.output.length)⟩
  have validZ : z.tree.Valid rep := (forkAt_valid ..).mpr ⟨res.valid,vr,dis.mono_left del.subset,rep'⟩
  have fitZ := Form.after_side fit res.fits del.subset (n := ans.state) (addr := loc')
  have change := del.union (disjoint_left.mp dis hc)
  have delta := levelCredit_remove change hit
  have budget := res.budget
  have energy := res.energy
  have k := removalUnits_ge (Form.side d l r)
  have part := count_partition live report
  have lenOut : ans.output.length = report.length := by simp [out]
  refine ⟨z,report,.up child call readout loc',validZ,fitZ,?_,?_,?_,?_⟩
  · simpa [TraversalState.store,z] using change
  · simp [TraversalState.store,z,report]
  · simp only [TraversalState.Budget,z,forkAt_potential,Nat.mul_add] at *
    omega
  · simp only [TraversalState.fullEnergy,z,forkAt_totalCredit,Nat.cast_add,Nat.cast_one,lenOut] at *
    change levelCredit live (u.tree.store ∪ sibling.store) + 4*liveCount live report + 4 =
      levelCredit live (c.store ∪ sibling.store) + 4*deadCount live report at delta
    change _ + liveCount live report + 17 ≤ _ + 17*deadCount live report
    have pos : 0 ≤ liveCount live report := Int.natCast_nonneg _
    omega

theorem raw_parent {σ ops rep φ C live left right l r} (hs : Spec (σ := σ) ops rep φ C)
    (check : Bool) (il : Finishes left l rep φ C live) (ir : Finishes right r rep φ C live) :
    RawTotal (PathRun ops left right) (.branch check l r) rep φ C live := by
  rintro ⟨tree,time,units⟩ valid fit p hit
  cases tree with
  | leaf => contradiction
  | fork a b m loc =>
    change p ∈ UpperChain (a.store ∪ b.store) at hit
    rcases mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hit)) with h | h
    · exact raw_parent_side hs false check il a b m loc time units valid fit p hit h
    · exact raw_parent_side hs true check ir b a m loc time units valid fit p (by rwa [union_comm]) h

end DCH.JoinDelete
