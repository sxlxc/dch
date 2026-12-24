module

public import DCH.JoinDelete.Maintained
import Mathlib.Tactic

/-! The extractor's batch of physical removals. Each removal runs its own
descendant extractor checks before returning and preserves the fixed tree shape. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

structure Finished {σ} (f : Form) (rep : σ → Inputs → LocatorTable → Prop)
    (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) (s : TraversalState σ)
    (p : Point) (t : TraversalState σ) (L : List Point) : Prop where
  valid : t.tree.Valid rep
  fits : f.Fits true t.tree
  clean : CleanRemoval live s.store t.store p
  report : L = newlyVisible s.store t.store
  budget : s.Budget φ C t
  energy : t.fullEnergy live + L.length + removalUnits f ≤ s.fullEnergy live

/-- This contract applies to a subtree while its root extractor is settled. -/
def Finishes {σ} (step : PhysicalStep σ) (f : Form) (rep : σ → Inputs → LocatorTable → Prop)
    (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) : Prop :=
  ∀ s, s.tree.Valid rep → f.Fits true s.tree → ∀ p ∈ UpperChain s.store,
    ∃ t L, step s p t L ∧ Finished f rep φ C live s p t L

inductive MoveRun {σ} (step : PhysicalStep σ) : TraversalState σ → List Point → TraversalState σ → Prop
  | nil : MoveRun step s [] s
  | cons (remove : step s p t L) (rest : MoveRun step t ps u) : MoveRun step s (p::ps) u

theorem newlyVisible_length (A B : Finset Point) :
    (newlyVisible A B).length = (vertexFinset B \ vertexFinset A).card := by
  have nd : (newlyVisible A B).Nodup :=
    ((upperChain_increasing B).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
  have eq : (newlyVisible A B).toFinset = vertexFinset B \ vertexFinset A := by ext q; simp [newlyVisible]
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg card eq)

theorem newlyVisible_triangle (A B C : Finset Point) :
    (newlyVisible A C).length ≤ (newlyVisible A B).length + (newlyVisible B C).length := by
  simp only [newlyVisible_length]
  apply le_trans (card_le_card ?_) (card_union_le ..)
  intro q; simp; tauto

theorem MoveRun.mapStep {step next : PhysicalStep σ} {s P t} (walk : MoveRun step s P t)
    (each : ∀ a p b L,step a p b L → next a p b L) : MoveRun next s P t := by
  induction walk with
  | nil => exact .nil
  | cons first _ ih => exact .cons (each _ _ _ _ first) ih

/-- Aggregate charges and geometric effects of a particular execution of
the move batch. The physical child certifies each of its removals. -/
structure BatchBound {σ} (f : Form) (rep : σ→Inputs→LocatorTable→Prop) (φ : σ→ℕ) (C : ℕ)
    (live : Point→Bool) (s : TraversalState σ) (P : List Point) (t : TraversalState σ) : Prop where
  valid : t.tree.Valid rep
  fits : f.Fits true t.tree
  budget : s.Budget φ C t
  sub : t.store⊆s.store
  excludes : Disjoint t.store P.toFinset
  keep : ∀ q∈s.store,q∉P → (live q=true ∨ q∈vertexFinset s.store) → q∈t.store
  energy : t.fullEnergy live+(newlyVisible s.store t.store).length+removalUnits f*P.length≤s.fullEnergy live

theorem MoveRun.charges {step : PhysicalStep σ} {f rep φ C live s P t} (walk : MoveRun step s P t)
    (each : ∀ a p b L,step a p b L → Finished f rep φ C live a p b L)
    (valid : s.tree.Valid rep) (shape : f.Fits true s.tree) : BatchBound f rep φ C live s P t := by
  induction walk with
  | nil => exact ⟨valid,shape,le_rfl,Subset.rfl,by simp,fun _ h _ _ => h,by simp [newlyVisible]⟩
  | @cons s p u out ps z first _ ih =>
    have res := each _ _ _ _ first
    have tail := ih res.valid res.fits
    have del := res.clean.removal
    have survived (q : Point) (hv : q∈vertexFinset s.store) (ne : q≠p) : q∈vertexFinset u.store :=
      visible_in_child del.subset (del.preserve q (upperVertices_subset _ (mem_vertexFinset.mp hv)) ne (.inr hv)) hv
    refine ⟨tail.valid,tail.fits,res.budget.trans tail.budget,tail.sub.trans del.subset,?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro q hq hm
      rcases List.mem_cons.mp (List.mem_toFinset.mp hm) with rfl|hin
      · exact del.absent (tail.sub hq)
      · exact disjoint_left.mp tail.excludes hq (List.mem_toFinset.mpr hin)
    · intro q hq hn hor
      have ne : q≠p := fun e => hn (by simp [e])
      exact tail.keep q (del.preserve q hq ne hor) (fun h => hn (by simp [h])) (hor.imp_right fun h => survived q h ne)
    · have tri := newlyVisible_triangle s.store u.store z.store
      have paid := res.energy
      have sum := tail.energy
      rw [res.report] at paid
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      omega

theorem move_checked {σ step f rep φ C live} (ih : Finishes (σ := σ) step f rep φ C live)
    (s : TraversalState σ) (valid : s.tree.Valid rep) (shape : f.Fits true s.tree)
    (P : List Point) (nd : P.Nodup) (vis : ∀ q ∈ P, q ∈ vertexFinset s.store) :
    ∃ t, MoveRun step s P t ∧ t.tree.Valid rep ∧ f.Fits true t.tree ∧ s.Budget φ C t ∧
      t.store ⊆ s.store ∧ Disjoint t.store P.toFinset ∧
      (∀ q ∈ s.store, q ∉ P → (live q = true ∨ q ∈ vertexFinset s.store) → q ∈ t.store) ∧
      t.fullEnergy live + (newlyVisible s.store t.store).length + removalUnits f * P.length ≤ s.fullEnergy live := by
  let certified : PhysicalStep σ := fun a p b L => step a p b L ∧ Finished f rep φ C live a p b L
  have walk : ∃ t,MoveRun certified s P t := by
    induction P generalizing s with
    | nil => exact ⟨s,.nil⟩
    | cons p ps ihP =>
      obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨u,out,one,res⟩ := ih s valid shape p (mem_upperChain.mpr (mem_vertexFinset.mp (vis p (by simp))))
      have del := res.clean.removal
      obtain ⟨z,rest⟩ := ihP u res.valid res.fits nd' (fun q h => by
        have before := vis q (.tail _ h)
        exact visible_in_child del.subset (del.preserve q (upperVertices_subset _ (mem_vertexFinset.mp before))
          (fun eq => notin (eq ▸ h)) (.inr before)) before)
      exact ⟨z,.cons ⟨one,res⟩ rest⟩
  obtain ⟨t,run⟩ := walk
  obtain ⟨ok,fits,budget,sub,absent,keep,energy⟩ := run.charges (fun _ _ _ _ v => v.2) valid shape
  exact ⟨t,run.mapStep (fun _ _ _ _ v => v.1),ok,fits,budget,sub,absent,keep,energy⟩

end DCH.JoinDelete
