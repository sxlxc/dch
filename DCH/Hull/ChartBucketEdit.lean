module

public import DCH.Hull.ChartBucketIndex
import Mathlib.Tactic

/-! A single registered line can be attached to or removed from a resident.
Both executions update the registry and the same mutable trees that the
next query reads. Their work includes the trigger deletion's rebuild. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.BucketMemory (contents Distinct Valid)
open IntervalTree.BucketMemory.Native
open scoped Classical

variable {c : Config} {h k : Rows 6} {m b : Fleet} {epoch : Epoch} {db : DB} {i u : ℕ}

def placed (c : Config) (epoch : Epoch) (i u : ℕ) : Epoch :=
  {epoch with db := (BucketMemory.place baseHeap.toVerticalHeap c.point epoch.db i (some u)).ret}

def removed (c : Config) (epoch : Epoch) (i : ℕ) : Epoch :=
  {epoch with db := (BucketMemory.erase baseHeap.toVerticalHeap c.point epoch.db i).ret}

def count (epoch : Epoch) (u : ℕ) := (contents epoch.db u).card

def fee (erase : Bool) (n : ℕ) :=
  SecondaryHeader.epochPrice erase n + if erase then 198 else 183

def extra (n : ℕ) := 7+6*n

/-- Observable postcondition of a physical edit. The returned state is
ready for the next edit and has a query index by `At.layer`. -/
structure Executed {R} (c : Config) (s t : Store R 6) (m b : Fleet)
    (P : Routine R 6) (epoch : Epoch) (work peak charge growth : ℕ) : Prop where
  run : P.Runs s t work peak
  transition : c.step s.heap t.heap m b epoch.db
  ready : At c t.heap b epoch
  space : c.space t.heap b ≤ c.space s.heap m + growth
  paid : work+c.assets b ≤ c.assets m+charge

theorem At.count_le (before : At c h m epoch) (active : c.active u) :
    count epoch u ≤ c.exponent^4 :=
  (before.valid.2.1 u).2.1.le.trans ((epoch.db.heaps u).epoch.subset.trans (before.bound u active))

theorem At.place_ready (before : At c h m epoch) (step : c.step h k m b (placed c epoch i u).db)
    (active : c.active u) (fresh : epoch.db.links.actual.owner i=none) (unique : UniqueAt c.point epoch.db i)
    (room : (epoch.db.heaps u).epoch.history+1≤c.exponent^4) :
    At c k b (placed c epoch i u) ∧ c.space k b ≤ c.space h m+7 := by
  have facts := BucketMemory.place_ok _ _ _ before.valid _ fresh (some u)
  have owner : (placed c epoch i u).db.links.actual.owner =
      Function.update epoch.db.links.actual.owner i (some u) := facts.2.2.1
  have registered : Registry.Native.Room c.registry (some u) := by
    intro j eq; cases eq; exact active
  have cap := place_capacity before.aligned before.valid fresh registered step
  refine ⟨before.after step facts.1 ?_ ?_,?_⟩
  · intro x y hx hy eq
    change (placed c epoch i u).db.links.actual.owner x≠none at hx
    change (placed c epoch i u).db.links.actual.owner y≠none at hy
    rw [owner] at hx hy
    by_cases a : x=i
    · subst x
      by_cases d : y=i
      · exact d.symm
      · rw [Function.update_of_ne d] at hy
        exact (unique y hy eq.symm).symm
    rw [Function.update_of_ne a] at hx
    by_cases d : y=i
    · subst y;exact unique x hx eq
    rw [Function.update_of_ne d] at hy
    exact before.distinct x y hx hy eq
  · intro j hj
    by_cases d : j=u
    · subst j
      have put := put_epoch (before.valid.2.1 u) (c.point i) (absent before.valid fresh unique u)
      simp only [BucketMemory.place,Function.update_self,put]
      exact room
    · simpa only [placed,BucketMemory.place,Function.update_of_ne d] using before.bound j hj
  · unfold Config.space
    rw [step.overhead_eq]
    exact (Nat.add_le_add_left cap _).trans_eq (Nat.add_assoc ..).symm

theorem removed_history (c : Config) (epoch : Epoch) (i j : ℕ) :
    ((removed c epoch i).db.heaps j).epoch.history ≤ (epoch.db.heaps j).epoch.history := by
  cases own : epoch.db.links.actual.owner i with
  | none => simp [removed,BucketMemory.erase,own]
  | some r =>
    by_cases d : j=r
    · subst j
      simp only [removed,BucketMemory.erase,own,Function.update_self,erase_epoch]
      have le := (epoch.db.heaps r).epoch.subset
      unfold Rebuild.Epoch.delete
      dsimp only
      split <;> dsimp only <;> omega
    · simp [removed,BucketMemory.erase,own,d]

theorem At.remove_ready (before : At c h m epoch) (step : c.step h k m b (removed c epoch i).db) :
    At c k b (removed c epoch i) ∧ c.space k b ≤ c.space h m := by
  have facts := BucketMemory.erase_ok _ _ _ before.valid before.distinct i
  refine ⟨before.after step facts.1 facts.2.1
    (fun j hj => (removed_history c epoch i j).trans (before.bound j hj)),?_⟩
  have fields : (removed c epoch i).db.links.actual.owner =
      Function.update epoch.db.links.actual.owner i none := facts.2.2.2.1
  have sub (j) : contents (removed c epoch i).db j ⊆ contents epoch.db j := by
    intro p mem
    obtain ⟨x,owner,coord⟩ := (facts.1.2.2 p j).mp mem
    change (removed c epoch i).db.links.actual.owner x=some j at owner
    rw [fields] at owner
    by_cases eq : x=i
    · simp [eq] at owner
    rw [Function.update_of_ne eq] at owner
    exact (before.valid.2.2 p j).mpr ⟨x,owner,coord⟩
  unfold Config.space
  rw [step.overhead_eq]
  exact Nat.add_le_add_left (Transition.population_le before.aligned step (fun j => Finset.card_le_card (sub j))) _

/-- The line and the chosen resident are passed by descriptor pointers.
No lookup of the line's coordinates or update of its owner is free. -/
theorem place (s : Mem) (before : At c s.heap m epoch) (line : c.line i) (active : c.active u)
    (fresh : epoch.db.links.actual.owner i=none) (unique : UniqueAt c.point epoch.db i)
    (room : (epoch.db.heaps u).epoch.history+1≤c.exponent^4)
    (ptr : s.reg 0=.ptr (c.registry.nodes.address (.line i)))
    (target : s.reg 1=.ptr (c.registry.nodes.address (.head u))) :
    ∃t b k,Executed c s t m b (route false) (placed c epoch i u) k (s.size+extra (count epoch u))
      (fee false (count epoch u)) 7 := by
  have allowed : Registry.Native.Room c.registry (some u) := by intro j eq;cases eq;exact active
  obtain ⟨t,b,k,run,step,paid⟩ :=
    place_runs s before.joint before.aligned before.valid line (some u) allowed fresh unique ptr target
  obtain ⟨ready,growth⟩ := before.place_ready step active fresh unique room
  simp only [roomPeak,roomCost,Option.elim,before.points active] at run paid
  exact ⟨t,b,k,run,step,ready,growth,paid.trans_eq (Nat.add_assoc ..)⟩

/-- Erase follows the physical owner link. It need not be the canonical
owner after an earlier split. -/
theorem remove (s : Mem) (before : At c s.heap m epoch) (line : c.line i)
    (own : epoch.db.links.actual.owner i=some u)
    (ptr : s.reg 0=.ptr (c.registry.nodes.address (.line i))) :
    ∃t b k,Executed c s t m b (lookupRoute .actual true) (removed c epoch i) k (s.size+extra (count epoch u))
      (fee true (count epoch u)) 0 := by
  have active : c.active u := before.joint.registry.room .actual i u own
  obtain ⟨t,b,k,run,step,paid⟩ := erase_runs s before.joint before.aligned before.valid line ptr
  obtain ⟨ready,growth⟩ := before.remove_ready step
  simp only [own,roomPeak,roomCost,Option.elim,before.points active] at run paid
  exact ⟨t,b,k,run,step,ready,growth,paid.trans_eq (Nat.add_assoc ..)⟩

end DCH.Primal.Physical.ChartIndex.Buckets
