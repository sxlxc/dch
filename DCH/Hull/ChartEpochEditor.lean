module

public import DCH.Hull.ChartEpochSimulation
import Mathlib.Tactic

/-! Combine a heap's functional potential with its physical overhead
credit. The two counter routines supply the live and historical sizes
to the global rebuilding controller. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Cslib.Algorithms.Lean
open scoped Classical

variable {K : ℕ} {H : Type} {hp : Parametric.Heap H logBudget} {X : Index hp}
namespace Simulation

variable (sim : Simulation X K)

def state (B : Finset Point) (n cr : ℕ) (m : Store (K+2) 6) : Prop :=
  Counted m.extra B.card n ∧ ∃ a extra, hp.rep a B n ∧
    Linked X sim.program a B n extra m.base ∧ cr=extra+sim.program.multiplier*hp.potential a

theorem empty_rep : sim.state ∅ 0 0 ⟨fun _ => .nil,∅⟩ := by
  have empty : Arena.project (F:=4) ∅ = ∅ := by
    apply Finmap.ext_lookup
    intro i
    simp
  refine ⟨.inl ⟨Finset.card_empty,rfl,rfl,rfl⟩,hp.empty,0,hp.empty_rep,
    ⟨sim.updates.initial,?_,?_⟩,by rw [hp.empty_credit,Nat.mul_zero]⟩
  · change Closed (Arena.project ∅) .nil
    rw [empty]
    exact Closed.empty
  · change X.At (Arena.project ∅) .nil hp.empty ∅
    rw [empty]
    exact sim.empty

def editor : Editor X (K+2) where
  root := Fin.castAdd 2 sim.program.root
  add := adding sim.program.add
  erase := removing sim.program.erase
  state := sim.state
  C := sim.program.rate hp
  empty := sim.empty_rep
  size := by
    rintro B n cr m ⟨_,a,extra,rep,linked,_⟩
    exact (sim.updates.size rep linked).trans (sim.program.peak_bound rep)
  query := by
    rintro B n cr m ⟨_,a,extra,rep,linked,_⟩
    exact ⟨a,rep,linked.closed,linked.index⟩
  insert := by
    rintro B n cr s owned frame union dis ⟨old,a,extra,rep,linked,rfl⟩ p fresh arg
    obtain ⟨valid,charge⟩ := hp.insert_ok rep p fresh
    have bound := charge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Rebuild.logBudget_twice (n:=n) (m:=n+1) (by omega))) _)
    obtain ⟨t,after,extra',work,run,heap,away,ready,cost,_⟩ :=
      sim.updates.insert (narrow s) union dis rep linked p fresh (narrow_argument arg)
    obtain ⟨u,called,same,kept,count⟩ := adding_runs (s:=s) (b:=B.card) (n:=n) old run
    refine ⟨u,after,extra'+sim.program.multiplier*hp.potential (hp.insert a p).ret,
      work+10,called.mono le_rfl (Nat.add_le_add_right (sim.program.peak_bound rep) _),
      same.trans heap,away,?_,sim.program.charge cost bound le_rfl⟩
    refine ⟨?_,_,_,valid,?_,rfl⟩
    · rw [Finset.card_insert_of_notMem fresh]
      exact count
    · change Linked X sim.program _ _ _ _ ⟨retained (K:=K) (L:=2) u,after⟩
      rw [kept]
      exact ready
  remove := by
    rintro B n cr s owned frame union dis ⟨old,a,extra,rep,linked,rfl⟩ p live arg
    obtain ⟨valid,charge⟩ := hp.delete_ok rep p live
    obtain ⟨t,after,extra',work,run,heap,away,ready,cost,free⟩ :=
      sim.updates.remove (narrow s) union dis rep linked p live (narrow_argument arg)
    rw [←Finset.card_erase_add_one live] at old
    obtain ⟨u,called,same,kept,count,left,right,retire⟩ :=
      removing_runs (s:=s) (b:=(B.erase p).card) (n:=n) old run
    refine ⟨u,after,extra'+sim.program.multiplier*hp.potential (hp.delete a p).ret,
      work+9,called.mono le_rfl (Nat.add_le_add_right (sim.program.peak_bound rep) _),
      same.trans heap,away,⟨count,_,_,valid,?_,rfl⟩,sim.program.charge cost charge (by decide),
      left,right,fun trigger => retire _ _ (free trigger)⟩
    change Linked X sim.program _ _ _ _ ⟨retained (K:=K) (L:=2) u,after⟩
    rw [kept]
    exact ready

end Simulation
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
