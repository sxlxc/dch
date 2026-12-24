module

public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! Track all allocations and retirements of an epoch together, across registry, archive and secondary arenas. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
open PointerMachine HeapFrame Protection
open scoped Classical

abbrev Host (R : ℕ) (F : ℕ := 6) := Arena.Mem R F
abbrev Routine8 (R : ℕ) := Routine (R+4) 8

variable {R F : ℕ} {s t : Host R F} {frame : Rows (F+2)} {k p : ℕ}

/-- Project away the doubly linked arena list. -/
def logical (s : Host R F) : Store R F := ⟨fun i => s.reg (Arena.port i),Arena.project s.heap⟩

@[simp] theorem logical_size (s : Host R F) : (logical s).size=s.size := by
  simp [logical,Store.size]

def payment (s : Host R F) (frame : Rows (F+2)) := 4*(s.size-frame.keys.card)

structure Listed (s : Host R F) (frame : Rows (F+2)) : Prop where
  guarded : Guard frame.keys (logical s)
  read : ∀i∈frame,s.heap.lookup i=frame.lookup i
  nil_ : s.reg (Arena.null R)=.nil
  records : ∃xs,Arena.Managed s.heap xs ∧ xs.toFinset=s.heap.keys \ frame.keys ∧
    s.reg (Arena.head R)=Arena.front xs .nil

theorem Listed.initial (s : Host R F) (head : s.reg (Arena.head R)=.nil)
    (clear : s.reg (Arena.null R)=.nil) (plain : Values s.heap.keys (logical s).reg) :
    Listed s s.heap := by
  refine ⟨⟨by simp [logical],plain,?_⟩,fun _ _ => rfl,clear,[],⟨by simp,by simp,trivial⟩,by simp,head⟩
  intro i row off rd
  have hit : i∈(logical s).heap.keys := Finmap.mem_of_lookup_eq_some rd
  simp [logical,off] at hit

theorem Listed.edit {v : Store R F} {P : Routine R F}
    (old : Listed s frame) (go : P.Runs (logical s) v k p) :
    ∃t,(Arena.program P).Runs s t (18*k) p ∧ logical t=v ∧ Listed t frame := by
  obtain ⟨xs,managed,part,first⟩ := old.records
  have tracked := managed.view part first old.nil_
  obtain ⟨t,g,ys,view,guarded,_,_,run,kept⟩ :=
    Arena.runs P go tracked old.guarded (Finset.Subset.refl _)
  have projection : logical t=v := by
    cases v with
    | mk reg heap =>
      unfold logical
      congr 1
      · exact funext view.ports
      simp [view.heap]
  refine ⟨t,run,projection,⟨projection.symm ▸ guarded,?_,view.zero,
    ys,view.managed,?_,view.first⟩⟩
  · intro i hi
    exact (kept i (Finmap.mem_keys.mpr hi)).trans (old.read _ hi)
  rw [view.heap,RecordFields.keys]
  exact view.region.keys

theorem Listed.cost (old : Listed s frame) (h : t.size≤s.size+k) :
    18*k+payment t frame≤payment s frame+22*k := by
  have sub := Finset.card_le_card old.guarded.live
  change frame.keys.card≤(logical s).size at sub
  rw [logical_size] at sub
  unfold payment
  omega

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
