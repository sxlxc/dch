module

public import DCH.Hull.ChartEpochTicketArenaList
import Mathlib.Tactic

/-! One sweep deletes exactly the current chart and preserves an arbitrary interleaved frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
open PointerMachine HeapFrame Protection
open scoped Classical

variable {R F : ℕ} {s t : Host R F} {frame : Rows (F+2)} {k p : ℕ}

theorem Listed.put (prior : Listed s frame) (i : Fin R) (x : Word) (safe : Avoid frame.keys x) :
    Listed (s.put (Arena.port i) x) frame := by
  have split (a : Fin 4) : Fin.natAdd R a≠Arena.port i := by
    intro eq
    have := congrArg Fin.val eq
    simp only [Fin.val_natAdd,Arena.port,Fin.val_castAdd] at this
    omega
  have port : logical (s.put (Arena.port i) x)=(logical s).put i x := by
    simp only [logical,Store.put]
    congr 1
    funext j
    by_cases h : j=i
    · subst j;simp
    simp [h,Arena.port]
  obtain ⟨xs,managed,part,first⟩ := prior.records
  refine ⟨?_,prior.read,(Function.update_of_ne (split 3) ..).trans prior.nil_,
    xs,managed,part,(Function.update_of_ne (split 0) ..).trans first⟩
  rw [port]
  exact (prior.guarded.put safe).1

theorem Listed.card (old : Listed s frame) : frame.keys.card≤s.size := by
  rw [←logical_size];exact Finset.card_le_card old.guarded.live

theorem Listed.subset (old : Listed s frame) : frame.keys⊆s.heap.keys := by
  simpa only [logical,Arena.project_keys] using old.guarded.live

theorem Listed.restored (old : Listed s frame) {xs : List ℕ}
    (part : xs.toFinset=s.heap.keys \ frame.keys) : Arena.clearedRows s.heap xs=frame := by
  apply Finmap.ext_lookup
  intro i
  have hi : i∈xs ↔ i∈s.heap ∧ i∉frame := by
    rw [←List.mem_toFinset,part,Finset.mem_sdiff,Finmap.mem_keys,Finmap.mem_keys]
  rw [Arena.clearedRows_lookup]
  by_cases held : i∈frame
  · rw [ite_eq_right (show i∉xs by simp [hi,held]),old.read i held]
  rw [Finmap.lookup_eq_none.mpr held]
  by_cases live : i∈s.heap
  · rw [ite_eq_left (hi.mpr ⟨live,held⟩)]
  rw [ite_eq_right (show i∉xs by simp [hi,live]),Finmap.lookup_eq_none.mpr live]

theorem Listed.dispose (old : Listed s frame) :
    ∃t,(Arena.sweep R F).Runs s t (payment s frame+1) s.size ∧
      t.heap=frame ∧ t.reg (Arena.head R)=.nil ∧ t.reg (Arena.null R)=.nil ∧
      (logical t).reg=(logical s).reg := by
  obtain ⟨xs,managed,part,first⟩ := old.records
  obtain ⟨t,run,out,zero,null_,ports⟩ := managed.sweep first old.nil_
  have len : xs.length=s.size-frame.keys.card := by
    rw [←List.toFinset_card_of_nodup managed.nodup,part,Finset.card_sdiff_of_subset old.subset]
    rfl
  rw [len] at run
  exact ⟨t,run,out.trans (old.restored part),zero,null_,funext ports⟩

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
