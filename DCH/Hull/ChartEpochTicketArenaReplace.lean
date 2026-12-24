module

public import DCH.Hull.ChartEpochTicketArenaDispose
import Mathlib.Tactic

/-! Reclaim an older chart after its successor has been built in the same heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
open PointerMachine HeapFrame Protection
open scoped Classical

variable {R F : ℕ} {s t : Host R F} {frame : Rows (F+2)} {k p : ℕ}


variable {base : Host R F} {xs : List ℕ}

theorem copied {h k : Rows (F+2)} (old : Arena.Managed (F:=F) h xs)
    (same : ∀i∈xs,k.lookup i=h.lookup i) : Arena.Managed (F:=F) k xs := by
  refine ⟨old.nodup,?_,old.thread.mono ?_⟩
  · intro i hi
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (old.live hi)
    exact Finmap.mem_of_lookup_eq_some ((same i (List.mem_toFinset.mp hi)).trans rd)
  · intro i hi
    rw [Arena.metadata,Arena.metadata,same i hi]

structure Reclaimed (base s t : Host R F) (frame : Rows (F+2)) : Prop where
  registers : (logical t).reg=(logical s).reg
  outside : ∀i∉base.heap.keys,t.heap.lookup i=s.heap.lookup i
  inside : ∀i∈base.heap.keys,t.heap.lookup i=frame.lookup i

theorem reclaimed (old : Listed base frame) (new_ : Listed s base.heap)
    (part : xs.toFinset=base.heap.keys \ frame.keys)
    (heap : t.heap=Arena.clearedRows s.heap xs)
    (regs : (logical t).reg=(logical s).reg)
    (head : t.reg (Arena.head R)=s.reg (Arena.head R))
    (zero : t.reg (Arena.null R)=.nil) :
    Listed t frame ∧ Reclaimed base s t frame ∧
      payment t frame=payment s base.heap := by
  have same (i : ℕ) (off : i∉base.heap.keys) : t.heap.lookup i=s.heap.lookup i := by
    have miss : i∉xs := fun h => off (Finset.mem_sdiff.mp (part ▸ List.mem_toFinset.mpr h)).1
    rw [heap,Arena.clearedRows_lookup,ite_eq_right miss]
  have was (i : ℕ) (hit : i∈base.heap.keys) : t.heap.lookup i=frame.lookup i := by
    rw [heap,Arena.clearedRows_lookup,new_.read _ hit,←Arena.clearedRows_lookup,old.restored part]
  have keys : t.heap.keys \ frame.keys=s.heap.keys \ base.heap.keys := by
    rw [heap,Arena.clearedRows_keys,part]
    ext i
    have sub : i∈frame.keys → i∈base.heap.keys := fun hi => old.subset hi
    simp only [Finset.mem_sdiff]
    tauto
  have live : frame.keys⊆t.heap.keys := by
    intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact Finmap.mem_of_lookup_eq_some ((was i (old.subset hi)).trans rd)
  obtain ⟨ys,managed,keys_,first⟩ := new_.records
  refine ⟨⟨⟨?_,?_,?_⟩,fun i hi => was i (old.subset hi),zero,
    ys,copied managed ?_,keys_.trans keys.symm,head.trans first⟩,
    ⟨regs,same,was⟩,?_⟩
  · simpa only [logical,Arena.project_keys] using live
  · rw [regs]
    exact fun i j hj => new_.guarded.registers i j (old.subset hj)
  · intro i v off rd
    have hit : i∈t.heap.keys := by
      simpa only [logical,Arena.project_keys] using
        (show i∈(logical t).heap.keys from Finmap.mem_of_lookup_eq_some rd)
    have other := Finset.mem_sdiff.mpr ⟨hit,off⟩
    rw [keys] at other
    have miss := (Finset.mem_sdiff.mp other).2
    have lookup : (logical s).heap.lookup i=some v := by
      simp only [logical,Arena.project_lookup,same i miss] at rd ⊢
      exact rd
    exact fun i j hj => new_.guarded.rows miss lookup i j (old.subset hj)
  · intro i hi
    have mem := List.mem_toFinset.mpr hi
    rw [keys_] at mem
    exact same i (Finset.mem_sdiff.mp mem).2
  have card := congrArg Finset.card keys
  rw [Finset.card_sdiff_of_subset live,Finset.card_sdiff_of_subset new_.subset] at card
  exact congrArg (4*·) card

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
