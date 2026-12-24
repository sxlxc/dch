module

public import DCH.Hull.ChartSlotJoin
import Mathlib.Tactic

/-! Overwriting a packed record preserves every other nine-field
record and every release link. Removing a logical record leaves
its two physical rows on the arena list until the epoch ends. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame
open scoped Classical

variable {m k frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ} {a i : ℕ} {v : Record}

theorem Packed.separate (ok : Packed H m mate) (live : i∈H) (other : a∈H) : i≠mate a :=
  fun eq => ok.apart a other (eq ▸ live)

theorem Packed.patch (ok : Packed H m mate) (live : a∈H)
    (edit : Blocks.Rewrite m k [a,mate a]) (data_ : Pair k a (mate a) v) :
    Packed (H.insert a v) k mate := by
  have old {j} (mem : j∈H.insert a v) : j∈H := (Finmap.mem_insert.mp mem).elim
    (fun eq => eq.symm ▸ live) id
  refine ⟨fun j hj mem => ok.apart j (old hj) (old mem),
    fun j hj l hl eq => ok.unique (old hj) (old hl) eq,?_⟩
  intro j row hit
  by_cases eq : j=a
  · subst j
    rw [Finmap.lookup_insert] at hit
    cases Option.some.inj hit;exact data_
  rw [Finmap.lookup_insert_of_ne _ eq] at hit
  have hj := Finmap.mem_of_lookup_eq_some hit
  exact (ok.at_ _ _ hit).unchanged edit (by simp [eq,ok.separate hj live])
    (by simp [(ok.separate live hj).symm,show mate j≠mate a from fun same =>
      eq (ok.unique hj live same)])

theorem Packed.drop (ok : Packed H m mate) (a : ℕ) : Packed (H.erase a) m mate := by
  have old {j} (mem : j∈H.erase a) : j∈H := (Finmap.mem_erase.mp mem).2
  refine ⟨fun j hj mem => ok.apart j (old hj) (old mem),
    fun j hj l hl eq => ok.unique (old hj) (old hl) eq,?_⟩
  intro j row hit
  rw [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some hit)).1] at hit
  exact ok.at_ _ _ hit

theorem Packed.write_runs (ok : Packed H m mate) (s : Work) (lo hi : Reg) (src : Source)
    (eq : s.heap=m ∪ frame) (loc : s.reg lo=.ptr a) (more : s.reg hi=.ptr (mate a))
    (live : a∈H) (source : s.reg ∘ src=v) :
    ∃k,(setPair lo hi src).Runs s ⟨s.reg,k ∪ frame⟩ 21 s.size ∧
      Blocks.Rewrite m k [a,mate a] ∧ Packed (H.insert a v) k mate := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
  have pair := ok.at_ _ _ rd
  obtain ⟨k,run,edit,data_⟩ := pair_runs s lo hi src eq loc more pair.low.live pair.high.live
    (ok.separate live live) source
  exact ⟨k,run,edit,ok.patch live edit data_⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
