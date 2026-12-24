module

public import DCH.Unified.Bootstrap.Functor.Clear
import Mathlib.Tactic

/-! The same clear entry point handles both a lazy header and a populated
epoch. A zero balance alone cannot identify the lazy case. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

variable {dir : Primal.Stores.Directional hp} {mon : Monotone D}

theorem width (J : PhysJoinDelete M) (S : PhysSecondary hp X) : 9 ≤ Regs J S :=
  (by decide : 9 ≤ Cabinet.R 2).trans (Nat.le_add_right ..)

def bootCreate (J : PhysJoinDelete M) (S : PhysSecondary hp X) := create (width J S)
def bootClear (J : PhysJoinDelete M) (S : PhysSecondary hp X) := epochClear12 J S

theorem bootCreate_runs (dir : Primal.Stores.Directional hp) (mon : Monotone D)
    (cp : ℕ) {peak rate : ℕ} (space : 1 ≤ peak) (pay : 10 ≤ rate)
    (s : Mem J S) (frame : Rows 12) (r : ℕ) (row : Fin 12 → Word)
    (heap : s.heap = frame) (read : frame.lookup r = some row)
    (ptr : s.reg (low J S (rNode 2)) = .ptr r) :
    ∃ t a owned work,
      (bootCreate J S).Runs s t work (peak + frame.keys.card) ∧
      t.heap = owned ∪ (frame.insert r (Function.update (Function.update row 1 (.ptr a)) 2 (.ptr a))) ∧
      owned.Disjoint frame ∧
      Resident.At J S cp t.heap r a (.empty : Resident (KernelStore M hp dir mon)) owned ∧
      (∃ w, owned.lookup a = some w ∧
        w 3 = .nil ∧ w 5 = .nil ∧ w 10 = .nil ∧ w 11 = .nil) ∧
      t.reg (low J S (rNode 2)) = .ptr r ∧ work ≤ rate :=
  create_runs (width J S) space pay s frame r row heap read ptr

theorem bootClear_runs (s : Mem J S) (owned frame : Rows 12) (r a : ℕ)
    (st : Resident (KernelStore M hp dir mon)) (heap : s.heap = owned ∪ frame)
    (dis : owned.Disjoint frame) (ok : Resident.At J S cp s.heap r a st owned)
    (ptr : s.reg (low J S (rNode 2)) = .ptr r) :
    ∃ t b work, (bootClear J S).Runs s t work s.size ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ EmptyAt t.heap r a b ∧
      Preserved a owned b ∧ work ≤ clearCost J S * (1 + owned.keys.card) := by
  cases st with
  | active store balance => exact epochClear12_runs s heap dis ok.2 ptr
  | empty =>
    change EmptyAt s.heap r a owned at ok
    have start := ok
    obtain ⟨⟨rr, rd, one, _⟩, _, row, _, split, _, _, _, _, _, nil, _⟩ := start
    have read : s.heap.lookup a = some row := by
      rw [heap, split, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    obtain ⟨z, load, hz, _, _, _, _, bank⟩ :=
      unspill_runs_nil 2 (RegisterMap.gather (low J S) s) ptr rd one read nil
    obtain ⟨v, run, hv, regs, _⟩ := PolyNavAlloc.regMap_emb_runs _ (low J S) s load
    have same : v.heap = s.heap := hv.trans hz
    have args (k) : v.reg (saved J S k) = .nil := (regs _).trans (bank k)
    have test : (lazyTest J S).target v = some true := by simp [lazyTest, Comparison.target, args]
    have tail := Routine.branch_runs (P := Routine.skip _ _) (Q := clearLoaded J S) test
      (Routine.skip_runs v)
    refine ⟨v, owned, _, (Routine.seq_runs (guard J S) run tail).mono le_rfl ?_,
      same.trans heap, dis, same.symm ▸ ok, ?_, ?_⟩
    · have size : v.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) same
      exact max_le le_rfl (max_le size.le size.le)
    · intro old newRow ho hn
      obtain rfl := Option.some.inj (ho.symm.trans hn)
      exact ⟨rfl, rfl, rfl, rfl⟩
    · apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < 1 + owned.keys.card by omega))
      unfold clearCost FunctorEpoch.clearRate
      omega

end DCH.Unified.Bootstrap.Functor
