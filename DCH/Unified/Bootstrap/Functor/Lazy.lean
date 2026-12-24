module

public import DCH.Unified.Bootstrap.Functor.Rebuild
import Mathlib.Tactic

/-! Demand initialization on the first insertion. A deletion never
triggers initialization, since its precondition requires a live point. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {r a : ℕ} {owned frame : Rows 12} {dir : Primal.Stores.Directional hp} {mon : Monotone D}

def ensure (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  .seq (guard J S) (loadBank J S)
    (.branch (lazyTest J S) (startEpoch J S true) (.skip _ _))

def ensureTime := (unspill 2).cost + 2 + startTime 256

def opening (S : PhysSecondary hp X) (cp : ℕ) : Resident (KernelStore M hp dir mon) → ℕ
  | .empty => seedBalance M S cp 256
  | .active _ balance => balance

theorem opening_cover (st : Resident (KernelStore M hp dir mon)) (ok : Resident.At J S cp
    (owned ∪ frame) r a st owned) (G : ℕ) :
    (st.model.history = 0 → opening S cp st ≤ FunctorEpoch.startup (seedRate M S cp)) ∧
    FunctorEpoch.credit G st.model.exponent st.model.history (opening S cp st) = st.credit G := by
  cases st with
  | empty => exact ⟨fun _ => seed_paid M S cp 256, rfl⟩
  | active s n => exact ⟨fun zero => (ok.1.ne' zero).elim, rfl⟩

theorem ensure_runs (s : Mem J S) (st : Resident (KernelStore M hp dir mon))
    (heap : s.heap = owned ∪ frame) (d : owned.Disjoint frame)
    (ok : Resident.At J S cp s.heap r a st owned) (ptr : s.reg (low J S (rNode 2)) = .ptr r) :
    ∃ t b, (ensure J S).Runs s t ensureTime (s.size + rankCapacity 256 + 3) ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧
      Active J S cp st.model.data st.model.history (opening S cp st) t.heap r a b ∧
      Preserved a owned b ∧ t.reg (low J S (rNode 2)) = .ptr r ∧
      t.reg (low J S (rX 2)) = s.reg (low J S (rX 2)) ∧
      t.reg (low J S (rY 2)) = s.reg (low J S (rY 2)) := by
  cases st with
  | active st n =>
    obtain ⟨t, run, ht, load, hx, hy⟩ := readBank_runs s heap ok.2 ptr
    obtain ⟨y, _, _, _, _, _, _, _, args⟩ := load.values
    have test : (lazyTest J S).target t = some false := by
      simp [lazyTest, Comparison.target, args, Image.bank, Image.head]
    have go := Routine.branch_runs (P := startEpoch J S true) test (Routine.skip_runs t)
    have size : t.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) ht
    exact ⟨t, owned, (Routine.seq_runs (guard J S) run go).mono (by unfold ensureTime; omega)
      (by omega), ht.trans heap, d, load.valid, Preserved.refl a owned, load.node, hx, hy⟩
  | empty =>
    change EmptyAt s.heap r a owned at ok
    have original := ok
    obtain ⟨⟨rr, rd, one, _⟩, _, row, _, split, _, _, _, _, _, nil, _⟩ := original
    have read : s.heap.lookup a = some row := by
      rw [heap, split, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    obtain ⟨z, load, hz, node, left, right, hdr, bank⟩ :=
      unspill_runs_nil 2 (RegisterMap.gather (low J S) s) ptr rd one read nil
    obtain ⟨v, run, hv, regs, _⟩ := PolyNavAlloc.regMap_emb_runs _ (low J S) s load
    have same : v.heap = s.heap := hv.trans hz
    have args (k) : v.reg (saved J S k) = .nil := (regs _).trans (bank k)
    have test : (lazyTest J S).target v = some true := by simp [lazyTest, Comparison.target, args]
    obtain ⟨t, b, init, out, sep, active, keep, nr, px, py⟩ :=
      startEpoch_runs (b := true) cp (le_refl 256) v (same.trans heap) d (same.symm ▸ ok)
        ((regs _).trans hdr) (show 256 = 256 from rfl)
    have tail := Routine.branch_runs (Q := Routine.skip _ _) test init
    have size : v.size = s.size := congrArg (fun f : Rows 12 => f.keys.card) same
    exact ⟨t, b, (Routine.seq_runs (guard J S) run tail).mono (by unfold ensureTime; omega)
      (by change max s.size (max v.size _) ≤ _; omega), out, sep, active, keep,
      nr.trans ((regs _).trans node), px.trans ((regs _).trans left), py.trans ((regs _).trans right)⟩

end DCH.Unified.Bootstrap.Functor
