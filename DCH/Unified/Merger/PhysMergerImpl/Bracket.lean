module

public import DCH.Unified.Merger.PhysMergerImpl.Slice
public import DCH.Unified.Merger.MergerBands.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


open MergerBands

def around {n : ℕ} (P : Routine n 10) (guard : Fin n) : Routine (16+n) 10 :=
  .seq (Fin.castAdd n (8 : Fin 16)) (Banks.join (saveEnds.toRoutine 8) P guard)
    ((restoreEnds.toRoutine 8).bank n)

theorem around_runs {n : ℕ} {P : Routine n 10} (guard : Fin n)
    {s : Mem} {x y : ℕ} {l r : Row} {b : Fin n → Word} {t : Store n 10} {work : ℕ}
    (lo : s.reg 0 = .ptr x) (hi : s.reg 1 = .ptr y)
    (left : s.heap.lookup x = some l) (right : s.heap.lookup y = some r)
    (middle : P.Runs ⟨b,cut s.heap x y⟩ t work s.size) (ht : t.heap = cut s.heap x y) :
    ∃ a, (around P guard).Runs (Banks.store s.reg b s.heap) (Banks.store a t.reg s.heap)
      (work+14) s.size := by
  obtain ⟨u,v,first,hu,last,hv⟩ := cut_runs lo hi left right
  rw [← hu] at middle ht
  have run := Banks.runs guard first middle
  rw [ht] at run
  have back := (restoreEnds.toRoutine 8).bank_runs t.reg last
  change (Routine.bank _ _).Runs (Banks.store u.reg t.reg u.heap)
    (Banks.store v.reg t.reg v.heap) _ _ at back
  rw [hv] at back
  have size := first.output_size
  exact ⟨v.reg,(Routine.seq_runs (Fin.castAdd n (8 : Fin 16)) run back).mono (by omega) (by omega)⟩

theorem cut_size (h : Rows 10) (x y : ℕ) : (cut h x y).keys.card ≤ h.keys.card := by
  have put (g : Rows 10) (a : ℕ) (i : Fin 10) :
      (putField g a i .nil).keys = g.keys := by
    unfold putField
    cases e : g.lookup a with
    | none => rfl
    | some r => rw [keys_insert_eq,Finset.insert_eq_of_mem
        (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some e))]
  rw [cut,put,put]

end Link

end DCH.Unified.Merger.PhysMergerImpl
