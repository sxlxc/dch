module

public import DCH.Unified.Merger.PhysMergerImpl.Bracket
public import DCH.Unified.Merger.PhysMergerImpl.Contact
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


open MergerBands SymbolicBridgeSearch

def segmentSearch : Routine (16+(16+PtrRegs)) 10 :=
  around (around ptrBridgeSearchRoutine rOut) (Banks.right 16 PtrRegs rOut)

/-- Both segments use the same heap. Only the two private banks retain
the four endpoint words. They can coincide within a singleton segment. -/
theorem segmentSearch_runs {h : Rows 10} {x y z w : ℕ} {l r u v : Row}
    {a b : Fin 16 → Word} {c : Fin PtrRegs → Word} {q : Update.Query} {pool : Finset Point}
    (ax : a 0 = .ptr x) (ay : a 1 = .ptr y) (bz : b 0 = .ptr z) (bw : b 1 = .ptr w)
    (lx : h.lookup x = some l) (ly : h.lookup y = some r)
    (lz : h.lookup z = some u) (lw : h.lookup w = some v)
    (ready : Repair.Ready q pool ⟨c,cut (cut h x y) z w⟩) :
    ∃ (a' b' : Fin 16 → Word) (t : Store PtrRegs 10) (ans : SearchResult),
      segmentSearch.Runs (Banks.store a (Banks.store b c h).reg h)
        (Banks.store a' (Banks.store b' t.reg h).reg h)
        (Phase.ticks ans + 28) h.keys.card ∧ Phase.Hit q t ans := by
  obtain ⟨t,ans,go,heap,hit⟩ := Phase.hit_runs ready
  have size := cut_size (cut h x y) z w
  have inner := around_runs (s:=⟨b,cut h x y⟩) rOut bz bw
    (get_put (get_put lz _ _ _) _ _ _) (get_put (get_put lw _ _ _) _ _ _)
    (go.mono le_rfl size) heap
  obtain ⟨b',run⟩ := inner
  obtain ⟨a',both⟩ := around_runs (s:=⟨a,h⟩) (Banks.right 16 PtrRegs rOut) ax ay lx ly
    (run.mono le_rfl (cut_size h x y)) rfl
  exact ⟨a',b',t,ans,both,hit⟩

end Link

end DCH.Unified.Merger.PhysMergerImpl
