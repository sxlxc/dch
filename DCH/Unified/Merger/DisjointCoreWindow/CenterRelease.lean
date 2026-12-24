module
public import DCH.Unified.Merger.DisjointCoreWindow.PivotCoverage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open ArchivePath SymbolicApply

namespace CutList

def releasePort : Fin 16 ↪ Fin R_win :=
  (Fin.castLEEmb (show 16 ≤ MarkRegs by unfold MarkRegs predRegs;omega)).trans markBank

theorem distinct (i : Fin 124) (j : Fin 16) : win i ≠ releasePort j :=
  separate_mark _ _

def releaseCall (d : Bool) := RegisterMap.program (unlinkAndReleaseCutRoutine d) releasePort

/-- The side is needed only at a head. The false header wins exactly when
it points to this cut. All other cuts can use the true branch. -/
def releaseCenter : Routine R_win 10 :=
  .seq (win 8) (rCopy (win 46) (releasePort 0))
    (.seq (win 8) (rCopy (win 31) (releasePort 9))
      (.seq (win 8) (rRead (win 31) 6 (releasePort 1))
        (ifEq (win 46) (releasePort 1) (releaseCall false) (releaseCall true))))

variable {s : Store R_win 10} {r : ℕ} {c : Cut} {p q : Option ℕ} {row : Row}

theorem releaseCenter_runs (cur : s.reg (win 46) = .ptr c.addr)
    (root : s.reg (win 31) = .ptr r) (header : s.heap.lookup r = some row)
    (rd : s.heap.lookup c.addr = some (cutRow c (optPtr p) (optPtr q)))
    (left : ∀ i ∈ p, i ∈ s.heap) (right : ∀ i ∈ q, i ∈ s.heap)
    (nd : c.ids.Nodup) (l : c.left.cache ∈ s.heap) (rr : c.right.cache ∈ s.heap) :
    ∃ t, releaseCenter.Runs s t 28 s.size ∧
      t.heap = unlinkedCut s.heap r (decide (.ptr c.addr ≠ row 6)) c p q ∧
      t.heap.keys = c.eraseKeys s.heap.keys ∧ c.addr ∉ t.heap ∧ t.size + 3 = s.size ∧
      ∀ j, t.reg (win j) = s.reg (win j) := by
  let a := s.put (releasePort 0) (s.reg (win 46))
  let b := a.put (releasePort 9) (a.reg (win 31))
  let y := b.put (releasePort 1) (row 6)
  have keep (i : Fin 124) : y.reg (win i) = s.reg (win i) := by
    simp [y,b,a,Store.put,distinct]
  have load : b.reg (win 31) = .ptr r := by simp [b,a,Store.put,distinct,root]
  have one := rCopy_runs s (win 46) (releasePort 0)
  have two := rCopy_runs a (win 31) (releasePort 9)
  have three := rRead_runs b (win 31) 6 (releasePort 1) load header
  let d := decide (Word.ptr c.addr ≠ row 6)
  let m := RegisterMap.gather releasePort y
  have pos : m.reg 0 = .ptr c.addr := by
    change y.reg (releasePort 0) = _
    simp [y,b,a,Store.put,EmbeddingLike.apply_eq_iff_eq,cur]
  have top : m.reg 9 = .ptr r := by
    change y.reg (releasePort 9) = _
    simp [y,b,a,Store.put,EmbeddingLike.apply_eq_iff_eq,distinct,root]
  obtain ⟨z,run,hp,keys,gone,_⟩ := unlinkAndReleaseCutRoutine_runs d pos top rd
    (Finmap.mem_of_lookup_eq_some header) left right nd l rr
  have call := RegisterMap.runs _ releasePort y.reg run
  unfold m at call
  rw [RegisterMap.store_gather] at call
  let t := RegisterMap.store releasePort y.reg z
  have go : (ifEq (win 46) (releasePort 1) (releaseCall false) (releaseCall true)).Runs y t
      22 s.size := by
    have eq := (keep 46).trans cur
    have test : y.reg (releasePort 1) = row 6 := by simp [y,Store.put]
    by_cases hit : Word.ptr c.addr = row 6
    · rw [show d = false by simp [d,hit]] at call
      exact (ifEq_true (eq.trans (hit.trans test.symm)) call).mono le_rfl (max_le le_rfl le_rfl)
    rw [show d = true from decide_eq_true hit] at call
    exact (ifEq_false (by rw [eq,test];exact hit) call).mono le_rfl (max_le le_rfl le_rfl)
  refine ⟨t,(Routine.seq_runs (win 8) one (Routine.seq_runs (win 8) two
    (Routine.seq_runs (win 8) three go))).mono le_rfl
    (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))),hp,keys,gone,?_,?_⟩
  · change z.heap.keys.card + 3 = s.heap.keys.card
    change z.heap.keys = c.eraseKeys s.heap.keys at keys
    simp [Cut.ids] at nd
    rw [keys,Cut.eraseKeys]
    have a := Finset.card_erase_add_one (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
    have b := Finset.card_erase_add_one (Finset.mem_erase.mpr
      ⟨Ne.symm nd.1.1,Finmap.mem_keys.mpr l⟩)
    have d := Finset.card_erase_add_one (Finset.mem_erase.mpr
      ⟨Ne.symm nd.2,Finset.mem_erase.mpr ⟨Ne.symm nd.1.2,Finmap.mem_keys.mpr rr⟩⟩)
    omega
  intro i
  exact (RegisterMap.outside releasePort y.reg z.reg (fun j => (distinct i j).symm)).trans (keep i)

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
