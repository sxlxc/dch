module
public import DCH.Unified.Merger.SpineFront.OverlayRelease
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Release

def releasePort : Fin 16 ↪ Fin 140 where
  toFun j := ⟨104+j.val,by omega⟩
  inj' := by intro i j e;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

def safe (i : Fin 140) := i.val < 104 ∨ 120 < i.val
instance (i : Fin 140) : Decidable (safe i) := by unfold safe;infer_instance

def Preserved (s t : Machine) := ∀ i, safe i → t.reg i = s.reg i

theorem distinct (i : Fin 140) (ok : safe i) (j : Fin 16) : i ≠ releasePort j := by
  intro e
  have : i.val = 104 + j.val := congrArg Fin.val e
  unfold safe at ok;omega

def overlayCall (d : Bool) := RegisterMap.program (unlinkAndReleaseCutRoutine d) releasePort

/-- The side is needed only at a head. The false header wins exactly when
it points to this cut. All other cuts can use the true branch. -/
def releasePinned : Routine 140 10 :=
  .seq 8 (rCopy 132 (releasePort 0))
    (.seq 8 (rCopy 31 (releasePort 9))
      (.seq 8 (rRead 31 6 (releasePort 1))
        (ifEq 132 (releasePort 1) (overlayCall false) (overlayCall true))))

variable {s : Machine} {r : ℕ} {c : Cut} {p q : Option ℕ} {row : Row}

theorem releasePinned_runs (cur : s.reg 132 = .ptr c.addr)
    (root : s.reg 31 = .ptr r) (header : s.heap.lookup r = some row)
    {v : Row} (rd : s.heap.lookup c.addr = some v) (links : v 7 = optPtr p ∧ v 2 = optPtr q)
    (pts : v 0 = .ptr c.left.cache ∧ v 1 = .ptr c.right.cache)
    (left : ∀ i ∈ p, i ∈ s.heap) (right : ∀ i ∈ q, i ∈ s.heap)
    (nd : c.ids.Nodup) (l : c.left.cache ∈ s.heap) (rr : c.right.cache ∈ s.heap) :
    ∃ t, releasePinned.Runs s t 28 s.size ∧
      t.heap = unlinkedCut s.heap r (decide (.ptr c.addr ≠ row 6)) c p q ∧
      t.heap.keys = c.eraseKeys s.heap.keys ∧ c.addr ∉ t.heap ∧ t.size + 3 = s.size ∧
      Preserved s t := by
  let a := s.put (releasePort 0) (s.reg 132)
  let b := a.put (releasePort 9) (a.reg 31)
  let y := b.put (releasePort 1) (row 6)
  have keep : Preserved s y := by
    intro i safe
    simp [y,b,a,Store.put,distinct i safe]
  have load : b.reg 31 = .ptr r := by simp [b,a,Store.put,distinct 31 (by decide),root]
  have one := rCopy_runs s 132 (releasePort 0)
  have two := rCopy_runs a 31 (releasePort 9)
  have three := rRead_runs b 31 6 (releasePort 1) load header
  let d := decide (Word.ptr c.addr ≠ row 6)
  let m := RegisterMap.gather releasePort y
  have pos : m.reg 0 = .ptr c.addr := by
    change y.reg (releasePort 0) = _
    simp [y,b,a,Store.put,EmbeddingLike.apply_eq_iff_eq,cur]
  have top : m.reg 9 = .ptr r := by
    change y.reg (releasePort 9) = _
    simp [y,b,a,Store.put,EmbeddingLike.apply_eq_iff_eq,distinct 31 (by decide),root]
  obtain ⟨z,run,hp,keys,gone,_⟩ := unlinkOverlayCut d pos top rd links pts
    (Finmap.mem_of_lookup_eq_some header) left right nd l rr
  have call := RegisterMap.runs _ releasePort y.reg run
  unfold m at call
  rw [RegisterMap.store_gather] at call
  let t := RegisterMap.store releasePort y.reg z
  have go : (ifEq 132 (releasePort 1) (overlayCall false) (overlayCall true)).Runs y t
      22 s.size := by
    have eq := (keep 132 (by decide)).trans cur
    have test : y.reg (releasePort 1) = row 6 := by simp [y,Store.put]
    by_cases hit : Word.ptr c.addr = row 6
    · rw [show d = false by simp [d,hit]] at call
      exact (ifEq_true (eq.trans (hit.trans test.symm)) call).mono le_rfl (max_le le_rfl le_rfl)
    rw [show d = true from decide_eq_true hit] at call
    exact (ifEq_false (by rw [eq,test];exact hit) call).mono le_rfl (max_le le_rfl le_rfl)
  refine ⟨t,(Routine.seq_runs 8 one (Routine.seq_runs 8 two
    (Routine.seq_runs 8 three go))).mono le_rfl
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
  intro i safe
  exact (RegisterMap.outside releasePort y.reg z.reg (fun j => (distinct i safe j).symm)).trans (keep i safe)

end Release

end DCH.Unified.Merger.SpineFront
