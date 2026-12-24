module

public import DCH.Unified.Merger.MergerInit.Assemble
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Cleanup

variable {n : ℕ}
def tmp (n : ℕ) := Banks.right n 16
def clear : Slots n → Routine (n+16) 10
  | [] => Routine.skip _ _
  | (i,f)::xs => .seq (tmp n 8) (rCopy (Fin.castAdd 16 i) (tmp n 0))
      (.seq (tmp n 8) (freeSpine f (tmp n 0) (tmp n 1) (tmp n 8)) (clear xs))

theorem clear_runs (ls : Slots n) {frame : Rows 10} {s : Store (n+16) 10}
    (p : Piles frame s.heap (heads s.base.reg ls)) :
    ∃ t k, (clear ls).Runs s t k s.size ∧ t.heap = frame ∧
      (t.base (R:=n) (K:=16)).reg = s.base.reg ∧
      k + 7*frame.keys.card ≤ 7*s.size + 6*ls.length := by
  induction ls generalizing s with
  | nil =>
    have eq : s.heap = frame := by generalize s.heap = h at p ⊢; cases p;rfl
    exact ⟨s,0,Routine.skip_runs _,eq,rfl,by simp [Store.size,eq]⟩
  | cons x xs ih =>
    obtain ⟨i,f⟩ := x
    change Piles frame s.heap ((s.reg (Fin.castAdd 16 i),f)::heads s.base.reg xs) at p
    generalize eq : s.heap = h at p
    cases p with
    | @cons base g _ _ _ d l rest =>
      obtain ⟨ids,keys,nd,sp⟩ := l.path
      let u := s.put (tmp n 0) (s.reg (Fin.castAdd 16 i))
      have path : Spine f g (u.reg (tmp n 0)) ids := by simpa [u,Store.put] using sp
      have ne {a b : Fin 16} (x : a ≠ b) : tmp n a ≠ tmp n b := fun e => x ((tmp n).injective e)
      obtain ⟨v,go,hv,_,_,keep⟩ := freeSpine_runs f (tmp n 0) (tmp n 1) (tmp n 8)
        (ne (by decide)) (ne (by decide)) (ne (by decide)) (s:=u) eq d keys nd path
      have same : (v.base (R:=n) (K:=16)).reg = s.base.reg := by
        funext j
        change v.reg (Fin.castAdd 16 j) = s.reg (Fin.castAdd 16 j)
        rw [keep _ (Packed.apart _ _) (Packed.apart _ _) (Packed.apart _ _)]
        simp [u,Store.put,tmp,Packed.apart]
      obtain ⟨t,k,run,ht,save,le⟩ := ih (s:=v) (by rw [hv,same];exact rest)
      have su : u.size = s.size := rfl
      have sz : s.size = ids.length + v.size := by
        rw [Store.size,eq,rows_union_card d,keys,List.toFinset_card_of_nodup nd,Store.size,hv]
      refine ⟨t,_,(Routine.seq_runs (tmp n 8) (rCopy_runs s _ _) (Routine.seq_runs (tmp n 8) go run)).mono
        le_rfl (by omega),ht,save.trans same,?_⟩
      rw [List.length_cons];omega

end Cleanup
end DCH.Unified.Merger.MergerInit
