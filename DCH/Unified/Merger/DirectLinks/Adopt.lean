module

public import DCH.Unified.Merger.DirectLinks.Update
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair

def close : Code := .seq 8 ((patch 10 11).toRoutine 8)
  (ifEq 20 8 (Routine.skip regs 10) (.seq 8 (adopt.toRoutine 8) ((patch 12 16).toRoutine 8)))

def High (s t : State) := ∀ i : Fin regs, 16 ≤ i.val → t.reg i = s.reg i

def Closed (s : State) (g : Rows 10) (shared : Prop) :=
  let m := back s.heap (s.reg 10) (s.reg 11)
  (¬ shared ∧ g = m ∧ s.reg 20 = .nil) ∨
  (shared ∧ s.reg 20 ≠ .nil ∧ ∃ i r, s.reg 16 = .ptr i ∧ m.lookup i = some r ∧
    g = back (m.insert i (rehome r (s.reg 30) (s.reg 31) (s.reg 32))) (r 1) (.ptr i) ∧
    fieldAt g i 4 = .nil)

variable {s t : State} {h g live old : Rows 10} {shared : Prop}

theorem field_four {i : ℕ} {w v : Word} : fieldAt (back g w v) i 4 = fieldAt g i 4 := by
  cases w with
  | nil | scalar => rfl
  | ptr j =>
    by_cases e : i = j
    · subst j; simp +decide [back,fieldAt]
    simp [back,fieldAt,e]

theorem close_runs (other : Other s live old shared) (sub : Seed.Contains live h)
    (pres : Preserves h t.heap live.keys) (hi : High s t)
    (stop : t.reg 10 = s.reg 22) (next : Inside live (s.reg 22)) (nil : t.reg 8 = .nil) :
    ∃ u, close.Runs t u 18 t.size ∧ Preserves h u.heap live.keys ∧ Closed t u.heap shared ∧
      ∀ i : Fin regs, i ≠ 12 → u.reg i = t.reg i := by
  have dom : live.keys ⊆ h.keys := by
    intro i m
    obtain ⟨_,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_of_lookup_eq_some (sub _ _ l)
  obtain ⟨u,go,save,heap,p⟩ := patch_runs (cur:=10) (prev:=11) rfl nil
    (show Target live.keys (t.reg 10) from stop.symm ▸ next) (pres.keys.symm ▸ dom)
  have both := pres.trans p
  have sz := go.output_size
  rcases other with ⟨gone,z⟩|⟨present,nz,i,r,ptr,lk,n,_⟩
  · have same := (hi 20 (by decide)).trans z
    have run := ifEq_true (Q:=Routine.seq 8 (adopt.toRoutine 8) ((patch 12 16).toRoutine 8))
      (show u.reg 20 = u.reg 8 by rw [save,same,nil]) (Routine.skip_runs u)
    exact ⟨u,(Routine.seq_runs 8 go run).mono (by omega) (by omega),both,.inl ⟨gone,heap,same⟩,
      fun _ _ => congrFun save _⟩
  have ne : t.reg 20 ≠ .nil := by rw [hi 20 (by decide)];exact nz
  have pub := (hi 16 (by decide)).trans ptr
  obtain ⟨v,rd,low⟩ := both.low _ _ (sub _ _ lk)
  obtain ⟨x,ad,regs,eq,a⟩ := adopt_runs ((congrFun save _).trans pub) ((congrFun save _).trans nil)
    (A:=live.keys) (Finmap.mem_of_lookup_eq_some lk) rd
  have sx := ad.output_size
  have tt := both.trans a
  obtain ⟨y,fix,out,update,b⟩ := patch_runs (s:=x) (cur:=12) (prev:=16)
    (w:=r 1) (by simp [regs,Store.put,low 1 (by decide)])
    (by simp +decide [regs,Store.put,save,nil]) (A:=live.keys) n (tt.keys.symm ▸ dom)
  have tr := ifEq_false (P:=Routine.skip MergerReplace.regs 10)
    (show u.reg 20 ≠ u.reg 8 by rw [save,nil];exact ne) (Routine.seq_runs 8 ad fix)
  have last : x.reg 16 = .ptr i := by simp +decide [regs,Store.put,save,pub]
  rw [last,eq,save,← low 1 (by decide)] at update
  refine ⟨y,(Routine.seq_runs 8 go tr).mono (by omega) (by omega),tt.trans b,
    .inr ⟨present,ne,i,v,pub,heap ▸ rd,by rw [← heap];exact update,?_⟩,?_⟩
  · rw [update,field_four];simp +decide [fieldAt,rehome]
  intro i m
  simp [out,regs,Store.put,m,save]

end Repair

end DCH.Unified.Merger.DirectLinks
