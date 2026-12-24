module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitCell
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! Independent register banks for the endpoints of four sites. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
open PointerMachine DisjointCore DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def row (i : Fin 8) : Fin 9 ↪ Fin logWidth where
  toFun j := ⟨9*i.val+j.val,by unfold logWidth;omega⟩
  inj' := by
    intro j k e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem rows_off {i j : Fin 8} (ne : i ≠ j) (a b : Fin 9) :
    row i a ≠ row j b := by
  intro e
  have h := congrArg Fin.val e
  change 9*i.val+a.val = 9*j.val+b.val at h
  omega

def fill : List (Fin 8) → Routine logWidth 10
  | [] => .skip _ _
  | i::is => .seq 0 (RegisterMap.program (probe.toRoutine 3) (row i)) (fill is)

abbrev LogBank := Fin logWidth → Word

private theorem fill_runs (g : Heap) (f : Fin 8 → Triple × Triple) (r : LogBank) (is : List (Fin 8))
    (nd : is.Nodup)
    (task : ∀ i ∈ is, ∃ t, (probe.toRoutine 3).Runs ⟨r ∘ row i,g⟩ ⟨t,g⟩ 32 g.keys.card ∧
      result t = f i) :
    ∃ t, (fill is).Runs ⟨r,g⟩ ⟨t,g⟩ (33*is.length) g.keys.card ∧
      (∀ i ∈ is, result (t ∘ row i) = f i) ∧ (∀ i ∉ is, t ∘ row i = r ∘ row i) := by
  induction is generalizing r with
  | nil => exact ⟨r,Routine.skip_runs _,by simp,by simp⟩
  | cons i is ih =>
    obtain ⟨u,go,eq⟩ := task i List.mem_cons_self
    let v := RegisterMap.words (row i) r u
    have write : (RegisterMap.program (probe.toRoutine 3) (row i)).Runs
        ⟨r,g⟩ ⟨v,g⟩ 32 g.keys.card := by
      change (probe.toRoutine 3).Runs (RegisterMap.gather (row i) (⟨r,g⟩ : Store logWidth 10))
        ⟨u,g⟩ 32 g.keys.card at go
      have run := RegisterMap.runs _ (row i) (⟨r,g⟩ : Store logWidth 10).reg go
      rw [RegisterMap.store_gather] at run
      exact run
    have on_ : v ∘ row i = u := funext fun j => RegisterMap.inside _ _ _ j
    have off {j} (ne : i ≠ j) : v ∘ row j = r ∘ row j :=
      funext fun a => RegisterMap.outside _ _ _ (fun b => rows_off ne b a)
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨t,call,done,old⟩ := ih v rest (by
      intro j m
      rw [off (fun e => no (e.symm ▸ m))]
      exact task j (List.mem_cons_of_mem _ m))
    refine ⟨t,(Routine.seq_runs _ write call).mono (by simp only [List.length_cons];omega)
      (max_le le_rfl le_rfl),?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with rfl|mj
      · rwa [old _ no,on_]
      exact done j mj
    intro j m
    obtain ⟨ne,n⟩ := not_or.mp (mt List.mem_cons.mpr m)
    exact (old _ n).trans (off (Ne.symm ne))

theorem table_runs (g : Heap) (f a : Fin 8 → Triple) (r : LogBank)
    (task : ∀ i, ∃ t, (probe.toRoutine 3).Runs ⟨r ∘ row i,g⟩ ⟨t,g⟩ 32 g.keys.card ∧
      result t = (f i,a i)) :
    ∃ t, (fill (List.finRange 8)).Runs ⟨r,g⟩ ⟨t,g⟩ 264 g.keys.card ∧
      t ∘ ledger = journal f a := by
  obtain ⟨t,go,done,_⟩ := fill_runs g (fun i => (f i,a i)) r _ (List.nodup_finRange 8)
    (fun i _ => task i)
  refine ⟨t,go,?_⟩
  have h (i : Fin 8) : (entry (t ∘ ledger) i, entryOrigin (t ∘ ledger) i) =
      (entry (journal f a) i,entryOrigin (journal f a) i) := by
    rw [entry_journal,origin_journal,←done i (List.mem_finRange i)]
    fin_cases i <;> rfl
  have hl (i : Fin 8) (j : Fin 3) :
      (t ∘ ledger) (slot i j) = journal f a (slot i j) ∧
      (t ∘ ledger) (originSlot i j) = journal f a (originSlot i j) := by
    have e := h i
    simp only [entry,entryOrigin,Prod.mk.injEq] at e
    fin_cases j
    · exact ⟨e.1.1,e.2.1⟩
    · exact ⟨e.1.2.1,e.2.2.1⟩
    exact ⟨e.1.2.2,e.2.2.2⟩
  funext i
  by_cases small : i.val < 24
  · obtain ⟨x,y,eq⟩ : ∃ x y, slot x y = i :=
      ⟨⟨i.val/3,by omega⟩,⟨i.val%3,by omega⟩,Fin.ext (by simp [slot];omega)⟩
    exact eq ▸ (hl x y).1
  obtain ⟨x,y,eq⟩ : ∃ x y, originSlot x y = i :=
    ⟨⟨(i.val-24)/3,by omega⟩,⟨(i.val-24)%3,by omega⟩,Fin.ext (by simp [originSlot];omega)⟩
  exact eq ▸ (hl x y).2

end DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
