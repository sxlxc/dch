module

public import DCH.Hull.ChartEpochTicketArenaReplace
import Mathlib.Tactic

/-! Reclaim an older chart after its successor has been built in the same heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
open PointerMachine HeapFrame Protection
open scoped Classical

variable {R F : ℕ} {s t : Host R F} {frame : Rows (F+2)} {k p : ℕ}


open Merger.Physical.BridgeCode (Script ops)
open Arena (head null port next)
variable {base : Host R F} {xs : List ℕ}

abbrev Large (R : ℕ) (F : ℕ := 6) := Arena.Mem (R+1) F
abbrev staged (s : Host R F) (old : Word) : Large R F := s.extend (fun _ : Fin 1 => old)

/-- In the sweep routine with R+1 public registers the current head is
the additional public register. The saved head arrives in its null slot. -/
def adjust (R : ℕ) (F : ℕ := 6) : Script ((R+1)+4) (F+2) :=
  ops [.assignment (.copy (null (R+1)) (head (R+1))),.assignment (.clear (null (R+1)))]

def positioned (s : Large R F) := (s.put (head (R+1)) (s.reg (null (R+1)))).put (null (R+1)) .nil

def reclaim (R : ℕ) (F : ℕ := 6) : Routine ((R+1)+4) (F+2) :=
  .seq (head (R+1)) ((adjust R F).code (head (R+1))) (.seq (head (R+1))
    (Arena.sweep (R+1) F) ((Assignment.clear (next (R+1))).routine (F+2)))

theorem public_pos (s : Host R F) (w : Word) (i : Fin R) :
    (positioned (staged s w)).reg (port (Fin.castAdd 1 i))=s.reg (port i) := by
  have ne (j : Fin 4) : port (Fin.castAdd 1 i)≠Fin.natAdd (R+1) j := by
    intro eq
    have := congrArg Fin.val eq
    simp [port] at this
    omega
  rw [positioned,Store.put,Store.put]
  simp only [head,null,Function.update_of_ne (ne 3),Function.update_of_ne (ne 0)]
  change (staged s w).reg (Fin.castAdd 1 (port i))=_
  simp [staged,Store.extend]

theorem old_pos (s : Host R F) (w : Word) :
    (positioned (staged s w)).reg (head (R+1))=w := by
  have miss : head (R+1)≠null (R+1) := by simp [head,null]
  have eq : (staged s w).reg (null (R+1))=w := by
    change (staged s w).reg (Fin.natAdd (R+4) (0 : Fin 1))=w
    simp [staged,Store.extend]
  simp [positioned,Store.put,miss,eq]

theorem new_pos (s : Host R F) (w : Word) :
    (positioned (staged s w)).reg (port (Fin.natAdd R (0 : Fin 1)))=s.reg (head R) := by
  have ne (j : Fin 4) : port (Fin.natAdd R (0 : Fin 1))≠Fin.natAdd (R+1) j := by
    intro eq
    have := congrArg Fin.val eq
    simp [port] at this
    omega
  simp only [positioned,Store.put,head,null,Function.update_of_ne (ne 3),Function.update_of_ne (ne 0)]
  change (staged s w).reg (Fin.castAdd 1 (head R))=_
  simp [staged,Store.extend,head]

theorem sweep_in_place (s : Host R F) (xs : List ℕ)
    (old : Arena.Managed s.heap xs) (w : Word) (first : w=Arena.front xs .nil) :
    ∃t,(reclaim R F).Runs (staged s w) (staged t .nil) (4*xs.length+8) s.size ∧
      t.heap=Arena.clearedRows s.heap xs ∧ (logical t).reg=(logical s).reg ∧
      t.reg (head R)=s.reg (head R) ∧ t.reg (null R)=.nil := by
  let start := staged s w
  let ready := positioned start
  have begin_ : ((adjust R F).code (head (R+1))).Runs start ready 4 s.size :=
    ((adjust R F).sound _ (show (adjust R F).exec start=some ready from rfl)).1
  obtain ⟨u,walk,heap,_,zero,regs⟩ := Arena.Managed.sweep (s:=ready)
    old ((old_pos _ _).trans first) (Function.update_self ..)
  let v := u.put (next (R+1)) .nil
  let t : Host R F := v.base (R:=R+4) (K:=1)
  have finish_ : ((Assignment.clear (next (R+1))).routine (F+2)).Runs u v 1 u.size :=
    Assignment.runs (a:=.clear (next (R+1))) (s:=u) rfl
  have end_ : staged t .nil=v := by
    have clear : (fun _ : Fin 1 => Word.nil)=v.extra (R:=R+4) (K:=1) := by
      funext i;fin_cases i
      change Word.nil=v.reg (null (R+1))
      have ne : null (R+1)≠next (R+1) := by simp [null,next]
      exact ((Function.update_of_ne ne ..).trans zero).symm
    unfold staged t
    rw [clear,Store.extend_base]
  have run := Routine.seq_runs (head (R+1)) begin_ (Routine.seq_runs (head (R+1)) walk finish_)
  have size := walk.output_size
  have public_ (i : Fin (R+1)) : v.reg (port i)=ready.reg (port i) := by
    have ne : port i≠next (R+1) := by
      intro eq
      have := congrArg Fin.val eq
      simp [port,next] at this
      omega
    exact (Function.update_of_ne ne ..).trans (regs i)
  refine ⟨t,?_,heap,?_,?_,Function.update_self ..⟩
  · rw [end_]
    exact run.mono (by omega) (max_le le_rfl (max_le le_rfl size))
  · funext i
    exact (public_ (Fin.castAdd 1 i)).trans (public_pos s w i)
  exact (public_ (Fin.natAdd R 0)).trans (new_pos s w)

theorem Listed.reclaim (old : Listed base frame) (new_ : Listed s base.heap) :
    ∃t,(ArenaChart.reclaim R F).Runs (staged s (base.reg (head R))) (staged t .nil)
        (payment base frame+8) s.size ∧ Listed t frame ∧ Reclaimed base s t frame ∧
      payment t frame=payment s base.heap := by
  obtain ⟨xs,managed,part,first⟩ := old.records
  have inherited : Arena.Managed s.heap xs := by
    apply copied managed
    intro i hi
    exact new_.read _ (managed.live (List.mem_toFinset.mpr hi))
  obtain ⟨t,run,out,regs,cur,nil_⟩ := sweep_in_place s xs inherited _ first
  have len : xs.length=base.size-frame.keys.card := by
    rw [←List.toFinset_card_of_nodup managed.nodup,part,Finset.card_sdiff_of_subset old.subset]
    rfl
  rw [len] at run
  exact ⟨t,run,reclaimed old new_ part out regs cur nil_⟩

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart
