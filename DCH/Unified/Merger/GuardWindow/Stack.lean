module

public import DCH.Unified.Merger.GuardWindow.Exchange
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Saved

/-- Executing a command reverses its next link and exchanges one
directed pointer with the command's destination slot. -/
inductive Walk : Rows 10 → Word → Word → Rows 10 → Word → ℕ → Prop
  | nil {h b} : Walk h .nil b h b 0
  | cons {a : Cmd} {h b g z n} (ok : a.Valid h)
      (tail : Walk (a.edit h b) (a.row 3) (.ptr a.cell) g z n) :
      Walk h (.ptr a.cell) b g z (n+1)

variable {h g f : Rows 10} {p b z : Word} {n : ℕ}

theorem Walk.keys (walk : Walk h p b g z n) : g.keys = h.keys := by
  induction walk with
  | nil => rfl
  | cons ok _ ih => exact ih.trans (Cmd.keys ok _)

theorem Walk.reverse (walk : Walk h p b g z n) {u : Rows 10} {w : Word} {m : ℕ}
    (prior : Walk h b p u w m) : Walk g z .nil u w (n+m) := by
  induction walk generalizing m with
  | nil => simpa using prior
  | @cons a h b g z n ok tail ih =>
    obtain ⟨valid,top,undo⟩ := Cmd.inverse ok b
    have more : Walk (a.edit h b) (.ptr a.cell) (a.row 3) u w (m+1) := by
      apply Walk.cons (a:=a.undo b) valid
      rw [undo,top];exact prior
    rw [show n+1+m = n+(m+1) by omega]
    exact ih more

theorem Walk.runs (walk : Walk h p b g z n) {s : Mem} (heap : s.heap = h ∪ f)
    (ptr : s.reg 0 = p) (back : s.reg 6 = b) (nil : s.reg 8 = .nil) :
    ∃ t, loop.Runs s t (22*n+1) s.size ∧ t.heap = g ∪ f ∧ t.reg 6 = z := by
  induction walk generalizing s with
  | nil => exact ⟨s,whileNeq_done (ptr.trans nil.symm),heap,back⟩
  | @cons a h b g z n ok tail ih =>
    have valid : a.Valid s.heap := by
      rw [heap]
      exact ⟨(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some ok.1)).trans ok.1,
        (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some ok.2)).trans ok.2⟩
    obtain ⟨u,go,eq,c,d,e⟩ := push_runs valid ptr back nil
    rw [heap,Cmd.edit,Finmap.insert_union,Finmap.insert_union] at eq
    obtain ⟨t,rest,out,top⟩ := ih eq c d e
    have ne : s.reg 0 ≠ s.reg 8 := by simp [ptr,nil]
    have le := go.output_size
    exact ⟨t,(whileNeq_step ne go rest).mono (by omega) (by omega),out,top⟩

/-- The untouched heap on the right may change between walks. -/
def restore : CertRefine.Program := .seq 8 loop (freeSpine 3 6 1 8)

theorem restore_runs {s : Mem} {cells live : Rows 10} {ads : List ℕ}
    (walk : Walk (cells ∪ live) p .nil g z n) (heap : s.heap = g ∪ f)
    (ptr : s.reg 0 = z) (back : s.reg 6 = .nil) (nil : s.reg 8 = .nil)
    (sep : cells.Disjoint (live ∪ f)) (path : Spine 3 cells p ads)
    (keys : cells.keys = ads.toFinset) (nd : ads.Nodup) (len : ads.length = n) :
    ∃ t, restore.Runs s t (29*n+5) s.size ∧ t.heap = live ∪ f := by
  obtain ⟨u,go,eq,top⟩ := (walk.reverse .nil).runs heap ptr back nil
  rw [rows_union_assoc] at eq
  obtain ⟨t,free,out,_⟩ := freeSpine_runs 3 6 1 8 (by decide) (by decide) (by decide)
    eq sep keys nd (by rw [top];exact path)
  exact ⟨t,(Routine.seq_runs 8 go free).mono (by omega) (max_le le_rfl go.output_size),out⟩

end Saved

namespace Queue
variable {qs : List Ticket} {rs : List SearchResult} {h f : Rows 10}

theorem writeAll_frame (away : ∀ i ∈ touched qs, i ∉ h) (rs : List SearchResult) :
    writeAll (h ∪ f) qs rs = h ∪ writeAll f qs rs := by
  induction qs generalizing rs f with
  | nil => rfl
  | cons x qs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have ne := away x.addr (by simp [touched])
      have dst := away x.slot (by simp [touched])
      have eq : commit (h ∪ f) x r = h ∪ commit f x r := by
        apply Finmap.ext_lookup
        intro i
        by_cases e : i = x.addr
        · subst i;rw [Finmap.lookup_union_right ne];simp [commit]
        by_cases a : i = x.slot
        · subst i;rw [Finmap.lookup_union_right dst];simp [commit,Finmap.lookup_erase_ne e]
        by_cases m : i ∈ h
        · simp only [commit,Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ a,
            Finmap.lookup_union_left m]
        simp only [commit,Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ a,
          Finmap.lookup_union_right m]
      rw [writeAll,eq,writeAll]
      exact ih (fun i m => away i (.tail _ (.tail _ m))) rs

end Queue

end DCH.Unified.Merger.GuardWindow
