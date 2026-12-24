module

public import DCH.Unified.Merger.MergerBands.Renew
public import DCH.Unified.Merger.MergerBands.Cache
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Renew
open SymbolicCreate

theorem guardSpine {base h : Rows 10} {gs : List SymCutGuard} {ads : List ℕ}
    (a : GuardCells base h gs ads) : Spine 3 h (Arena.front ads .nil) ads := by
  induction gs generalizing ads with
  | nil => cases ads with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨⟨r,_,_,_,lk,_,_,_,next,_⟩,tail⟩ := a
      exact ⟨rfl,r,lk,next.symm ▸ ih tail⟩

theorem cutSpine {base h : Rows 10} {cs : List SymShortcut} {ads : List ℕ}
    (a : ShortcutCells base h cs ads) : Spine 2 h (Arena.front ads .nil) ads := by
  induction cs generalizing ads with
  | nil => cases ads with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨⟨r,_,_,lk,_,_,next,_⟩,tail⟩ := a
      exact ⟨rfl,r,lk,next.symm ▸ ih tail⟩

variable {base g k : Rows 10} {w : Window} {t : Machine}

theorem Installed.blocks (a : Installed t w base g k) :
    Blocks (fun i => t.reg (cReg i)) [(4,3),(5,2)] (g ∪ k) := by
  obtain ⟨xs,key,nd,_,_,⟨front,_⟩,guards⟩ := a.guards
  obtain ⟨ys,key',nd',_,_,⟨first,_⟩,cuts⟩ := a.shortcuts
  refine .cons a.apart key nd (front.symm ▸ guardSpine guards) ?_
  have end' : Blocks (fun i => t.reg (cReg i)) [(5,2)] (k ∪ ∅) :=
    .cons (fun _ _ z => Finmap.notMem_empty z) key' nd' (first.symm ▸ cutSpine cuts) .nil
  simpa using end'

def retire : Routine CreateRegs 10 := release [(4,3),(5,2)]

theorem retire_runs (a : Installed t w base g k) :
    ∃ u, retire.Runs t u (4*(g.keys.card + k.keys.card)+14) t.size ∧ u.heap = base := by
  obtain ⟨u,run,heap,_⟩ := release_runs t a.blocks a.heap a.sep (fun _ _ => rfl)
  rw [rows_union_card a.apart] at run
  exact ⟨u,run,heap⟩

def candidate (i : ℕ) (c : SymShortcut) : Update.Candidate :=
  some (i,⟨c.left,c.right⟩)

/-- The fields used by the marking pass agree with the physical chords
written by the creation pass. The next pointer of the creation list is
independent of the two chain links in the marking representation. -/
theorem candidates {h : Rows 10} {cs : List SymShortcut} {ads : List ℕ}
    (cells : ShortcutCells h h cs ads) :
    List.Forall₂ (fun i c => SymbolicApply.CandStored h (.ptr i) (candidate i c)) ads cs := by
  induction cs generalizing ads with
  | nil => cases ads with
    | nil => exact .nil
    | cons => contradiction
  | cons c cs ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨⟨r,x,y,lk,p,q,u,v,rest⟩,tail⟩ := cells
      exact .cons ⟨rfl,r 5,r 6,r,x,y,lk,p,q,rfl,rfl,v,rest⟩ (ih tail)

theorem Installed.read {h : Rows 10} (a : Installed t w base g k) (inc : Seed.Contains t.heap h) :
    ∃ xs ys, SymGuardList h (t.reg cOutSaved) w.result.1 xs ∧
      SymShortcutList h (t.reg cOutFresh) w.result.2 ys ∧
      List.Forall₂ (fun i c => SymbolicApply.CandStored h (.ptr i) (candidate i c))
        ys w.result.2 := by
  obtain ⟨xs,_,_,_,_,⟨front,guards⟩,_⟩ := a.guards
  obtain ⟨ys,_,_,_,_,⟨first,cuts⟩,_⟩ := a.shortcuts
  have more : HeapSub t.heap h := inc
  exact ⟨xs,ys,⟨front,guards.mono more more⟩,⟨first,cuts.mono more more⟩,
    candidates (cuts.mono more more)⟩

end Renew
end DCH.Unified.Merger.MergerBands
