module
public import DCH.Unified.Merger.PhysMergerFinal.Open
import Mathlib.Tactic

/-! Factor a run at a fixed point where a read-only routine can save data in the caller’s registers. The inserted routine pays its own clock and one sequencing step. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Checkpoint
variable {R T m n u A B : ℕ}
  {s y t : Store R 10} {p q : Routine R 10} {i : Fin R}

structure Halves (R : ℕ) where
  first : Routine R 10
  last : Routine R 10

def Trace (g : Halves R) (s y t : Store R 10) (n A : ℕ) :=
  ∃ a b, g.first.Runs s y a A ∧ g.last.Runs y t b A ∧ a+1+b ≤ n

namespace Halves
variable {g : Halves R}

def before (g : Halves R) (i : Fin R) (p : Routine R 10) : Halves R :=
  ⟨.seq i p g.first,g.last⟩

def after (g : Halves R) (i : Fin R) (p : Routine R 10) : Halves R :=
  ⟨g.first,.seq i g.last p⟩

def bank (g : Halves R) (T : ℕ) : Halves (R+T) :=
  ⟨g.first.bank T,g.last.bank T⟩

def insert (g : Halves R) (i : Fin R) (p : Routine R 10) : Routine R 10 :=
  .seq i g.first (.seq i p g.last)

end Halves

namespace Trace
variable {g : Halves R} {z : Store R 10}

theorem mk (l : p.Runs s y m A) (r : q.Runs y t n B) :
    Trace ⟨p,q⟩ s y t (m+1+n) (max A B) :=
  ⟨_,_,l.mono le_rfl (le_max_left ..),r.mono le_rfl (le_max_right ..),le_rfl⟩

theorem mono (a : Trace g s y t n A) (time : n ≤ m) (space : A ≤ B) :
    Trace g s y t m B := by
  obtain ⟨u,v,first,last,c⟩ := a
  exact ⟨u,v,first.mono le_rfl space,last.mono le_rfl space,c.trans time⟩

theorem before (a : Trace g s y t n A) (i : Fin R) (r : p.Runs z s m B) :
    Trace (g.before i p) z y t (m+1+n) (max B A) := by
  obtain ⟨u,v,first,last,c⟩ := a
  exact ⟨_,v,Routine.seq_runs i r first,last.mono le_rfl (le_max_right ..),by omega⟩

theorem after (a : Trace g s y t n A) (i : Fin R) (r : p.Runs t z m B) :
    Trace (g.after i p) s y z (n+1+m) (max A B) := by
  obtain ⟨u,v,first,last,c⟩ := a
  exact ⟨u,_,first.mono le_rfl (le_max_left ..),Routine.seq_runs i last r,by omega⟩

theorem bank (a : Trace g s y t n A) (extra : Fin T → Word) :
    Trace (g.bank T) (s.extend extra) (y.extend extra) (t.extend extra) n A := by
  obtain ⟨u,v,first,last,c⟩ := a
  exact ⟨u,v,g.first.bank_runs extra first,g.last.bank_runs extra last,c⟩

theorem insert (a : Trace g s y t n A) (i : Fin (R+T))
    {r : Routine (R+T) 10} {src dst : Fin T → Word}
    (call : r.Runs (y.extend src) (y.extend dst) m y.size) :
    ((g.bank T).insert i r).Runs (s.extend src) (t.extend dst) (n+1+m) A := by
  obtain ⟨u,v,first,last,c⟩ := a
  have l := g.first.bank_runs src first
  have h := g.last.bank_runs dst last
  exact (Routine.seq_runs i l (Routine.seq_runs i call h)).mono (by omega)
    (max_le le_rfl (max_le last.input_size le_rfl))

end Trace
end Checkpoint

end DCH.Unified.Merger.PhysMergerFinal.Finish
