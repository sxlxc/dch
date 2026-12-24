module

public import DCH.Hull.ChartSlotReportNames
import Mathlib.Tactic

/-! Execute a native routine with delayed retirement and recover
an open call boundary. The terminal register file and heap can start
another packed call without any initialisation or address reset. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical (Extends)
open scoped Classical

variable {R : ℕ} {P : Code R} {m k frame : Rows 6} {H K : Rows 9} {mate : ℕ → ℕ}
  {s t : Host R} {f : Names} {n p : ℕ} {a b : Raw R}

theorem opened_out (run : P.Runs a b n p) (live : Opened a.heap a.reg)
    (grow : RecordFields.Growing P) : Opened b.heap b.reg := by
  suffices ∀{a b : P.machine.State} {n p},Trace P.machine a b n p →
    Opened a.heap a.reg → Opened b.heap b.reg by
    obtain ⟨_,_,walk⟩ := run
    exact this walk live
  intro a b n p walk ok
  induction walk with
  | refl => exact ok
  | @step a _ _ _ _ step _ ih => exact ih (ok.advance step (grow a.pc)).1
  | weaken _ _ _ ih => exact ih ok

theorem renamed_opened (live : Opened H a.reg) (e : Embeds f ∅ H K) :
    Opened K (HeapFrame.row f a.reg) := by
  refine ⟨live.1.rename e,?_⟩
  intro i r hit
  cases eq : a.reg i <;> simp [eq,word] at hit
  subst r;exact e.member (live.2 i _ eq)

def window (s : Host R) (H : Rows 9) : Raw R := ⟨s.reg ∘ reg,H⟩

structure Start (s : Host R) (m frame : Rows 6) (H : Rows 9) (mate : ℕ → ℕ) : Prop where
  ready : Opened H (s.reg ∘ reg)
  data : View H (s.reg ∘ reg) s m frame mate

def compile (P : Code R) := program (defer P)

theorem dispatch (initial : Start s m frame H mate)
    (run : (defer P).Runs (window s H) b n ((window s H).size+p))
    (old : Extends H b.heap) :
    ∃t k g K next,(compile P).Runs s t (7*n) (s.size+2*p) ∧
      Start t k frame K next ∧ Extends H K ∧
      Receipt (window s H) b s t m k frame g K next mate := by
  obtain ⟨u,w,g,J,l,go,finish⟩ := translated (deferred P) run initial.ready initial.data
  have now := opened_out run initial.ready (deferred P)
  have end_ := renamed_opened (a:=b) now finish.image
  have eq : u.reg ∘ reg=HeapFrame.row g b.reg := funext finish.heap.ports
  refine ⟨u,w,g,J,l,go.mono le_rfl (by omega),⟨?_,?_⟩,
    retained finish.image old initial.ready.1 finish.held,finish⟩
  · rw [eq];exact end_
  · rw [eq];exact finish.heap

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
