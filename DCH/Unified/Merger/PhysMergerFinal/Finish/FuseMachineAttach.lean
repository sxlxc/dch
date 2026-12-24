module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineMount
import Mathlib.Tactic

/-! Run the gap scan while preserving the original caller's return registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open Codec MergerBands
variable {R peak : ℕ} {room : R_core ≤ R} {win : SpineBack.Window} {z : Store (R+2) 10}

def attach (room : R_core ≤ R) : Routine (R+2+2) 10 :=
  .seq (preserve room 8) ((load room).toRoutine (preserve room 8))
    (RegisterMap.program program (mount room))

theorem attach_runs {post : Heap → ℕ → Prop}
    (top : z.reg (Repack.place room 9) = .ptr root)
    (run : ∀ b : Board, b.heap = z.heap →
      Queued root (sentinel win.sites.post) win.sites.mid b →
      ∃ t n, program.Runs b t n peak ∧ post t.heap n) :
    ∃ s n, (attach room).Runs (z.extend (save win)) s (n+6) peak ∧ post s.heap n ∧
      ∀ i, s.reg (preserve room i) = z.reg (Repack.place room i) := by
  obtain ⟨a,start,he,cur,ret⟩ := load_runs top win
  obtain ⟨b,n,exec,ok⟩ := run (RegisterMap.gather (mount room) a) he cur
  have lift := RegisterMap.runs _ (mount room) a.reg exec
  rw [RegisterMap.store_gather] at lift
  have bound : z.size ≤ peak := by
    have := lift.input_size
    unfold Store.size at *
    rwa [he] at this
  refine ⟨_,n,(Routine.seq_runs (preserve room 8) start lift).mono
    (by omega) (max_le bound le_rfl),ok,?_⟩
  intro i
  exact (RegisterMap.outside _ _ _ (fun j => (preserve_free room i j).symm)).trans (ret i)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
