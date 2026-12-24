module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedModes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Mixed
open Phase Dispatch

def body : Machine := .seq (port 27) (setup.toRoutine (port 27)) forwardBody
def visit : Machine := repeatWhileNeq (port 0) (slot (arg 9)) (port 27) body

inductive Visit (start : State) (xs : List SiteData) : State → Phase.Queue → Prop
  | base : Visit start xs start (input xs)
  | step {s a t z tail done tested picked sites spent k}
      (prior : Visit start xs s ⟨z::tail,done,tested,picked⟩)
      (arrived : Arrived (current s z) a z sites spent k)
      (run : Crossing.commit.Runs a t 9 a.size) (bank : Registers a t) :
      Visit start xs t (Phase.next (action z) tail done sites tested picked spent)

structure Consistent (start : State) (xs : List SiteData) (limit rays picks : ℕ) : Prop where
  zero : saved start (arg 9) = .nil
  cap : ∀ {s b}, Visit start xs s b → s.size ≤ limit ∧ b.tested ≤ rays ∧ b.picked ≤ picks
  empty : ∀ {s done a b}, Visit start xs s ⟨[],done,a,b⟩ →
    s.reg (port 0) = .nil ∧ saved s (arg 2) = .nil
  live : ∀ {s z tail done a b}, Visit start xs s ⟨z::tail,done,a,b⟩ →
    s.size + forwardSpace z (action z) ≤ limit ∧ s.reg (port 0) = .ptr z.addr ∧
    ∃ p q l r w, SiteReady (Phase.ready (current s z) w) z p q l r w
  pending : ∀ {s z tail done a b u sites spent k}, Visit start xs s ⟨z::tail,done,a,b⟩ →
    saved (current s z) (arg 2) ≠ .nil → Arrived (current s z) u z sites spent k → Readable u

theorem Visit.registers {start s : State} {xs : List SiteData} {b : Phase.Queue}
    (seen : Visit start xs s b) : Registers start s := by
  induction seen with
  | base => exact ⟨id,fun _ _ _ => rfl⟩
  | @step s a t z _ _ _ _ _ _ _ _ arr _ bank ih =>
    have tag : Registers s (current s z) := by
      refine ⟨(current_saved s z _ (by decide) (by decide)).trans,fun i hi _ => ?_⟩
      exact current_saved _ _ _ (fun e => (by decide : ¬10 ≤ (arg 1).val) (e ▸ hi))
        (fun e => (by decide : ¬10 ≤ (arg 4).val) (e ▸ hi))
    exact ((ih.trans tag).trans arr.bank.2).trans bank

end Mixed

end DCH.Unified.Merger.TwoPhaseEngine
