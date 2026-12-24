module

public import DCH.Hull.ChartTicketPorts
import Mathlib.Tactic

/-! Execute a directory program in the reserved chart registers. The
nine public registers and every register outside the bank survive. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {σ : Type} {opsM : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec opsM rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {v : Roster.Image a} {h k frame : Rows 6}
  {d e : TicketTree.Directory} {p : Point} {addr : Address → ℕ}

namespace Wiring
variable (W : Wiring K)

def launch (P : Routine 24 6) : Routine (9+K) 6 :=
  .seq (port 0) (W.setup.code (port 0)) (RegisterMap.program P W.route)

structure Stable (s t : Memory K 6) : Prop where
  external : ∀i,W.Outside i → t.extra i=s.extra i
  ports : ∀i,t.reg (port i)=s.reg (port i)

theorem launch_runs (s : Memory K 6) {u : TicketTree.Wide} {P : Routine 24 6} {time peak}
    (run : P.Runs (W.view (W.arranged s)) u time peak) (fit : s.size≤peak) :
    ∃t,(W.launch P).Runs s t (9+time) peak ∧ t.heap=u.heap ∧ W.view t=u ∧ W.Stable s t := by
  let q := W.arranged s
  have native := RegisterMap.runs P W.route q.reg run
  unfold view at native
  unfold q at native
  rw [RegisterMap.store_gather] at native
  let t := RegisterMap.store W.route q.reg u
  have eq (i) (out : ∀j,W.route j≠i) : t.reg i=s.reg i :=
    (RegisterMap.outside W.route q.reg u.reg out).trans (W.unchanged s i out)
  exact ⟨t,(Routine.seq_runs (port 0) (W.setup_runs s) native).mono le_rfl (max_le fit le_rfl),rfl,
    RegisterMap.gather_store ..,fun i hi => eq (slot i) (fun j => (W.off hi j).symm),
    fun i => eq (port i) (fun j => (W.free _ _).symm)⟩

def finish : Script (9+K) 6 := ops [
  .assignment (.copy (W.route 19) (slot W.header.arena)),.assignment (.copy (W.route 18) (port 4))]

def done (s : Memory K 6) : Memory K 6 :=
  (s.put (slot W.header.arena) ((W.view s).reg 19)).put (port 4) ((W.view s).reg 18)

theorem finish_runs (s : Memory K 6) :
    (W.finish.code (port 0)).Runs s (W.done s) 4 s.size := by
  have ev : W.finish.exec s=some (W.done s) := by
    simp [finish,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,done,
      view,RegisterMap.gather,Function.update_of_ne (W.off W.arena _).symm]
  exact (W.finish.sound (port 0) ev).1

theorem done_view (s : Memory K 6) : W.view (W.done s)=W.view s := by
  refine congrArg (fun regs => PointerMachine.Store.mk regs s.heap) ?_
  funext i
  change (W.done s).reg (W.route i)=s.reg (W.route i)
  simp [done,Store.put,Function.update_of_ne (W.off W.arena _).symm,Function.update_of_ne (W.free _ _).symm]

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
