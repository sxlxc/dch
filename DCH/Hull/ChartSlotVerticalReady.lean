module

public import DCH.Hull.ChartSlotVerticalSelect
import Mathlib.Tactic

/-! A complete first return either reaches the active header or makes the next priced call explicit, including its actual tested side. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

variable {d : JoinDelete.Physical.Directory} {p : Point}

def dispatch : Program := .branch rootTest (.skip ..) (inspectEdge.code 0)
def firstReturn : Program := .seq 0 perform dispatch

inductive WaitingAt (H : Rows 9) (d : JoinDelete.Physical.Directory) (p : Point)
    (node i : ℕ) : ℕ → Machine → Prop
  | root {t : Machine} {J : Rows 9}
      (done_ : Popped d p J H node i 0 node i t) : WaitingAt H d p node i 0 t
  | next {t : Machine} {n leaf last a slot : ℕ} {side : Bool}
      (left : ReturnStack H (d.base p) node i n a slot)
      (args : Arguments H d p a slot leaf last side t)
      (pick : isLeft.target t=some (!side)) (notTop : rootTest.target t=some false) : WaitingAt H d p node i (n+1) t

theorem dispatch_runs (ok : Ready t K mate m frame) (sent : Sent d p H K node i n t) :
    ∃u,dispatch.Runs t u 5 t.size ∧ Ready u K mate m frame ∧
      WaitingAt K d p node i n u ∧ ∀r : Fin 37, r≠6 → r≠7 → u.reg r=t.reg r := by
  obtain ⟨J,leaf,last,s,_,installed,gone,ret,_⟩ := sent.result
  cases ret with
  | root eq =>
    subst s
    have yes : rootTest.target t=some true := by
      rw [rootTest,Comparison.target,gone.prior,sent.saved];simp
    have run := Routine.branch_runs (P:=.skip ..) (Q:=inspectEdge.code 0) yes (Routine.skip_runs t)
    exact ⟨t,run.mono (by decide) (by simp),ok,.root gone,fun _ _ _ => rfl⟩
  | @caller n a slot leaf last sideCall tail occ port down up =>
    obtain ⟨u,side,go,heap,pick,args,regs⟩ :=
      inspectEdge_runs ok gone sideCall occ port down up
    have ne : last≠i := by
      intro eq
      have terminal := installed.bottom
      rw [eq] at terminal
      have bad := installed.vertical.unique terminal
      omega
    have no : rootTest.target t=some false := by
      rw [rootTest,Comparison.target,sideCall.child,gone.prior,sent.saved];simp [ne]
    have run := Routine.branch_runs (P:=.skip ..) (Q:=inspectEdge.code 0) no go
    exact ⟨u,run.mono le_rfl (by simp),
      ⟨heap.symm.trans ok.heap,ok.dis,ok.packed_,(regs 25 (by decide) (by decide)).symm ▸ ok.release⟩,
      .next tail args pick (by
        rw [rootTest,Comparison.target,regs 2 (by decide) (by decide),regs 11 (by decide) (by decide)]
        exact no),regs⟩

theorem firstReturn_runs (ok : Ready s H mate m frame)
    (path : Vertical H (d.base p) node i n)
    (located : ∃v,H.lookup (d.base p)=some v ∧ v 0=.scalar p.1 ∧ v 1=.scalar p.2)
    (arg : s.reg 0=.ptr (d.base p)) (root : s.reg 1=.ptr node) (slot : s.reg 2=.ptr i) :
    ∃t k K,firstReturn.Runs s t (15*n+57) s.size ∧ Ready t K mate k frame ∧
      Kept H m mate K k mate ∧ (∃u,Sent d p H K node i n u) ∧
      WaitingAt K d p node i n t ∧ t.reg 11=.ptr i ∧
      ∀r : Fin 37, (r=5 ∨ r=8 ∨ r=10 ∨ 12≤r.val) → t.reg r=s.reg r := by
  obtain ⟨u,k,K,go,ready,kept,sent,held⟩ := perform_runs ok path located arg root slot
  obtain ⟨t,exit_,done_,wait,regs⟩ := dispatch_runs ready sent
  exact ⟨t,k,K,(Routine.seq_runs 0 go exit_).mono (by omega) (max_le le_rfl go.output_size),
    done_,kept,⟨u,sent⟩,wait,(regs 11 (by decide) (by decide)).trans sent.saved,
    fun i hi => (regs i (by omega) (by omega)).trans (held i hi)⟩

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
