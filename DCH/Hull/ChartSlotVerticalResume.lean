module

public import DCH.Hull.ChartSlotVerticalParent
import Mathlib.Tactic

/-! A saved root occurrence distinguishes the zero-depth return from a pending parent call. The comparison uses the actual detached address, without searching. -/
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

variable {p : Point} {d : JoinDelete.Physical.Directory}

def rootTest : Comparison 37 := .equal 2 11
def resume : Program := .branch rootTest (.skip ..) (ascend.code 0)

inductive Resume (H : Rows 9) (s t : Machine) (base node i : ℕ) : ℕ → ℕ → ℕ → Prop
  | root (eq : s=t) : Resume H s t base node i 0 node i
  | caller {n a z leaf last : ℕ} (call : Call H s t a z)
      (left : ReturnStack H base node i n a z)
      (at_ : Occurrence H base a z)
      (portal : Portal H a z leaf)
      (down : FingerTree.Code.read H z 5=some (.ptr last))
      (up : FingerTree.Code.read H last 4=some (.ptr z)) :
      Resume H s t base node i (n+1) leaf last

theorem resume_runs (ok : Ready s K mate m frame)
    (installed : Installed H (d.base p) node i n leaf last)
    (ready : Popped d p H K node i n leaf last s) (saved : s.reg 11=.ptr i) :
    ∃t,resume.Runs s t 13 s.size ∧ Ready t K mate m frame ∧
      Resume K s t (d.base p) node i n leaf last ∧
      ∀r : Fin 37,5≤r.val → r≠9 → t.reg r=s.reg r := by
  cases n with
  | zero =>
    cases installed
    have yes : rootTest.target s=some true := by
      rw [rootTest,Comparison.target,ready.prior,saved];simp
    have run := Routine.branch_runs (P:=.skip ..) (Q:=ascend.code 0) yes (Routine.skip_runs s)
    exact ⟨s,run.mono (by decide) (by simp),ok,.root rfl,fun _ _ _ => rfl⟩
  | succ n =>
    have ne : last≠i := by
      intro eq
      have terminal := installed.bottom
      rw [eq] at terminal
      have bad := installed.vertical.unique terminal
      omega
    have no : rootTest.target s=some false := by
      rw [rootTest,Comparison.target,ready.prior,saved];simp [ne]
    obtain ⟨t,a,z,run,heap,args,left,at_,portal,down,up⟩ := ascend_runs ok ready.ret ready.prior
    have both := Routine.branch_runs (P:=.skip ..) (Q:=ascend.code 0) no run
    exact ⟨t,both.mono le_rfl (by simp),
      ⟨heap.trans ok.heap,ok.dis,ok.packed_,(args.preserved 25 (by decide) (by decide)).symm ▸ ok.release⟩,
      .caller args left at_ portal down up,args.preserved⟩

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
