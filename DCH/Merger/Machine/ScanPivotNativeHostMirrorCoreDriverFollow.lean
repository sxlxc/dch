module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverDispatch
import Mathlib.Tactic

/-! A local check for instructions moving the active search cursor. Writes and unrelated pointer loads cannot pass the check. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open FingerTree.Code.Flow

/-- The only links followed in a stored search tree are its three child
ports. A cursor parked at nil is an empty subtree. -/
def Child (f : Fin 9) := f=2 ∨ f=3 ∨ f=5

def Closed (h : Storage) (ok : Word→Prop) :=
  ∀i,ok (.ptr i) → ∀f,Child f → ∀v,read h i f=some v → ok v

def follows (s t : Mem) : Prop :=
  t.heap=s.heap ∧ ∀ok,Closed s.heap ok → ok (s.reg 140) → ok (t.reg 140)

variable {s t v : Mem} {ok : Word→Prop}

theorem follows.refl (s : Mem) : follows s s := ⟨rfl,fun _ _ h => h⟩

theorem follows.trans (a : follows s t) (b : follows t v) : follows s v :=
  ⟨b.1.trans a.1,fun p c from_ => b.2 p (a.1 ▸ c) (a.2 p c from_)⟩

theorem follows.put (s : Mem) {i : Reg} (ne : i≠140) (w : Word) : follows s (s.put i w) := by
  refine ⟨rfl,?_⟩
  simp [PointerMachine.Store.put,Ne.symm ne]

def direct : BridgeCode.Atom R F → Bool
  | .assignment (.clear i) | .assignment (.copy _ i)
  | .assignment (.constant _ i) | .assignment (.arithmetic _ _ _ i) => i != 140
  | .read r f d => d != 140 || (r == 140 && (f == 2 || f == 3 || f == 5))
  | .write .. => false

def safeWalk : Code → Bool
  | .skip => true
  | .atom a => direct a
  | .seq a b | .branch _ a b => safeWalk a && safeWalk b

theorem direct_ok {a : BridgeCode.Atom R F} (safe : direct a=true)
    (exec : a.exec s=some t) : follows s t := by
  cases a with
  | write => contradiction
  | assignment a =>
    cases a with
    | arithmetic op i j d =>
      cases x : s.reg i <;> cases y : s.reg j <;>
        simp [Atom.exec,Assignment.eval,x,y] at exec
      subst t
      exact follows.put _ (by simpa [direct] using safe : d≠140) _
    | _ =>
      simp [direct] at safe
      simp [Atom.exec,Assignment.eval] at exec
      subst t
      exact follows.put _ safe _
  | read r f d =>
    cases ptr : s.reg r <;> simp [Atom.exec,ptr] at exec
    rename_i i
    cases lk : s.heap.lookup i <;> simp [lk] at exec
    rename_i data
    subst t
    by_cases diff : d≠140
    · exact follows.put _ diff _
    have eq := not_ne_iff.mp diff
    subst d
    simp only [direct,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
      Bool.or_eq_true] at safe
    obtain ⟨rfl,c⟩ := safe
    refine ⟨rfl,?_⟩
    intro ok cl prior
    rw [ptr] at prior
    have child : Child f := by unfold Child;tauto
    change ok (data f)
    exact cl _ prior _ child _ (by simp [FingerTree.Code.read,lk])

theorem safeWalk.follows_exec {P : Code} (safe : safeWalk P=true)
    (exec : P.exec s=some t) : follows s t := by
  induction P generalizing s t with
  | skip =>
    have eq : s=t := Option.some.inj exec
    subst t
    exact follows.refl _
  | atom a => exact direct_ok safe exec
  | seq a b ia ib =>
    obtain ⟨m,x,y⟩ := Option.bind_eq_some_iff.mp exec
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp safe
    exact (ia l x).trans (ib r y)
  | branch c a b ia ib =>
    obtain ⟨flag,_,run⟩ := Option.bind_eq_some_iff.mp exec
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp safe
    cases flag
    · exact ib r run
    exact ia l run

theorem dispatch_follows (run : dispatch.exec s=some t) : follows s t :=
  safeWalk.follows_exec (by decide : safeWalk dispatch=true) run

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
