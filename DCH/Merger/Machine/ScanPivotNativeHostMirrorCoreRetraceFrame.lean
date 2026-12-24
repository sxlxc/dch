module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceAgreement
import Mathlib.Tactic

/-! A syntactic register bound for closed scripts used by the physical replay. The bound excludes all heap writes and covers both outcomes of every branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

variable {first : Bool} {read prev now : Bits}

variable {cur : Replay.Cursor} {st : Mode} {flags : Option (List ℕ)} {acc : List ℕ}

variable {old new : Bits} {c₀ c₁ : ProtectedColoring n}
  {oldTest newTest : Ptr → Bool × Bool} {tree : Tower Ptr 0}

variable {s t v : Mem}

structure Fixed (s t : Mem) (lo hi : ℕ) : Prop where
  heap : t.heap=s.heap
  regs : ∀i : Reg,i.val<lo ∨ hi≤ i.val → t.reg i=s.reg i

theorem Fixed.refl (s : Mem) (lo hi : ℕ) : Fixed s s lo hi := ⟨rfl,fun _ _ => rfl⟩

theorem Fixed.trans (e : Fixed s t lo hi) (g : Fixed t v lo hi) : Fixed s v lo hi :=
  ⟨g.heap.trans e.heap,fun _ m => (g.regs _ m).trans (e.regs _ m)⟩

theorem Fixed.wider (e : Fixed s t lo hi) (l : n≤lo) (r : hi≤m) : Fixed s t n m :=
  ⟨e.heap,fun i p => e.regs i (by omega)⟩

theorem Fixed.size (e : Fixed s t lo hi) : t.size=s.size := congrArg (fun g => g.keys.card) e.heap

theorem Fixed.put (s : Mem) {i : Reg} (ok : lo≤ i.val ∧ i.val<hi) (w : Word) :
    Fixed s (s.put i w) lo hi :=
  ⟨rfl,fun j out => Function.update_of_ne (by rintro rfl;omega : j≠i) ..⟩

def dst (lo hi : ℕ) : BridgeCode.Atom R F → Bool
  | .assignment (.clear i) | .assignment (.copy _ i)
  | .assignment (.constant _ i) | .assignment (.arithmetic _ _ _ i)
  | .read _ _ i => decide (lo≤ i.val ∧ i.val<hi)
  | .write .. => false

def bounded (lo hi : ℕ) : Code → Bool
  | .skip => true
  | .atom a => dst lo hi a
  | .seq a b | .branch _ a b => bounded lo hi a && bounded lo hi b

theorem dst_ok {a : BridgeCode.Atom R F} (safe : dst lo hi a=true)
    (exec : a.exec s=some t) : Fixed s t lo hi := by
  cases a with
  | write => contradiction
  | assignment a =>
    cases a with
    | arithmetic op i j d =>
      cases x : s.reg i <;> cases y : s.reg j <;>
        simp [Atom.exec,Assignment.eval,x,y] at exec
      subst t
      exact Fixed.put _ (by simpa [dst] using safe : lo≤d.val ∧ d.val<hi) _
    | _ =>
      simp [dst] at safe
      simp [Atom.exec,Assignment.eval] at exec
      subst t
      exact Fixed.put _ safe _
  | read r f d =>
    cases ptr : s.reg r <;> simp [Atom.exec,ptr] at exec
    rename_i i
    cases lk : s.heap.lookup i <;> simp [lk] at exec
    rename_i data
    subst t
    exact Fixed.put _ (by simpa [dst] using safe : lo≤d.val ∧ d.val<hi) _

theorem bounded_ok {P : Code} (safe : bounded lo hi P=true)
    (exec : P.exec s=some t) : Fixed s t lo hi := by
  induction P generalizing s t with
  | skip =>
    have eq : s=t := Option.some.inj exec
    subst t
    exact Fixed.refl _ _ _
  | atom a => exact dst_ok safe exec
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

theorem Fixed.filled (e : Fixed s t 150 185)
    (ports : ∀i : Slot,t.reg (port i)=.scalar (a i)) : t=fill s a := by
  suffices q : t.reg=(fill s a).reg by
    cases t
    simp only at q
    cases s
    exact congr (congrArg PointerMachine.Store.mk q) e.heap
  funext i
  by_cases ok : 150≤ i.val ∧ i.val<185
  · let j : Slot := ⟨i.val-150,by omega⟩
    have eq : i=port j := Fin.ext (by dsimp only [port,j];omega)
    rw [eq,ports,fill_reg]
  exact (e.regs i (by omega)).trans (by simp [fill,ok])

theorem fill_frame (s : Mem) (a : Bank) : Fixed s (fill s a) 150 185 := by
  refine ⟨rfl,fun i out => ?_⟩
  have no : ¬(150≤ i.val ∧ i.val<185) := by omega
  simp [fill,no]

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
