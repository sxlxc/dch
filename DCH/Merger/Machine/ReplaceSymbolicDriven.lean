module

public import DCH.Merger.Machine.ReplaceSymbolicControls
import Mathlib.Tactic

/-! Fuse the control tests and the native register reads. A driven batch consumes only the finite queue and the directories in the initial store. Each test and its accepted search share the current request cursor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native

theorem Next.unique {c c' c'' : Cursor} {u w : Mem} {a b : Code} {n t : ℕ}
    (one : Next v c u a c' n) (two : Next v c w b c'' t) :
    u=w ∧ a=b ∧ c'=c'' ∧ n=t := by
  cases one with
  | finite link =>
    cases two with
    | finite other =>
      have eq := Option.some.inj (link.symm.trans other)
      subst_vars
      exact ⟨rfl,rfl,rfl,rfl⟩
  | ray => cases two;exact ⟨rfl,rfl,rfl,rfl⟩
  | gap => cases two;exact ⟨rfl,rfl,rfl,rfl⟩

theorem Tested.unique {u : Mem} {code : Code} {b b' : Bool}
    (one : Tested u code b) (two : Tested u code b') : b=b' := by
  obtain ⟨x,hx,ok⟩ := one
  obtain ⟨y,hy,also⟩ := two
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  exact Bool.eq_iff_iff.mpr (ok.symm.trans also)

/-- Native control and argument costs are accounted by the first clock.
The second is exactly the search batch clock. -/
inductive Automatic (v : Mem) : Cursor → Heap → Heap → List (ℕ × ℕ) → ℕ → ℕ → Prop where
  | done {m : Heap} : Automatic v stop m m [] 0 2
  | skip {c c' : Cursor} {input : Mem} {code : Code} {m z : Heap}
      {out : List (ℕ × ℕ)} {i n k : ℕ}
      (next : Next v c input code c' i)
      (test : Tested input (gate c) false)
      (tail : Automatic v c' m z out n k) :
      Automatic v c m z out (charge c code false i+n) (4+k)
  | search {c c' : Cursor} {input ports : Mem} {code : Code} {m z : Heap}
      {res : ℕ × ℕ} {out : List (ℕ × ℕ)} {i n k t : ℕ}
      (next : Next v c input code c' i)
      (test : Tested input (gate c) true)
      (run : code.exec input=some ports)
      (one : Find m ports.reg res t)
      (tail : Automatic v c' (attach m res).ret z out n k) :
      Automatic v c m z (res::out) (charge c code true i+n) (4+(16+t+(attach m res).time)+k)

theorem driven {c : Cursor} {m z : Heap} {bs : List Bool} {out : List (ℕ × ℕ)}
    {n j k : ℕ} (decisions : Decisions v c bs n) (run : Routed v c m bs z out j k) :
    Automatic v c m z out n k := by
  induction run generalizing n with
  | done => cases decisions;exact .done
  | skip step _ ih =>
    cases decisions with
    | step next test rest =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique next
      exact .skip step test (ih rest)
  | search step _ raw one _ ih =>
    cases decisions with
    | step next test rest =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique next
      exact .search step test raw one (ih rest)

theorem Automatic.unique {c : Cursor} {m z z' : Heap} {out out' : List (ℕ × ℕ)}
    {n n' k k' : ℕ} (run : Automatic v c m z out n k) (also : Automatic v c m z' out' n' k') :
    z=z' ∧ out=out' ∧ n=n' ∧ k=k' := by
  induction run generalizing z' out' n' k' with
  | done =>
    cases also with
    | done => exact ⟨rfl,rfl,rfl,rfl⟩
    | skip next | search next => cases next
  | skip step test _ ih =>
    cases also with
    | done => cases step
    | skip next checked tail =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique next
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl,rfl⟩
    | search next checked =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique next
      cases test.unique checked
  | search step test raw one _ ih =>
    cases also with
    | done => cases step
    | skip next checked =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique next
      cases test.unique checked
    | search next checked call hit tail =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique next
      obtain rfl := Option.some.inj (raw.symm.trans call)
      obtain ⟨rfl,rfl⟩ := one.unique hit
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl,rfl⟩

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
