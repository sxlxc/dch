module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceExecute
import Mathlib.Tactic

/-! Replay reads only the two fringes. Any monotone pair of cutoffs agreeing there returns the same rank and the same retry decision, including trials ending exactly at the fuel limit. -/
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

theorem trial_eq (near : Near n m st.position) (room : m+j≤k)
    (left : Agrees n (radius k) old prev) (right : Agrees n (radius k) new now) :
    Replay.trial old new j st=Replay.trial prev now j st := by
  induction j generalizing m st with
  | zero => cases st <;> rfl
  | succ j ih =>
    have next : 2^(m+1)+1≤radius k := by unfold radius;gcongr;omega
    have more {s : Replay.Cursor} (h : Near n m s) : Near n (m+1) s := by
      cases s <;> simp only [Near,pow_succ] at h ⊢ <;> omega
    cases st with
    | done i => rw [Replay.done,Replay.done]
    | old s =>
      change Near n m s at near
      rw [Replay.trial,Replay.trial,Replay.tick,Replay.tick,←near.compare left next]
      cases e : Replay.step old s with
      | found _ => simp only [Replay.done]
      | pause => exact ih (st:=.new s) (more near) (by omega)
      | next t => exact ih (st:=.old t) (near.change e) (by omega)
    | new s =>
      change Near n m s at near
      rw [Replay.trial,Replay.trial,Replay.tick,Replay.tick,←near.compare right next]
      cases e : Replay.step new s with
      | found _ => simp only [Replay.done]
      | pause => exact ih (st:=.new s) (more near) (by omega)
      | next t => exact ih (st:=.new t) (near.change e) (by omega)

theorem scalar_attempt (hm : c₀.Shrinks c₁) (before : Realizes tree oldTest c₀)
    (after : Realizes tree newTest c₁) (pos : 0<k)
    (left : Agrees n (radius k) c₀.inspect prev) (right : Agrees n (radius k) c₁.inspect now)
    (input : Views a k prev now) (size : a 0=n) (depth : a 10=k) :
    ∃b,RealRun runTrial a b (650*k+180) ∧ Answer b (attempt tree n oldTest newTest k).1 ∧ b 10=k := by
  obtain ⟨b,run,out,count⟩ := execution input size depth
  obtain ⟨_,eq,small⟩ := no_division pos hm left right
  have old_ := (snapshot_spec before k).1
  have new_ := (snapshot_spec after k).1
  obtain ⟨_,same,_⟩ := no_division pos hm old_ new_
  refine ⟨b,run.more (by omega),?_,count⟩
  unfold attempt
  dsimp only
  have near : Near n 0 (Mode.old (Replay.start n)).position := by simp [Replay.start,Mode.position,Near]
  rw [same,←trial_eq near (by omega : 0+k≤k) old_ new_,
    trial_eq near (by omega : 0+k≤k) left right,←eq]
  exact out

def colors (r b : ℕ) : Bits := fun j => (decide (j≤r),decide (b<j))

def Matches (n k real found : ℕ) :=
  ∀j,j≤radius k ∨ n≤j+radius k → (j≤real ↔ j≤found)

theorem agrees (r : Matches n k c₀.redEnd.val lo) (u : Matches n k c₀.beforeBlue.val hi) :
    Agrees n (radius k) c₀.inspect (colors lo hi) := by
  intro j near
  apply Prod.ext
  · simp [ProtectedColoring.inspect,colors,r j near]
  simp only [ProtectedColoring.inspect,colors,←not_le,u j near]

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
