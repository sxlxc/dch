module

public import DCH.Merger.Machine.ScanPivotDynamicQuiet
import Mathlib.Tactic

/-! Compose the two complete descriptor books through the F branch on either input side. The only additional action for a side change is the already charged exchange of the two roots. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp : ℕ}
  {X : Finset Point} {w : Active I} {v : Model I d X}
  {ans : CallResult (Active Y)} {f g : List Descriptor} {i j t : ℕ}
local notation "J" => I.replace d p L

open PaperReplace.Extended (Request)

inductive Skip (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) :
    {X : Finset Point} → Model I d X → {Y : Inputs} → CallResult (Model Y d X) → Prop
  | keep {X : Finset Point} (v : Model I d X) (same : (v.test (v.loc p) L).ret=true) :
    Skip I d p L reuse csp v (v.keep (v.loc p) L)
  | quiet {v : Model I d (I.side (!d)).toFinset} {lo hi : Point} (q : QuietTrace v p L lo hi)
      (gone : p∉L)
      (read_ : (v.read (v.loc p)).ret=some p)
      (diff : (v.test (v.loc p) L).ret=false)
      (steps : q.Runs (v.loc p) reuse)
      (source : Open q.start (v.loc p) lo hi reuse)
      (bridge : QuietFrame q.start q.image q.call csp) :
    Skip I d p L reuse csp v (v.finish (v.loc p) L reuse q.result)

variable {out : CallResult (Model Y d X)}

theorem Skip.step (s : Skip I d p L reuse csp v out) : v.Step (v.loc p) L reuse csp out := by
  cases s with
  | keep _ same => exact .keep same
  | quiet q _ read_ diff steps opened bridge =>
    exact .splice read_ diff (Metered.entry_spec _ _ _ _ _).1 (.inr (.run q steps opened bridge))

theorem Skip.both (s : Skip I d p L reuse csp v out)
    (ok : v.Valid) (legal : LegalReplace I d p L) (after : out.state.Valid)
    (front : Fore v f i) (back : Rear v g j) :
    Fore out.state f i ∧ Rear out.state g j := by
  have actual := s.step
  cases s with
  | keep => exact ⟨front,back⟩
  | quiet q gone _ _ steps => exact Gaps.quiet actual ok after legal gone steps front back

def Clear (v : Model I d X) (p : Point) (L : List Point) :=
  p∉L → ∃lo hi,v.Interior p lo hi ∧ ¬v.Contact lo hi

theorem skip (ok : v.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (clear : Clear v p L)
    (policy : ∀q∈L,∀a,reuse q=some a → (basesOf v.source.A v.source.B).owns I q a)
    (csp : ℕ) : ∃ans : CallResult (Model (J) d X),Skip I d p L reuse csp v ans := by
  have read := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
  have test := ok.test legal
  by_cases keep_ : p∈L
  · have unchanged : (J)=I :=
      (congrArg (I.replace d p) (Solo.retain_one ok.legal legal keep_)).trans (Retained.unchanged I d p)
    rw [unchanged]
    exact ⟨_,.keep _ (by simpa only [keep_,decide_true] using test)⟩
  obtain ⟨lo,hi,range,empty⟩ := clear keep_
  obtain ⟨out,run,_⟩ := ok.replace_quiet legal (absent_pivot ok.legal legal ex keep_)
    gp gp' ex ex' range empty csp policy
  have diff : (v.test (v.loc p) L).ret=false := by simpa only [keep_,decide_false] using test
  cases run with
  | run q steps source bridge => exact ⟨_,.quiet q keep_ read diff steps source bridge⟩

def Short (w : Active I) (d : Bool) (p : Point) (L : List Point)
    (reuse : Point → Option ℕ) (csp : ℕ) (ans : CallResult (Active Y)) :=
  ∃(X : Finset Point) (v : Model I d X) (n : ℕ) (out : CallResult (Model Y d X)),
    Select w d v n ∧ Skip I d p L reuse csp v out ∧ ans=combine w n out

theorem Short.valid (run : Short w d p L reuse csp ans)
    (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (front : Fore w.model f i) (back : Rear w.model g j) :
    Replace w d (w.loc p) L reuse csp ans ∧ Complete w L csp ans ∧
      Fore ans.state.model (choose w d f g) (choose w d i j) ∧
      Rear ans.state.model (choose w d g f) (choose w d j i) := by
  obtain ⟨_,v,_,out,sel,quiet_,rfl⟩ := run
  obtain ⟨pre,_,loc,_,_⟩ := sel.correct ok
  obtain ⟨f_,g_⟩ := books sel front back
  have step := quiet_.step
  obtain ⟨_,post⟩ := step.correct pre legal gp gp' ex ex'
  have done_ := quiet_.both pre legal post.valid f_ g_
  rw [loc] at step
  have call := Replace.run sel step
  exact ⟨call,(call.correct ok legal gp gp' ex ex').2,done_⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
