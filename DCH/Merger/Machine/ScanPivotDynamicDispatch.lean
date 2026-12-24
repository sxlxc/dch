module

public import DCH.Merger.Machine.ScanPivotDynamicSpine
import Mathlib.Tactic

/-! The reverse ledger determines both roots, elapsed time and inserted packet. With two inward contacts and no outer tips, its only applicable constructor is the physical joined read. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter Reestablish BridgeCode.Capture

variable {I U : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}
  {lo hi lower upper : Point} {v : SpliceView} {handle csp : ℕ} {reuse : Point → Option ℕ}
  {ans : CallResult (Model U d X)}
  {T : Finset Point} {G : Finset Shortcut}
  {a b : PointCertificate (I.side d).toFinset T G} {e g : EdgeEquality (I.side d).toFinset T G}
  {L : Archived w.other (.selected a) (.equality e)}
  {R : Archived w.other (.equality g) (.selected b)}
  {p q : PointCertificate (U.side d).toFinset T G} {x : ℝ} {finger : Cursor (UpperChain (discretize T G)) x}
  {ready : HeldSites ans.state.other (.selected p) (.selected q)} {time : ℕ}
  {l r : Tower Ptr 0}

open Ordinary ReversePatch

variable {i j : Point} {a₀ b₀ : Option Point} {access : GuardAccess}
  {blocks new_ : List (HeldSegment X w.K ans.state.other)}
  {emitted : ReversePatch.Tape} {book : List Descriptor} {before : ℕ}

def Request (v : SpliceView) (i j : Point) (a b : Option Point) :=
  inward v false i=true ∧ inward v true j=true ∧ a=none ∧ b=none

inductive Dispatch (w : Model I d X) (ans : CallResult (Model U d X))
    (v : SpliceView) (reuse : Point → Option ℕ)
    (book : List Descriptor) (before : ℕ)
    (access : GuardAccess) (i j : Point) (a b : Option Point)
    (new_ : List (HeldSegment X w.K ans.state.other)) (emitted : ReversePatch.Tape) :
    ℕ → ℕ → Prop
  | other (no : ¬Request v i j a b) :
    Dispatch w ans v reuse book before access i j a b new_ emitted 0 before
  | gapped {one two m n l r t k u}
      (pick : Request v i j a b)
      (charged : m+n≤before)
      (left : Portion w.source.heap (layout w d) one book l m)
      (right : Portion w.source.heap (layout w d) two book r n)
      (first : one.b.point=i) (last : two.a.point=j)
      (row_ : Spine.JointOutput v access one two new_ t emitted)
      (run : Chosen w ans v reuse one two new_ l r k u) :
    Dispatch w ans v reuse book before access i j a b new_ emitted k (before-(m+n)+u)

theorem dispatch (step : w.Step (w.loc v.old) v.fresh reuse csp ans)
    (prior : w.Valid) (after : ans.state.Valid) (legal : LegalReplace I d v.old v.fresh)
    (gone : v.old∉v.fresh)
    (edit : v.Valid (I.side d).toFinset (U.side d).toFinset)
    (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (low : i.1<v.old.1) (high : v.old.1<j.1)
    (rear : Rear w book before)
    (entry : Spine.Output v access i j w.arc.rev.blocks a₀ b₀ blocks new_ time emitted) :
    ∃k u,Dispatch w ans v reuse book before access i j a₀ b₀ new_ emitted k u ∧
      k+u≤before+160*v.fresh.length+106+20068*time := by
  by_cases pick : Request v i j a₀ b₀
  · obtain ⟨onL,onR,rfl,rfl⟩ := pick
    cases entry with
    | closed _ offL offR => simp [onL] at offL
    | @joined m n result t output _ _ ml mr keyL keyR ran =>
      have ln : lo.1 < i.1 := by simpa [inward,left] using onL
      have rn : j.1<hi.1 := by simpa [inward,right] using onR
      have diff : m≠n := by
        rintro rfl
        have ord : m.a.point.1≤m.b.point.1 := m.cells.order
        rw [keyL,keyR] at ord
        exact (low.trans high).not_ge ord
      unfold Rear at rear
      rw [rear_rows] at rear
      obtain ⟨_,_,_,_,l',r',fee⟩ := Ordinary.pair rear ml mr diff
      obtain ⟨_,_,ch,price⟩ := chosen step prior after legal gone edit left right
        (by rw [keyL];exact ⟨ln,low⟩) (by rw [keyR];exact ⟨high,rn⟩) l'.1 r'.1 ran.erase
      exact ⟨_,_,.gapped ⟨onL,onR,rfl,rfl⟩ fee l' r' keyL keyR ran ch,by omega⟩
  · exact ⟨_,_,.other pick,by omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
