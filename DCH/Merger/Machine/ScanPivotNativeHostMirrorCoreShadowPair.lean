module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowAdjacent
public import DCH.Merger.Machine.ScanPivotJoinCompare
import Mathlib.Tactic

/-! The PM returns the exact decision of the stored paired inspection. Any reported candidate is a real pointer in the same window. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Shadow
open HullScan EqualityIndex Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

def paid (h : Storage) (xs : List ℕ) (red blue : Option Point) (a : Ptr) :=
  Driver.pair h (tape h xs.head? xs.getLast?) red blue a

theorem result_pair : (paid h xs red blue a).ret=result h xs red blue a :=
  (Driver.pair_eq ..).1

theorem result_valid (win : Direct.Junction.Window h loc sl xs) (ok : member xs a)
    {b} (found : result h xs red blue a=.found b) :
    ∃i,b=.cell i ∧ i∈xs := by
  have tail : member xs (move h xs false a) := by
    cases a with
    | high => trivial
    | start => cases xs <;> simp [move,tape,pointer,member]
    | cell i =>
      by_cases stop : xs.getLast?=some i
      · simp [move,tape,travel,stop,member]
      obtain ⟨_,path⟩ := win.segment.forward
      obtain ⟨j,m,read⟩ := interior path ok stop
      simp [move,tape,travel,stop,read,member,m]
  have active {c : Ptr} (m : member xs c) (free : Direct.Junction.evaluate h red blue c=(false,false)) :
      ∃i,c=.cell i ∧ i∈xs := by
    cases c with
    | start | high => simp [Direct.Junction.evaluate] at free
    | cell i => exact ⟨_,rfl,m⟩
  unfold result testPair at found
  dsimp only at found
  split_ifs at found with first_ second_
  · cases found;exact active ok first_
  cases found
  exact active tail second_

theorem paired (s : Mem) (win : Direct.Junction.Window s.heap loc sl xs)
    (at_ : member xs a) (ptr : s.reg 147=encode a) (tips : Tips s xs)
    (left : exitSample s.heap (s.reg 148) red) (right : exitSample s.heap (s.reg 149) blue) :
    ∃t,(adjacent.code 5).Runs s t 480 s.size ∧ t.heap=s.heap ∧
      t.reg 147=decision (paid s.heap xs red blue a).ret ∧
      ∀j : Reg,j.val<143 ∨ j=148 ∨ j=149 → t.reg j=s.reg j := by
  obtain ⟨t,run,h,reply,keep⟩ := adjacent_exec s win at_ ptr tips left right
  exact ⟨t,(adjacent.sound 5 run).1.mono (by decide) le_rfl,h,result_pair ▸ reply,keep⟩

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
