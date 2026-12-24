module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowMove
import Mathlib.Tactic

/-! Resolve the adjacent candidate colors and return the chosen input pointer, a pause, or the branch direction. -/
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

def decision : Decision Ptr → Word
  | .found x => encode x
  | .left => .scalar 0
  | .right => .scalar 1
  | .pause => .nil

def choice (x y : Ptr) (a b : Bool×Bool) : Decision Ptr :=
  if a=(false,false) then .found x
  else if b=(false,false) then .found y
  else if a.1 && b.2 then .pause
  else if a.1 then .right else .left

def vote : Code :=
  .branch (.equal 143 19)
    (.branch (.equal 144 19) (assign (.copy 145 147))
      (.branch (.equal 146 19) (.branch (.equal 160 19) (assign (.copy 147 147)) (set 147 0)) (set 147 0)))
    (.branch (.equal 160 19)
      (.branch (.equal 146 19) (assign (.copy 147 147)) (set 147 1))
      (assign (.clear 147)))

theorem vote_exec (s : Mem) {x y} {a b : Bool × Bool} (one : s.reg 145=encode x) (two : s.reg 147=encode y)
    (red : s.reg 143=bit a.1) (blue : s.reg 144=bit a.2)
    (red' : s.reg 146=bit b.1) (blue' : s.reg 160=bit b.2) (zero : s.reg 19=.scalar 0) :
    vote.exec s=some (s.put 147 (decision (choice x y a b))) := by
  obtain ⟨u,v⟩ := a
  obtain ⟨g,w⟩ := b
  cases u <;> cases v <;> cases g <;> cases w <;>
    simp [vote,Script.exec,Comparison.target,red,blue,red',blue',zero,assign,BridgeCode.set,
      Atom.exec,Assignment.eval,one,two,bit,choice,decision]

theorem readable (win : Direct.Junction.Window h loc sl xs) (ok : member xs a) : ready h a := by
  cases a with
  | start | high => trivial
  | cell i =>
    obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem (show i∈xs from ok)
    obtain ⟨x,eq,hit,_⟩ := win.read (i:=j) (win.length ▸ lt)
    have same := Ptr.cell.inj ((row_real lt).symm.trans eq)
    exact ⟨_,same ▸ hit⟩

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
