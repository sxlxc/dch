module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteWrite
import Mathlib.Tactic

/-! The working array is represented by consecutive pairs of fingers. The LIFO stack stores all cuts at the actual station addresses, with disjoint allocation of its records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

abbrev Station := ℕ × Point

inductive Line (h : Storage) : ℕ → ℕ → List Station → Prop
  | done (i : ℕ) : Line h i i []
  | step {i j stop p xs} (test : i≠stop) (next : read h i 2=some (.ptr j))
      (column : Column h j p) (tail : Line h j stop xs) : Line h i stop ((j,p)::xs)

theorem Line.grows {h k i stop xs} (ln : Line h i stop xs) (g : Grows h k) : Line k i stop xs := by
  induction ln with
  | done i => exact .done i
  | step neq next col _ ih =>
    obtain ⟨d,pos,num,den⟩ := col
    exact .step neq (g.read next) ⟨d,pos,g.read num,g.read den⟩ ih

inductive Frames (h : Storage) (loc : Point→ℕ) {L : List Point} :
    Finset ℕ → Word → Word → Word → List Station → List (ColumnArray L × Point) → Word → Prop
  | done (base a b start) : Frames h loc (L:=L) base a b start [] [] start
  | step {base a b c d start row finish z p value xs ys} {array : ColumnArray L}
      (prev : AtRank L loc array.keys.first a b)
      (next : AtRank L loc array.keys.past c d)
      (stored : Descriptor h row start c d (.ptr z) value)
      (fresh : stored.id∉base)
      (tail : Frames h loc (insert stored.id base) c d row xs ys finish) :
      Frames h loc base a b start ((z,p)::xs) ((array,value)::ys) finish

def columns (xs : List Station) := xs.map (fun z => z.2.1)

def siteTest : Code := .branch (.equal 148 61) (set 142 0) (set 142 1)
def siteStep : Routine R F := .seq 5 splitSite (.seq 5 framePush (siteTest.code 5))
def siteLoop : Routine R F := .repeatWhile (.less 19 142) 5 siteStep
def siteStart : Code := .seq (assign (.copy 60 148)) (.seq (assign (.clear 149)) siteTest)
def siteRun : Routine R F := .seq 5 (siteStart.code 5) siteLoop

def flagAt (i j : ℕ) : Word := .scalar (if i=j then 0 else 1)

theorem site_test (s : Mem) {i j} (a : s.reg 148=.ptr i) (b : s.reg 61=.ptr j) :
    siteTest.exec s=some (s.put 142 (flagAt i j)) := by
  by_cases h : i=j <;> simp [siteTest,flagAt,h,a,b,BridgeCode.set,assign,Comparison.target,Script.exec,
    Atom.exec,Assignment.eval]

def feeAt {L} (arr : ColumnArray L) (xs : List Station) := 15*arr.keys.size+224*xs.length+1

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
