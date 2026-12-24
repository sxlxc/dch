module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowMemory
import Mathlib.Tactic

/-! The actual side thread implements successor and predecessor with a window stop. Stopping before the next field read is essential for a sliced splitter. -/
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

def first : Reg := 137
def last : Reg := 138

def step (back : Bool) : Code :=
  let before := if back then 19 else 5
  let after := if back then 5 else 19
  let start := if back then last else first
  let stop := if back then first else last
  .branch (.equal 147 before) (assign (.copy start 147)) <|
  .branch (.equal 147 after) (assign (.copy after 147)) <|
  .branch (.equal 147 stop) (assign (.copy after 147)) (load 147 (field back) 147)

def member (xs : List ℕ) : Ptr → Prop
  | .cell i => i∈xs
  | _ => True

def move (h : Storage) (xs : List ℕ) (back : Bool) (x : Ptr) :=
  let t := tape h xs.head? xs.getLast?
  if back then t.prev x else t.next x

theorem interior {i : ℕ} {w : Word} {f : Fin 9} (path : Links h f xs w)
    (inside : i∈xs) (ne : xs.getLast?≠some i) :
    ∃j,j∈xs ∧ FingerTree.Code.read h i f=some (.ptr j) := by
  induction xs with
  | nil => cases inside
  | cons a xs ih =>
    cases xs with
    | nil =>
      have same : i=a := by simpa using inside
      subst i
      exact (ne rfl).elim
    | cons b tail =>
      rcases List.mem_cons.mp inside with rfl|m
      · exact ⟨b,.tail _ List.mem_cons_self,path.1⟩
      obtain ⟨j,jm,read⟩ := ih path.2 m (by simpa using ne)
      exact ⟨j,.tail _ jm,read⟩

def Tips (s : Mem) (xs : List ℕ) :=
  s.reg first=encode (pointer .high xs.head?) ∧ s.reg last=encode (pointer .start xs.getLast?) ∧
  s.reg 5=.nil ∧ s.reg 19=.scalar 0

theorem step_exec (s : Mem) (back : Bool) (segment : Segment s.heap xs)
    (at_ : member xs a) (ptr : s.reg 147=encode a) (tips : Tips s xs) :
    (step back).exec s=some (s.put 147 (encode (move s.heap xs back a))) ∧ member xs (move s.heap xs back a) := by
  obtain ⟨beg,end_,null,zero⟩ := tips
  cases a with
  | start =>
    cases back
    · refine ⟨?_,?_⟩
      · simp [step,Script.exec,Comparison.target,ptr,encode,null,beg,assign,Atom.exec,Assignment.eval,move,tape]
      simp only [move,tape,Bool.false_eq_true,↓reduceIte]
      cases xs <;> simp [pointer,member]
    exact ⟨by simp [step,Script.exec,Comparison.target,ptr,encode,null,zero,assign,Atom.exec,Assignment.eval,move,tape],trivial⟩
  | high =>
    cases back
    · exact ⟨by simp [step,Script.exec,Comparison.target,ptr,encode,null,zero,assign,Atom.exec,Assignment.eval,move,tape],trivial⟩
    refine ⟨?_,?_⟩
    · simp [step,Script.exec,Comparison.target,ptr,encode,zero,end_,assign,Atom.exec,Assignment.eval,move,tape]
    simp only [move,tape,↓reduceIte]
    cases eq : xs.getLast? with
    | none => trivial
    | some i => exact List.mem_of_getLast? eq
  | cell i =>
    cases back
    · by_cases stop : xs.getLast?=some i
      · exact ⟨by simp [step,Script.exec,Comparison.target,ptr,encode,null,zero,end_,stop,pointer,assign,Atom.exec,
          Assignment.eval,move,tape,travel],by simp [move,tape,travel,stop,member]⟩
      obtain ⟨_,path⟩ := segment.forward
      obtain ⟨j,m,read⟩ := interior path at_ stop
      have diff : s.reg last≠.ptr i := by
        rw [end_]
        cases e : xs.getLast? <;> simp [pointer,encode] at *; grind
      have hop : (load 147 1 147 : Code).exec s=some (s.put 147 (.ptr j)) := read_exec ptr read
      simp [step,field,Script.exec,Comparison.target,ptr,encode,null,zero,Ne.symm diff,hop,move,tape,travel,stop,read,member,m]
    by_cases stop : xs.head?=some i
    · exact ⟨by simp [step,Script.exec,Comparison.target,ptr,encode,null,zero,beg,stop,pointer,assign,Atom.exec,
        Assignment.eval,move,tape,travel],by simp [move,tape,travel,stop,member]⟩
    obtain ⟨_,path⟩ := segment.back
    obtain ⟨j,m,read⟩ := interior path (List.mem_reverse.mpr at_) (by simpa using stop)
    have diff : s.reg first≠.ptr i := by
      rw [beg]
      cases e : xs.head? <;> simp [pointer,encode] at *; grind
    have hop : (load 147 8 147 : Code).exec s=some (s.put 147 (.ptr j)) := read_exec ptr read
    simp [step,field,Script.exec,Comparison.target,ptr,encode,null,zero,Ne.symm diff,hop,move,tape,travel,stop,read,member,List.mem_reverse.mp m]

end Shadow

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
