module

public import DCH.Merger.Machine.ScanPivotDynamicTrim
import Mathlib.Tactic

/-! Unify both kinds of stored splitter under one account. A successful joined split and a successful ordinary split each produce the same pair of fresh ordinary layouts. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

inductive Test (heap : Storage) : (Ptr → Bool × Bool) → Prop
  | all_ : Test heap all
  | exits (r b : Option Point) : Test heap (evaluate heap r b)

inductive Descriptor
  | ordinary (z : Index)
  | joined (z : Joined Ptr) (h : Header) (cached : Cache)

def vacant (tree : Tower Ptr 0) : Descriptor := .ordinary (close tree)

inductive Ready (heap : Storage) (xs : List ℕ) (s : PayloadState S) : Descriptor → ℕ → Prop
  | ordinary {z spent prev} (test : Test heap prev)
      (index_ : Loaded xs z spent (numericToken s))
      (bits : Marks s.rows.size (row xs) prev s.old) :
      Ready heap xs s (.ordinary z) (credit z spent (numericToken s))
  | joined {z a b start} {h : Header} (eq : h.Matches xs a b) (index_ : Gaps.Mounted xs s a b start z) :
      Ready heap xs s (.joined z h (mount xs a b start (numericToken s))) (opening s a b start+z.saved)

inductive Stop (heap : Storage) (xs : List ℕ) (v : PayloadPause f) : Descriptor → Descriptor → ℕ → ℕ → ℕ → Prop
  | ordinary {z spent prev out u k} (index_ : Loaded xs z spent (numericToken s))
      (bits : Marks s.rows.size (row xs) prev s.old)
      (run : Pause heap xs prev z v out k)
      (loaded : Loaded xs out u (numericToken v.saved)) :
      Stop heap xs v (.ordinary z) (.ordinary out) (credit z spent (numericToken s)) k (credit out u (numericToken v.saved))
  | joined {z a b start k} {h : Header} (eq : h.Matches xs a b) (index_ : Gaps.Mounted xs s a b start z)
      (run : Suspended heap loc xs (mount xs a b start (numericToken s)) a b v k)
      (loaded : Gaps.Mounted xs v.saved a b false z) :
      Stop heap xs v (.joined z h (mount xs a b start (numericToken s)))
        (.joined z h (mount xs a b false (numericToken v.saved))) (opening s a b start+z.saved) k (opening v.saved a b false+z.saved)

inductive Divide (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (v : PayloadPivot f) :
    Descriptor → ℕ → Pieces Ptr → ℕ → Prop
  | ordinary {z spent prev out k} (index_ : Loaded xs z spent (numericToken s))
      (bits : Marks s.rows.size (row xs) prev s.old) (run : Cut heap loc xs prev z v out k) :
      Divide heap loc xs v (.ordinary z) (credit z spent (numericToken s)) out (k+8)
  | joined {z a b start k out} (index_ : Gaps.Mounted xs s a b start z)
      {h : Header} (eq : h.Matches xs a b)
      (run : Gaps.Cut heap loc xs (mount xs a b start (numericToken s)) h z v out k) :
      Divide heap loc xs v (.joined z h (mount xs a b start (numericToken s))) (opening s a b start+z.saved) out k

variable {m : ℕ} {record : Descriptor}

theorem Ready.fresh {sl : Slice (SiteInput S)} {tree : Tower Ptr 0}
    (win : Window heap loc sl xs) (seq : items tree=xs.map Ptr.cell) :
    Ready heap xs (.fresh sl) (vacant tree) (Dynamic.bank tree) := by
  obtain ⟨loaded,cost⟩ := Ordinary.fresh win seq
  rw [←cost]
  exact .ordinary .all_ loaded (all_marks _ win.length)

theorem Ready.pause (win : Window heap loc s.rows xs) (index_ : Ready heap xs s record m)
    (v : PayloadPause f) :
    ∃new_ k u,Stop (loc:=loc) heap xs v record new_ m k u ∧ Ready heap xs v.saved new_ u ∧ k+u≤m+20000*f.answer.2+4 := by
  cases index_ with
  | ordinary _ loaded bits =>
    obtain ⟨out,k,u,run,next,paid⟩ := suspend win loaded bits v
    exact ⟨_,_,_,.ordinary loaded bits run next,.ordinary (.exits ..) next run.2.2,by omega⟩
  | joined eq loaded =>
    obtain ⟨k,run,next,paid⟩ := Gaps.suspend win loaded v
    exact ⟨_,_,_,.joined eq loaded run next,.joined eq next,by omega⟩

theorem Ready.divide (win : Window heap loc s.rows xs) (index_ : Ready heap xs s record m)
    (v : PayloadPivot f) :
    ∃out k,Divide heap loc xs v record m out k ∧
      items out.left=(xs.take (v.rank+1)).map Ptr.cell ∧ items out.right=(xs.drop v.rank).map Ptr.cell ∧
      k+out.bank≤m+20000*f.answer.2+68 := by
  cases index_ with
  | ordinary _ loaded bits =>
    obtain ⟨out,k,run,paid⟩ := fork win loaded bits v
    refine ⟨_,_,.ordinary loaded bits run,run.left.1,run.right.1,?_⟩
    rw [Pieces.bank]
    change k+8+Dynamic.bank out.left+Dynamic.bank out.right≤_ at paid
    omega
  | joined eq loaded =>
    obtain ⟨out,k,run,paid⟩ := Gaps.finish win loaded eq v
    refine ⟨_,_,.joined loaded eq run,run.left.1,run.right.1,?_⟩
    rw [Pieces.bank]
    change k+Dynamic.bank out.left+Dynamic.bank out.right≤_ at paid
    omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
