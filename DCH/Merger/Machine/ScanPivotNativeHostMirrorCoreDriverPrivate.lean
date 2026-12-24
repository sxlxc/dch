module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverPreserve
import Mathlib.Tactic

/-! Private cursor addresses can only reach rows allocated after the supplied frame. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

/-- Every child path stays in the new rows, including a path ending
at a nil leaf. The set contains the preexisting, protected rows. -/
inductive Private (h : Storage) (old : Finset ℕ) : Word → Prop
  | stop : Private h old .nil
  | node (i : ℕ) (fresh : i∉old) (live : i∈h.keys)
      (sub : ∀f,Child f → ∀w,read h i f=some w → Private h old w) : Private h old (.ptr i)

variable {old prev : Finset ℕ} {i : ℕ} {s t : Mem}

theorem closed_child (h : Storage) (old : Finset ℕ) : Closed h (Private h old) := by
  intro i ok
  cases ok with
  | node _ _ _ sub => exact sub

theorem follows.private_at (run : follows s t) (owned : Private s.heap old (s.reg 140)) :
    Private t.heap old (t.reg 140) := by
  rw [run.1]
  exact run.2 _ (closed_child _ _) owned

theorem Private.move (v : Private h old w) (keep : prev⊆old) (ex : Physical.Extends h k) :
    Private k prev w := by
  induction v with
  | stop => exact .stop
  | node i fresh live sub ih =>
    refine .node i (fun inside => fresh (keep inside)) (ex.keys live) ?_
    intro f child w rd
    rw [(grow ex).2 i live f] at rd
    exact ih f child w rd

theorem Private.extend (v : Private h old w) (ex : Physical.Extends h k) : Private k old w :=
  v.move (fun _ m => m) ex

theorem Private.write {a b c x y : Word} {tag : ℝ} (fresh : i∉k.keys)
    (keep : old⊆k.keys) (left : Private k old a) (mid : Private k old b) (right : Private k old c) :
    Private (k.insert i (layout tag x a b y c)) old (.ptr i) := by
  refine .node _ (fun m => fresh (keep m)) (by rw [insertKeys];exact Finset.mem_insert_self ..) ?_
  intro f child w rd
  have ex := fresh_row fresh (layout tag x a b y c)
  obtain rfl := Option.some.inj (rd.symm.trans (lookup_row _ _ _ _))
  rcases child with eq|eq|eq <;> subst f
  · exact left.extend ex
  · exact mid.extend ex
  exact right.extend ex

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
