module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.SingleOpen
import Mathlib.Tactic

/-! Open a nonempty paused splitter only when a cut is requested.
Read the tag to choose between a guard split and the stored pair. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep)
open SplitterFast
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f : Rows}
  {es : Entries} {c : ProtectedColoring es.length}
open DisjointCoreTwoPhase (traversal)

def Tree (w : Word) (es : Entries) (c : ProtectedColoring es.length) (phi : ℕ) (h : Rows) :=
  ∃ j, Wrapped j (body j) w es c phi h

def switch : Micro := .seq (.read 0 9 29) (.const 1 28)

def bothPrepare (back : Bool) : ClosedTree.Program :=
  seq (liftCode (switch.toRoutine 27)) (branch 29 28 (singlePrepare back) (prepare back))

theorem bothPrepare_runs {h : Rows} {phi : ℕ}
    (tree : Tree (s.reg 0) es c phi h) (sp : Split s.heap h f) (back : Bool) :
    ∃ t far credit w, Run (bothPrepare back) s t w (s.size+2*es.length+1) ∧
      Two t back (traversal back es) far credit f ∧ Guards back c far ∧
      (es.map Prod.fst).Pairwise (· < ·) ∧
      w + credit ≤ total es phi + rate_sp * (fee+guardFee) + 40 := by
  obtain ⟨j,wrap⟩ := tree
  obtain ⟨v,_,⟨i,eq,_,store⟩,_⟩ := id wrap
  have lk := sp.read (i:=i) (r:=snap v j) (by rw [store];exact Finmap.lookup_insert _)
  let u := (s.put 29 (.scalar (Splitter.Full.number j))).put 28 (.scalar 1)
  have ev : switch.exec s = some u := by simp [switch,Step.exec,eq,lk];rfl
  have check : (switch.toRoutine 27).Runs s u 3 s.size := (Step.sound _ _ ev).1
  have input : Wrapped j (body j) (u.reg 0) es c phi h := wrap
  have size : u.size = s.size := rfl
  cases j
  · obtain ⟨t,n,b,w,call,pair,valid,ord,bill⟩ := singlePrepare_runs input sp back
    have tag : u.reg 29 = u.reg 28 := rfl
    refine ⟨t,n,b,_,((lifted check).seq (Run.yes tag call)).mono le_rfl ?_,pair,valid,ord,?_⟩
    · omega
    rw [Nat.mul_add];omega
  obtain ⟨t,n,b,w,call,pair,valid,ord,bill⟩ := prepare_runs input sp back
  have tag : u.reg 29 ≠ u.reg 28 := by
    change Word.scalar 2 ≠ .scalar 1
    norm_num
  refine ⟨t,n,b,_,((lifted check).seq (Run.no tag call)).mono le_rfl ?_,pair,valid,ord,?_⟩
  · omega
  rw [Nat.mul_add];omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
