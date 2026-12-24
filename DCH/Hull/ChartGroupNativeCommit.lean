module

public import DCH.Hull.ChartGroupNativeFetch
import Mathlib.Tactic

/-! Publish the actual parent address and reload the successor link.
The stop pointer, last cell and queue start survive the commit. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {s t : Work}

def written (s : Work) (a : ℕ) (row : Fin 9 → Word) (next : Word) : Work :=
  ⟨(((s.put 16 next).put 11 .nil).put 9 (Slot.Batch.bit next (s.reg 17))).reg,
    patch s.heap a row (s.reg 13)⟩

theorem commit_runs (s : Work) (ptr : s.reg 16=.ptr a) (stop : s.reg 17=.ptr b)
    (hit : s.heap.lookup a=some v) (next : v 0=atHead zs b) :
    let t := written s a v (atHead zs b)
    (commit.code 11).Runs s t 9 s.size ∧ Ports t zs b ∧ Saved s t := by
  have ev : commit.exec s=some (written s a v (atHead zs b)) := by
    by_cases last : atHead zs b=.ptr b <;>
      simp [commit,check_,flag,ops,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        Store.put,ptr,hit,next,written,patch,Slot.Batch.bit,stop,last]
  exact ⟨(commit.sound 11 ev).1,⟨rfl,stop,by change Slot.Batch.bit _ (s.reg 17)=_;rw [stop],
    rfl⟩,rfl,rfl⟩

theorem Saved.trans {u : Work} (p : Saved s t) (q : Saved t u) : Saved s u :=
  ⟨q.1.trans p.1,q.2.trans p.2⟩

theorem kept (eq : t.extra=s.extra) :
    t.reg 16=s.reg 16 ∧ t.reg 17=s.reg 17 ∧ Saved s t :=
  ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2,congrFun eq 3⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
