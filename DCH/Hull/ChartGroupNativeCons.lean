module

public import DCH.Hull.ChartGroupNativeStream
import Mathlib.Tactic

/-! One allocation and one shell read per point. Preserve the rank, journal, result and command cursors. -/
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

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

structure Kept (s t : Registers) : Prop where
  rank : t.reg 3=s.reg 3
  result : t.reg 4=s.reg 4
  save : t.reg 5=s.reg 5
  out : t.reg 6=s.reg 6
  root : t.reg 8=s.reg 8
  limit : t.reg 20=s.reg 20
  log : t.reg 23=s.reg 23
  leaf : t.reg 22=s.reg 22

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨b.rank.trans a.rank,b.result.trans a.result,b.save.trans a.save,b.out.trans a.out,
   b.root.trans a.root,b.limit.trans a.limit,b.log.trans a.log,b.leaf.trans a.leaf⟩

structure Test (s : Registers) : Prop where
  limit : s.reg 20=.nil
  zero : s.reg 11=.nil
  flag : s.reg 9=Slot.Batch.bit (s.reg 12) (s.reg 20)

theorem Test.ok (q : Test s) : active.target s=some (decide (s.reg 12≠.nil)) := by
  by_cases eq : s.reg 12=.nil <;>
    simp [active,Comparison.target,q.flag,q.zero,q.limit,Slot.Batch.bit,eq]

def consRow (w next : Word) : Fin 9 → Word := ![w,next,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def pushRow : Fragment := .seq (ops [.read 12 0 1,.read 12 1 12,
    .write 7 0 1,.write 7 1 2,.assignment (.copy 7 2)]) checkRank

def onePoint : Controller := .seq 11 addEntry (pushRow.code 11)
def copyLoop : Controller := .repeatWhile active 11 onePoint

def pushed (s : Registers) (v : Fin 9 → Word) : Registers :=
  let u := (((s.put 7 (.ptr (fresh s))).put 1 (v 0)).put 12 (v 1)).put 2 (.ptr (fresh s))
  marked ⟨u.reg,s.heap.insert (fresh s) (consRow (v 0) (s.reg 2))⟩

theorem onePoint_runs (s : Registers) (ptr : s.reg 12=.ptr a)
    (hit : s.heap.lookup a=some v) (limit : s.reg 20=.nil) :
    let t := pushed s v
    onePoint.Runs s t 17 (s.size+1) ∧ Extends s.heap t.heap ∧
      t.heap.lookup (fresh s)=some (consRow (v 0) (s.reg 2)) ∧
      t.reg 12=v 1 ∧ t.reg 2=.ptr (fresh s) ∧ Kept s t ∧ Test t := by
  obtain ⟨run,free⟩ := addEntry_runs s
  have old : a≠fresh s := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some hit)
  have read : (s.heap.insert (fresh s) (fun _ => .nil)).lookup a=some v :=
    (Finmap.lookup_insert_of_ne _ old).trans hit
  have data : Function.update (Function.update (fun _ : Fin 9 => Word.nil) 0 (v 0)) 1 (s.reg 2)=
      consRow (v 0) (s.reg 2) := by funext i;fin_cases i <;> rfl
  have ev : pushRow.exec (extended s)=some (pushed s v) := by
    simp [pushRow,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,extended,
      ptr,read,data,mark_ok,pushed]
  exact ⟨(Routine.seq_runs 11 run (pushRow.sound 11 ev).1).mono le_rfl
    (max_le le_rfl run.output_size),Extends.insert _ _ _ free,Finmap.lookup_insert _,rfl,rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨limit,rfl,rfl⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
