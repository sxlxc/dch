module

public import DCH.Hull.ChartBucketCarryFrame
import Mathlib.Tactic

/-! Stack frames link exactly the selected symbolic child to its
parent. A singleton return stops propagation of structural splits.
All higher parents then have the same event list and allocator. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

inductive Trail (c : Config) (fb : Row) (journal : Rows 6) (x : Leaf) (base a : ℕ) :
    (k : ℕ) → Tier k → ℕ → ℕ → Word → Rows 6 → (height : ℕ) → Tier height → Prop
  | root {k z d} : Trail c fb journal x base a k z base d .nil ∅ k z
  | up {k z j d result f p q w tail height t}
      (level : Level c fb x base f journal w tail d result k z)
      (high : ∀i∈f.keys,i<a) (avoid : Unlinked a f)
      (sep : Anchor.Together f p q)
      (rest : Trail c fb journal x base a (k+1) z j result tail p height t) :
      Trail c fb journal x base a k (child c x k z) z.1 d w q height t

variable {journal : Rows 6} {c : Config} {fb : Row} {x : Leaf} {base a k j d height : ℕ} {z : Tier k}
    {w : Word} {q : Rows 6} {t : Tier height}

theorem Trail.bound (path : Trail c fb journal x base a k z j d w q height t) : j≤base := by
  cases path with
  | root => exact le_rfl
  | up level => exact level.earlier.le

theorem Trail.high (path : Trail c fb journal x base a k z j d w q height t) : ∀i∈q.keys,i<a := by
  induction path with
  | root => simp
  | up _ high _ sep _ ih =>
    intro i mem
    rw [Anchor.keys sep] at mem
    exact (Finset.mem_union.mp mem).elim (ih i) (high i)

theorem Trail.unsplit (path : Trail c fb journal x base a k z j d w q height t)
    (single : ∃y,(growth c x base j k z).result=.one y) :
    (growth c x base base height t).events=(growth c x base j k z).events ∧
    (growth c x base base height t).fresh=(growth c x base j k z).fresh ∧
    (∃y,(growth c x base base height t).result=.one y) := by
  induction path with
  | root => exact ⟨rfl,rfl,single⟩
  | @up k z j d result f p q w tail height t _ _ _ _ _ ih =>
    obtain ⟨y,eq⟩ := single
    have singleton : ∃out,(fixPage c x k z (growth c x base z.1 k (child c x k z))).ret=.one out := by
      simp only [fixPage,eq,BTree.Growth.map,Sentinels.Symbolic.Store.repair]
      exact ⟨_,rfl⟩
    obtain ⟨out,fixed⟩ := singleton
    rw [growth_succ,next,fixed] at ih
    exact ih ⟨(z.1,out),rfl⟩

def Stopped (c : Config) (fb : Row) (x : Leaf) (base a : ℕ) (s : State) (height) (t : Tier height) :=
  test.target s=some false ∧
    ((∃k z j d h q journal,Trail c fb journal x base a k z j d (s.reg 28) q height t ∧
      Anchor.Together h q s.heap ∧ Kept (Arena.project journal) (Arena.project h) ∧ Anchor.Held a h ∧ Anchor.Free a s.reg ∧
      Settled c fb base h s.reg d k (growth c x base j k z)) ∨
     (∃d,Supply c fb base s.heap s.reg d base height (growth c x base base height t)))

theorem Stopped.log {s : State} (done : Stopped c fb x base a s height t) :
    ∃page ptr,Agree c base page ∧
      Split.Log.Raw page c.tag s.heap fb (s.reg 57) ptr (growth c x base base height t).events := by
  rcases done.2 with ⟨k,z,j,d,h,q,journal,path,sep,_,_,_,_,page,l,agree,result,one⟩|
    ⟨d,_,page,l,r,agree,_,two⟩
  · rw [(path.unsplit ⟨l,result⟩).1]
    exact ⟨_,_,agree,one.log.mono (subset sep)⟩
  · exact ⟨_,_,agree,two.log⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
