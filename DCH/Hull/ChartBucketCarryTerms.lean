module

public import DCH.Hull.ChartBucketCarryBody
import Mathlib.Tactic

/-! Index every physical return by the logical batch it publishes.
Older logical page names keep their addresses, and every recorded
event is below the next sibling name. -/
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

abbrev Results := Sentinels.Symbolic.Batch

def grow (c : Config) (x : Leaf) (base j k : ℕ) (t : Tier k) :=
  Sentinels.Symbolic.growWrites (Sentinels.Symbolic.powers c.tag) (degree c.exponent) x j (base+1) k t

def fixPage (c : Config) (x : Leaf) (k : ℕ) (z : Tier (k+1)) (v : Results k) :=
  z.2.repair (degree c.exponent) (focus c x k z) (v.result.map (Sentinels.Symbolic.entry k))
def next (c : Config) (x : Leaf) (j k : ℕ) (z : Tier (k+1)) (v : Results k) :=
  Sentinels.Symbolic.attach z.1 j v (fixPage c x k z v).ret

def Agree (c : Config) (base : ℕ) (page : ℕ→ℕ) := ∀i,i<base → page i=c.page i
structure Fresh (base : ℕ) (k : ℕ) (v : Results k) : Prop where
  later : base<v.fresh
  below : ∀e∈v.events,∀i∈[e.old,e.sibling,e.parent],i<v.fresh

def Supply (c : Config) (fb : Row) (base : ℕ) (h : Rows 6) (reg : Fin 65→Word) (d j k : ℕ) (v : Results k) :=
  Fresh base k v ∧ ∃page l b,Agree c base page ∧ v.result=.two l b ∧
    Pair c fb h reg d (key c page k l) (key c page k b) page j v.events

def Settled (c : Config) (fb : Row) (base : ℕ) (h : Rows 6) (reg : Fin 65→Word) (d k : ℕ) (v : Results k) :=
  Fresh base k v ∧ ∃page l,Agree c base page ∧ v.result=.one l ∧
    One c fb h reg d (key c page k l) page v.events

def child (c : Config) (x : Leaf) (k : ℕ) (z : Tier (k+1)) := (focus c x k z).entry.data
def growth (c : Config) (x : Leaf) (base j k : ℕ) (z : Tier k) := (grow c x base j k z).ret.batch

theorem growth_succ (c : Config) (x : Leaf) (base j k) (z : Tier (k+1)) :
    growth c x base j (k+1) z=next c x j k z (growth c x base z.1 k (child c x k z)) := by
  unfold growth grow
  rw [Sentinels.Symbolic.growWrites];rfl

variable {c : Config} {fb : Row} {base k j : ℕ} {v : Results k} {x : Leaf} {z : Tier (k+1)}
    {page : ℕ→ℕ} {l b : Tier k}

theorem page_named (tagged : v.result=.two l b) (c : Config) (x : Leaf) (z : Tier (k+1)) (page : ℕ→ℕ) :
    (namedStore c page k z).repair (degree c.exponent) (namedFocus c page x k z)
      (.two (key c page k l) (key c page k b))=
    ⟨(fixPage c x k z v).ret.map (Sentinels.Symbolic.RecordKeys.Store.named c.tag (location page k)),
      (fixPage c x k z v).time⟩ := by
  unfold fixPage
  rw [tagged]
  exact Sentinels.Symbolic.RecordKeys.Store.repair_named c.tag (location page k) (degree c.exponent)
    z.2 (focus c x k z) (.two (Sentinels.Symbolic.entry k l) (Sentinels.Symbolic.entry k b))

theorem fits (tagged : v.result=.two l b) (room : z.2.arity<2*degree c.exponent) (x : Leaf) :
    ∃out,(fixPage c x k z v).ret=.one out := by
  simp only [fixPage,tagged,BTree.Growth.map,Sentinels.Symbolic.Store.repair,ite_eq_left room]
  exact ⟨_,rfl⟩

theorem full (tagged : v.result=.two l b) (room : 2*degree c.exponent≤z.2.arity) (x : Leaf) :
    ∃left right,(fixPage c x k z v).ret=.two left right := by
  simp only [fixPage,tagged,BTree.Growth.map,Sentinels.Symbolic.Store.repair,ite_eq_right (Nat.not_lt.mpr room)]
  exact ⟨_,_,rfl⟩

def splitEvent (k old sibling parent : ℕ) (lhs rhs : Sentinels.Symbolic.Store (Tier k)) : Sentinels.Symbolic.Event :=
  ⟨old,sibling,parent,lhs.dir.high,rhs.dir.low,k+1⟩

theorem Fresh.split (old : Fresh base k v) {i} (small : i<base) (parent : j≤base)
    (lhs rhs : Sentinels.Symbolic.Store (Tier k)) :
    Fresh base (k+1) (Sentinels.Symbolic.attach i j v (.two lhs rhs)) := by
  have lt := old.later
  refine ⟨show base<v.fresh+1 by omega,?_⟩
  intro e mem r hit
  change r<v.fresh+1
  rcases List.mem_cons.mp mem with rfl|earlier
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    omega
  · exact (old.below _ earlier _ hit).trans (by omega)

theorem Agree.update (old : Agree c base page) (live : Fresh base k v) (q : ℕ) :
    Agree c base (Function.update page v.fresh q) := by
  intro i hi
  rw [Function.update_of_ne (show i≠v.fresh from (hi.trans live.later).ne)]
  exact old i hi

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
