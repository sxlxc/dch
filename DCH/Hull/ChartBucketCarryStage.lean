module

public import DCH.Hull.ChartBucketCarryPop
import Mathlib.Tactic

/-! Establish the splice worker's complete memory precondition from
a live sibling table and two published children. The frame kept by
both workers contains the raw event queue of every lower split. -/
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

open NavigationOverflow (sequence)
abbrev Block := Sentinels.Symbolic.RecordKeys.Store ℕ

def core (a : Layout) (r : ℕ) (h : Rows 6) (left : List Cell) (at_ : Cell) (right : List Cell) :=
  available (externalHeap h (left++at_::right)) r a.descriptor a.header a.ordinary a.history

structure Stage (c : Config) (fb : Row) (s : Split.Log.Mem) (r d e : ℕ) (st : Block) (p : Focus)
    (a : Layout) (left : List Cell) (at_ : Cell) (right : List Cell) (l b : Element) (h : Rows 6) : Prop where
  table : Shelf c fb s.heap r d st.arity p a left at_ right
  args : Args s (degree c.exponent) r st.arity d e
  preserved : Kept (Arena.project h) (core a r s.heap left at_ right)
  one : Ref id (core a r s.heap left at_ right) (.tip l) d
  two : Ref id (core a r s.heap left at_ right) (.tip b) e
  refs : List.Forall₂ (fun i z => Ref id (core a r s.heap left at_ right) (.tip z) i)
    (stream left right d e) (sequence p l b)
  bounds : ∀z∈sequence p l b,Bounds id (slot (core a r s.heap left at_ right)) fb c.tag
    (core a r s.heap left at_ right) z
  length : (sequence p l b).length=st.arity+1
  pre : left.length≤st.arity

variable {c : Config} {fb : Row} {f h : Rows 6} {r d e : ℕ} {st : Block} {p : Focus} {a : Layout}
    {left right : List Cell} {at_ : Cell} {l b : Element} {s : Split.Log.Mem}

theorem stage (old : Shelf c fb f r d st.arity p a left at_ right)
    (sep : Anchor.Together h f s.heap) (one : Tip fb c.tag (Arena.project h) d l)
    (two : Tip fb c.tag (Arena.project h) e b)
    (args : Args s (degree c.exponent) r st.arity d e) :
    Stage c fb s r d e st p a left at_ right l b h := by
  have keep := (kept_together sep old.live).1
  obtain ⟨table,x,y,ref,bound,len,pre⟩ := old.connect sep one two
  have eq : held a r s.heap=core a r s.heap left at_ right := by unfold held;rw [old.cut];rfl
  rw [eq] at x y ref bound keep
  exact ⟨table,args,keep,x,y,ref,bound,len,pre⟩

theorem Stage.native (v : Stage c fb s r d e st p a left at_ right l b h)
    (pos : 0<degree c.exponent) (full : 2*degree c.exponent≤st.arity) :
    ∃image n,Split.Log.Input id (slot (core a r s.heap left at_ right)) s r a.descriptor a.header st p
      (degree c.exponent) l b d e left at_ right a.ordinary a.history image n fb c.tag := by
  obtain ⟨image,n,res⟩ := v.table.resident
  have chain := v.table.spine
  have head := v.table.head
  rw [v.table.cut] at chain head res
  have target := v.args.cursor
  have before := v.table.distinct
  rw [v.table.descriptor] at target before
  exact ⟨image,n,res,chain,before,head,v.args.page,target,v.args.left,v.args.right,v.args.degree,
    v.args.count full,pos,full,v.length,v.one,v.two,v.refs,v.bounds⟩

theorem pack_size (fallback : Element) (xs : List Element) (n : ℕ) :
    NavigationTraversal.count (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs n).ret.dir≤
      3*xs.length+1 := by
  have eq := NavigationCanonical.measured (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs n).ret.dir
  rw [NavigationCanonical.pack_items] at eq
  split at eq
  · rw [List.length_singleton] at eq;omega
  · omega

def work (n : ℕ) := 31000*(n+1)+25000
def space (n : ℕ) := 30*(n+1)+32

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
