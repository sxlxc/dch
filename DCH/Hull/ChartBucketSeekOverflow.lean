module

public import DCH.Hull.ChartBucketSeekNative
import Mathlib.Tactic

/-! Execute the full branch on a bottom-level directory. The first raw
row is constructed from the output of the native split, with the same
logical name and two extremal keys as symbolic growth. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open NavigationOverflow (newCells)
open NavigationPublishSplit (footprint)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u s : Split.Log.Mem} {fs : List Record}

def splitTime (a : Layout) (r : Splice) (g : ℕ) (es : List Entry) (l h : NamedSide) :=
  9*r.pre.length+6*g+4*(a.ordinary.length+a.history.length)+
    NavigationPublishSplit.work (es.take g).length (NavigationTraversal.count l.dir)+
    NavigationPublishSplit.work (es.drop g).length (NavigationTraversal.count h.dir)+277
def splitSpace (n g : ℕ) (es : List Entry) (l h : NamedSide) :=
  n+20+footprint (es.take g).length (NavigationTraversal.count l.dir)+
    footprint (es.drop g).length (NavigationTraversal.count h.dir)
def joined (r : Splice) (j : ℕ) := newCells r.pre r.current r.rest r.one r.two j

structure Overflow (c post : Config) (epoch : Epoch) (fb : Row) (z : Parent)
    (a : Layout) (r : Splice) (parent : ℕ) (l h : Side) (u v : Split.Log.Mem) : Prop where
  registers : ∃j q e b image n ol nl or_ nr,
    v.reg 1=.ptr a.descriptor ∧ v.reg 2=.ptr e ∧ v.reg 47=.ptr (c.page z.1) ∧ v.reg 45=.ptr q ∧
    NavigationOverflow.Split (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap (c.page z.1)
      a.descriptor a.header q e b image n ol nl or_ nr (namedSide c l) (namedSide c h) (joined r j)
      (degree c.exponent) ∧
    v.size+a.ordinary.length+a.history.length=u.size+7+ol.length+nl.length+or_.length+nr.length ∧
    Split.Log.Raw (Function.update c.page (epoch.tree.fresh+2) q) post.tag v.heap fb (v.reg 57)
      (.ptr (Function.update c.page (epoch.tree.fresh+2) q parent)) [event epoch z parent l h]
  preserved : PageEditMachine.Kept (kept c z a r u.heap) (Arena.project v.heap)

theorem overflow_runs_local (p : Prepared c post epoch fb x z o a r u)
    (top : Registers c u z)
    (full : 2*degree c.exponent≤z.2.arity) (positive : 0<degree c.exponent)
    (parent : ℕ) (tag : post.tag=c.tag) (cached : Cached epoch.tree.extents 1 z)
    (earlier : z.1<epoch.tree.fresh) (zero : u.reg 57=.nil) :
    let es := entries c epoch x z o
    ∃v l h,fixed c epoch x z o=.two l h ∧
      Split.Log.overflow.Runs u v (splitTime a r (degree c.exponent) es (namedSide c l) (namedSide c h))
        (splitSpace u.size (degree c.exponent) es (namedSide c l) (namedSide c h)) ∧
      Overflow c post epoch fb z a r parent l h u v := by
  obtain ⟨image,n,input⟩ := native_local p top full positive
  obtain ⟨l,h,eq⟩ := pair epoch x o full
  have vacant : Split.Log.Raw c.page post.tag (a.kept (c.page z.1) u.heap) fb (u.reg 57) (.ptr (c.page z.1)) [] := zero
  have ne : z.1≠epoch.tree.fresh+2 := by omega
  have protect : PageEditMachine.Kept (Arena.project (a.kept (c.page z.1) u.heap)) (kept c z a r u.heap) := by
    rw [kept_eq p];exact fun _ _ rd => rd
  obtain ⟨v,j,q,e,b,ol,nl,or_,nr,sl,sr,out,run,one_,two_,fst,snd,split_,_,_,_,_,size,keep,raw⟩ :=
    Split.Log.overflow_runs u input (event epoch z parent l h) (ends parent tag cached eq) rfl ne
      (by simp) vacant protect
  change changed c epoch x z o=.two sl sr at out
  rw [named cached,eq] at out
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj out
  exact ⟨v,l,h,eq,run,⟨j,q,e,b,image,n,ol,nl,or_,nr,one_,two_,fst,snd,split_,size,raw⟩,keep⟩

theorem overflow_runs (p : Prepared c post epoch fb x z o a r u)
    (top : Popped (Locate.addr c) s u (degree c.exponent) (call c x z) fs)
    (full : 2*degree c.exponent≤z.2.arity) (positive : 0<degree c.exponent)
    (parent : ℕ) (tag : post.tag=c.tag) (cached : Cached epoch.tree.extents 1 z)
    (earlier : z.1<epoch.tree.fresh) (zero : u.reg 57=.nil) :
    let es := entries c epoch x z o
    ∃v l h,fixed c epoch x z o=.two l h ∧
      Split.Log.overflow.Runs u v (splitTime a r (degree c.exponent) es (namedSide c l) (namedSide c h))
        (splitSpace u.size (degree c.exponent) es (namedSide c l) (namedSide c h)) ∧
      Overflow c post epoch fb z a r parent l h u v :=
  overflow_runs_local p (registers top) full positive parent tag cached earlier zero

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
