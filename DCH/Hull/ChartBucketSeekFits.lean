module

public import DCH.Hull.ChartBucketSeekOverflow
import Mathlib.Tactic

/-! The non-overflow branch splices the two ordered descriptors into
the resident child list and rebuilds both routing structures. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open NavigationSpliceRepack (externalHeap)
open NavigationPublishSplit (available)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u s : Split.Log.Mem} {fs : List Record}

def fit := NavigationSpliceRepack.program.bank 16
def fitTime (a : Layout) (r : Splice) (es : List Entry) (l : NamedSide) :=
  9*r.pre.length+4*a.ordinary.length+18*(600*es.length+14)+4*a.history.length+
    18*(236*NavigationTraversal.count l.dir+117)+90
def fitSpace (n : ℕ) (a : Layout) (es : List Entry) (l : NamedSide) :=
  max (n+1) (n+1-a.ordinary.length+1+12*es.length+5+6*NavigationTraversal.count l.dir)

structure Repacked (c post : Config) (epoch : Epoch) (fb : Row) (z : Parent)
    (a : Layout) (r : Splice) (l : Side) (u v : Split.Log.Mem) : Prop where
  addr : v.reg 45=.ptr (c.page z.1)
  log : v.reg 57=u.reg 57
  result : ∃j image n ord nav side low high root,
    j∉u.heap.keys ∧ NavigationChildren.Spine v.heap (joined r j) ∧
    (∃ row,v.heap.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start (joined r j)) ∧
    NavigationRepack.Resident (externalHeap v.heap (joined r j)) (c.page z.1) a.descriptor a.header image n ord nav ∧
    NavigationRenewal.Source (Locate.addr post 0) (flags a r epoch) id fb post.tag v.heap
      (c.page z.1) (namedSide c l) a.header root nav ∧
    NavigationSidecar.At (Locate.addr post 0) (flags a r epoch) fb post.tag (Arena.project v.heap)
      (namedSide c l) side low high ∧
    NavigationBuildMachine.Bounds id (fun _ : ℕ => low) fb post.tag (Arena.project v.heap)
      (PageResidentMachine.item (c.page z.1) (namedSide c l).dir) ∧
    HierarchySeekMachine.Held (Arena.project v.heap) a.header 3 (.ptr side) ∧
    ord.length≤1+12*l.arity ∧ nav.length≤4+6*NavigationTraversal.count (namedSide c l).dir ∧
    v.size+a.ordinary.length+a.history.length=u.size+1+ord.length+nav.length ∧
    available (externalHeap v.heap (joined r j)) (c.page z.1) a.descriptor a.header ord nav=kept c z a r u.heap

theorem single (epoch : Epoch) (x : Leaf) (o : Ordering) (room : z.2.arity<2*degree c.exponent) :
    ∃l,fixed c epoch x z o=.one l ∧ l.arity=z.2.arity+1 := by
  simp only [fixed,Sentinels.Symbolic.Store.repair,ite_eq_left room]
  exact ⟨_,rfl,rfl⟩

theorem fit_runs_local (p : Prepared c post epoch fb x z o a r u)
    (top : Registers c u z)
    (room : z.2.arity<2*degree c.exponent) (cached : Cached epoch.tree.extents 1 z) :
    let es := entries c epoch x z o
    ∃v l,fixed c epoch x z o=.one l ∧
      fit.Runs u v (fitTime a r es (namedSide c l)) (fitSpace u.size a es (namedSide c l)) ∧
      Repacked c post epoch fb z a r l u v := by
  let es := entries c epoch x z o
  have len : es.length=z.2.arity+1 := p.length
  have pos : es≠[] := by intro nil;rw [nil,List.length_nil] at len;omega
  obtain ⟨l,eq,arity⟩ := single epoch x o room
  have name := named (c:=c) cached x o
  rw [eq] at name
  unfold changed at name
  rw [NavigationRepairFocus.fits _ _ _ _ _ room] at name
  have packed : (Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o) es (z.2.arity+1)).ret=
      namedSide c l := BTree.Growth.one.inj name
  obtain ⟨image,n,res⟩ := p.resident
  obtain ⟨low,_,wired,bounds⟩ := refs p
  have spine := p.spine
  have head := p.head
  rw [p.children] at res spine head
  let src := u.base (R:=47) (K:=16)
  have h := NavigationSpliceRepack.splice_repack_runs (Locate.addr post 0) (flags a r epoch)
    id (fun _ : ℕ => 0) src (c.page z.1) (lo c epoch x z o) es (z.2.arity+1)
    r.pre r.current r.rest r.one r.two a.ordinary a.history res spine p.prior head
    top.page p.cursor p.first p.second top.arity pos low wired bounds
  dsimp only at h
  rw [packed] at h
  obtain ⟨v,j,ord,nav,side,b,e,root,run,ptr,absent,chain,start,resident,source,at_,bound,
    link,small_,short,size,same⟩ := h
  have full := NavigationSpliceRepack.program.bank_runs (u.extra (R:=47) (K:=16)) run
  unfold src at full;rw [Store.extend_base] at full
  refine ⟨_,l,eq,full,?_,?_,j,image,n,ord,nav,side,b,e,root,absent,chain,start,resident,source,at_,?_,
    link,?_,short,size,same⟩
  · change (v.extend (u.extra (R:=47) (K:=16))).reg (Fin.castAdd 16 45)=_
    simp only [Store.extend,Fin.addCases_left];exact ptr
  · change (v.extend (u.extra (R:=47) (K:=16))).reg (Fin.natAdd 47 10)=_
    simp only [Store.extend,Fin.addCases_right];rfl
  · exact bound.changeSlot (by simp [PageResidentMachine.item])
  · rw [arity,←len];exact small_

theorem fit_runs (p : Prepared c post epoch fb x z o a r u)
    (top : Popped (Locate.addr c) s u (degree c.exponent) (call c x z) fs)
    (room : z.2.arity<2*degree c.exponent) (cached : Cached epoch.tree.extents 1 z) :
    let es := entries c epoch x z o
    ∃v l,fixed c epoch x z o=.one l ∧
      fit.Runs u v (fitTime a r es (namedSide c l)) (fitSpace u.size a es (namedSide c l)) ∧
      Repacked c post epoch fb z a r l u v :=
  fit_runs_local p (registers top) room cached

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
