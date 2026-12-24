module

public import DCH.Hull.ChartBucketSeekFits
import Mathlib.Tactic

/-! Exact six-field effects of a splice that fits. The same resident
image and owner backlink survive replacement of both routing arenas.
Rows held outside those arenas stay readable in the next layout. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}


def updated (a : Layout) (r : Splice) (epoch : Epoch) (j : ℕ) (ord nav : List ℕ) : Layout :=
  {a with children:=joined r j,ordinary:=ord,history:=nav, slot:=Function.update a.slot (epoch.tree.fresh+1) r.loc}

def Contains (h : Rows 6) (a : Layout) (root : ℕ) (v : ResidentFleet.Slot) :=
  NavigationRepack.Resident (externalHeap h a.children) root a.descriptor a.header v.image v.history
    a.ordinary a.history

structure Built (c post : Config) (epoch : Epoch) (fb : Row) (z : Parent) (a : Layout)
    (r : Splice) (l : Side) (u v : Split.Log.Mem) (slot : ResidentFleet.Slot)
    (j : ℕ) (ord nav : List ℕ) (side lo hi root : ℕ) : Prop where
  addr : v.reg 45=.ptr (c.page z.1)
  fresh : j∉u.heap.keys
  spine : Spine v.heap (joined r j)
  head : ∃ row,v.heap.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start (joined r j)
  resident : Contains v.heap (updated a r epoch j ord nav) (c.page z.1) slot
  source : NavigationRenewal.Source (Locate.addr post 0) (flags a r epoch) id fb post.tag v.heap
      (c.page z.1) (namedSide c l) a.header root nav
  sidecar : NavigationSidecar.At (Locate.addr post 0) (flags a r epoch) fb post.tag (Arena.project v.heap)
      (namedSide c l) side lo hi
  link : HierarchySeekMachine.Held (Arena.project v.heap) a.header 3 (.ptr side)
  ordinary : ord.length≤1+12*l.arity
  history : nav.length≤4+6*NavigationTraversal.count (namedSide c l).dir
  size : v.size+a.ordinary.length+a.history.length=u.size+1+ord.length+nav.length
  higher : NavigationCommit.higher v.heap (c.page z.1)=NavigationCommit.higher u.heap (c.page z.1)
  keep : Preserves (a.kept (c.page z.1) u.heap) ((updated a r epoch j ord nav).kept (c.page z.1) v.heap)

theorem splice_runs (p : Prepared c post epoch fb x z o a r u)
    (page : u.reg 45=.ptr (c.page z.1)) (arity_ : u.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ))
    (slot : ResidentFleet.Slot) (resident : Contains u.heap a (c.page z.1) slot)
    (room : z.2.arity<2*degree c.exponent) (cached : Cached epoch.tree.extents 1 z) :
    let es := entries c epoch x z o
    ∃v l j ord nav side b e root,fixed c epoch x z o=.one l ∧ l.arity=z.2.arity+1 ∧
      (namedSide c l)=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o) es (z.2.arity+1)).ret ∧
      fit.Runs u v (fitTime a r es (namedSide c l)) (fitSpace u.size a es (namedSide c l)) ∧
      Built c post epoch fb z a r l u v slot j ord nav side b e root := by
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
  obtain ⟨low,_,wired,bounds⟩ := refs p
  have spine := p.spine
  have head := p.head
  unfold Contains at resident
  rw [p.children] at resident spine head
  let src := u.base (R:=47) (K:=16)
  have h := NavigationSpliceRepack.splice_preserving_runs (Locate.addr post 0) (flags a r epoch)
    id (fun _ : ℕ => 0) src (c.page z.1) (lo c epoch x z o) es (z.2.arity+1)
    r.pre r.current r.rest r.one r.two a.ordinary a.history resident spine p.prior head
    page p.cursor p.first p.second arity_ pos low wired bounds
  dsimp only at h
  rw [packed] at h
  obtain ⟨v,j,ord,nav,side,b,e,root,run,ptr,absent,chain,start,res,source_,at_,_,
    link,small_,short,size,_,higher,keep⟩ := h
  have full := NavigationSpliceRepack.program.bank_runs (u.extra (R:=47) (K:=16)) run
  unfold src at full;rw [Store.extend_base] at full
  refine ⟨_,l,j,ord,nav,side,b,e,root,eq,arity,packed.symm,full,?_,absent,chain,start,res,
    source_,at_,link,?_,short,size,higher,?_⟩
  · change (v.extend (u.extra (R:=47) (K:=16))).reg (Fin.castAdd 16 45)=_
    simp only [Store.extend,Fin.addCases_left];exact ptr
  · rw [arity,←len];exact small_
  · unfold Layout.kept
    rw [p.children]
    exact keep

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
