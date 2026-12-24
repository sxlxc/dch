module

public import DCH.Hull.ChartBucketWrite
import Mathlib.Tactic

/-! A write preserves all historical keys and the sidecars that describe
the extents of the current pages. The resulting canonical lists carry
the endpoint witnesses needed by the native split reclassification. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (SideAt Endpoints Preserves archive)
open scoped Classical

structure Archive (c : Config) (h : Rows 6) (m : Fleet) (epoch : Epoch) (q : Rows 6) (fb : Row) : Prop where
  index : At c h m epoch
  dense : ∀u,¬epoch.db.links.dirty u
  fallback : fb.Valid c.tag
  reads : Preserves q h
  apart : Disjoint q.keys (c.area m)
  endpoints : ∀j,epoch.db.links.canonical.owner j≠none →
    Endpoints c.registry c.extra fb c.tag q (names c.tag epoch.bounds) j
  limits : ∀u,c.active u →
    let site := Site.named c.tag (epoch.tree.extents u)
    ∃base side row l r,h.lookup (m (c.page u)).header=some base ∧ base 3=.ptr side ∧
      q.lookup side=some row ∧ row 2=.ptr l ∧ row 3=.ptr r ∧
      SideAt fb c.tag q l (.key site.lo) ∧ SideAt fb c.tag q r (.key site.hi)

variable {c : Config} {h q : Rows 6} {m : Fleet} {epoch : Epoch} {fb : Row} {i : ℕ}

theorem Archive.split_keys (a : Archive c h m epoch q fb) (j : ℕ)
    (present : epoch.db.links.canonical.owner j≠none) :
    c.line j ∧ Endpoints c.registry c.extra fb c.tag (archive c.registry h) (names c.tag epoch.bounds) j := by
  have live : c.line j := by
    by_contra neg
    exact present (Registry.Native.unused_owner (k:=.canonical) a.index.joint.registry neg)
  refine ⟨live,(a.endpoints j present).mono ?_⟩
  intro r row rd
  have ext_ := Finset.disjoint_left.mp a.apart (Finmap.mem_of_lookup_eq_some rd)
  have no : r∉c.registry.areaAll := fun hit =>
    ext_ (Finset.mem_union_right _ (Finset.mem_union_right _ hit))
  simp [archive,Arena.clearedRows_lookup,no,a.reads r row rd]

def PairAt (q : Rows 6) (fb : Row) (tag : Point→ℕ) (low high : Word) (x y : Key) :=
  ∃a b,low=.ptr a ∧ high=.ptr b ∧ SideAt fb tag q a (.key x) ∧ SideAt fb tag q b (.key y)

theorem Archive.extent (a : Archive c h m epoch q fb) (u : ℕ) (active : c.active u)
    (z : Placement) (low high : Word) (keys : PairAt q fb c.tag low high z.lo z.hi) :
    Extent c epoch u z h low high := by
  obtain ⟨l,r,left,right,x,y⟩ := keys
  obtain ⟨head,rd,ref⟩ := a.index.joint.labels.heads u active
  obtain ⟨page,pg,hdr,_⟩ :=
    (a.index.joint.fleet.slots _ (a.index.joint.allocated u active)).ports
  obtain ⟨base,side,row,lo,hi,hd,sk,lk,lt,rt,mn,mx⟩ := a.limits u active
  exact ⟨fb,l,r,lo,hi,head,page,_,base,side,row,a.fallback,left,right,rd,ref,pg,hdr,hd,sk,
    a.reads _ _ lk,lt,rt,x.mono a.reads,y.mono a.reads,mn.mono a.reads,mx.mono a.reads⟩

namespace Write

/-- The two endpoints of the replacement chunk are distinct arguments
from the proposed active interval used for the containment test. -/
def Handles (c : Config) (q : Rows 6) (fb : Row) (s : Mem) : Request → Prop
  | none => s.reg (arg 1)=.nil ∧ s.reg (aux 3)=.nil ∧ s.reg (aux 4)=.nil
  | some v =>
    let z := Placement.named c.tag v.placement
    c.active z.node ∧ s.reg (arg 1)=.ptr (c.registry.nodes.address (.head z.node)) ∧
    PairAt q fb c.tag (s.reg (arg 2)) (s.reg (arg 3)) z.lo z.hi ∧
    PairAt q fb c.tag (s.reg (aux 3)) (s.reg (aux 4)) (Key.named c.tag v.chunk.1) (Key.named c.tag v.chunk.2)

variable {s t : Mem} {b : Fleet} {d : Request} {k N : ℕ}

private theorem endpoints_after (a : Archive c s.heap m epoch q fb) (keys : Handles c q fb s d)
    (done : Completed N c s t m b epoch (written c epoch i d) i d k) (j : ℕ)
    (present : (written c epoch i d).db.links.canonical.owner j≠none) :
    Endpoints c.registry (nextConfig c s i).extra fb c.tag q (names c.tag (bounds epoch i d)) j := by
  rw [done.canonical] at present
  by_cases diff : j=i
  · subst j
    rw [Function.update_self] at present
    cases d with
    | none => exact (present rfl).elim
    | some v =>
      obtain ⟨_,_,_,x,y,left,right,lo,hi⟩ := keys
      refine ⟨x,y,?_,?_,?_,?_⟩
      · simp [nextConfig,Config.publish,left]
      · simp [nextConfig,Config.publish,right]
      · simpa [names,bounds] using lo
      · simpa [names,bounds] using hi
  · rw [Function.update_of_ne diff] at present
    obtain ⟨x,y,left,right,lo,hi⟩ := (a.endpoints j present).keys
    refine ⟨x,y,?_,?_,?_,?_⟩
    · simp [nextConfig,Config.publish,diff,left]
    · simp [nextConfig,Config.publish,diff,right]
    · simpa [names,bounds,diff] using lo
    · simpa [names,bounds,diff] using hi

theorem Completed.archived (done : Completed N c s t m b epoch (written c epoch i d) i d k)
    (a : Archive c s.heap m epoch q fb) (keys : Handles c q fb s d) :
    Archive (nextConfig c s i) t.heap b (written c epoch i d) q fb := by
  have outside (j) (hj : j∈q.keys) := Finset.disjoint_left.mp a.apart hj
  have live (j) (hj : j∈q.keys) : j∈s.heap.keys := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hj
    exact Finmap.mem_of_lookup_eq_some (a.reads _ _ rd)
  refine ⟨done.ready,done.dense a.dense,a.fallback,?_,?_,endpoints_after a keys done,?_⟩
  · intro j row rd
    have hj := Finmap.mem_of_lookup_eq_some rd
    exact (done.transition.frame.rows j (live j hj) (outside j hj)).trans (a.reads _ _ rd)
  · exact Finset.disjoint_left.mpr fun j hj =>
      done.transition.frame.free (live j hj) (outside j hj)
  · intro u hu
    obtain ⟨base,side,row,l,r,rd,addr,ref,lo,hi,vl,vr⟩ := a.limits u hu
    have used := a.index.joint.allocated u hu
    obtain ⟨new,read_,_⟩ := (done.ready.joint.fleet.slots (c.page u) used).header
    have same := done.transition.extents (c.page u) used
    rw [done.transition.headers] at read_
    rw [read_,rd] at same
    have port := congrArg Prod.fst (Option.some.inj same)
    refine ⟨new,side,row,l,r,?_,port.trans addr,ref,lo,hi,vl,vr⟩
    rw [done.transition.headers]
    exact read_

end Write
end DCH.Primal.Physical.ChartIndex.Buckets
