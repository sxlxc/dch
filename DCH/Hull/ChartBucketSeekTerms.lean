module

public import DCH.Hull.ChartBucketSeekDuplicate
import Mathlib.Tactic

/-! Identify the terminal seat and the real parent chain selected
by a descent. All leaf-pointer obligations here are structural and
independent of the key that will subsequently be inserted. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf powers)
open BucketMemory.Native.Historical (Preserves)
open HierarchySeekMachine (descent)
open PairPage (Child Seat)
open scoped Classical

def aim (c : Config) (x : Leaf) : (k : ℕ) → Sentinels.Symbolic.Tree k → Child
  | 0,t => t
  | k+1,t => aim c x k (t.2.dir.seek (powers c.tag) (.key x.atom) []).ret.1.entry.data

def Terms (c : Config) (h : Rows 6) (fb : Row) : (k : ℕ) → Sentinels.Symbolic.Tree k → Prop
  | 0,t => ∃l,Seat c h fb t l
  | k+1,t => Well k (Terms c h fb k) t.2.dir

variable {c : Config} {h q : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m : Fleet} {i : ℕ} {x : Leaf} {t : Sentinels.Symbolic.Tree k}

theorem hit_seat (term : Terms c h fb k t) (x : Leaf) : ∃l,Seat c h fb (aim c x k t) l := by
  induction k with
  | zero => exact term
  | succ k ih =>
    rw [Terms] at term
    exact ih (retrace (powers c.tag) x term []).1

theorem aim_named (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree k) :
    (descent (Key.named c.tag x) k (tree c k t) []).1=PairPage.name c (aim c x k t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have named := Page.seek_named c.tag (treeNamed c.tag k) x t.2.dir []
    simp only [List.map_nil] at named
    simp only [aim,tree,treeNamed,descent,Sentinels.Symbolic.RecordKeys.Store.named,named,Page.Focus.named,Item.named]
    rw [descent_leaf _ _ _ (_::_) []]
    exact ih _

theorem order_aim (c : Config) (x : Leaf) (k) (t : Sentinels.Symbolic.Tree k) :
    order c x k t=order c x 0 (aim c x k t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [order_node,aim];exact ih _

theorem seat_read {y : Child} {l} (seat : Seat c h fb y l) :
    ∃r d,h.lookup (c.page y.1)=some r ∧ r 3=.ptr d ∧ PageEditMachine.Ref (Locate.addr c 0)
      (Arena.project h) (.tip (PairPage.item c y)) d := by
  have bound := seat.tip (Locate.addr c 0) (fun _ => l) rfl rfl
  obtain ⟨row,d,pg,arg,ref⟩ := bound.indexed _ List.mem_cons_self
  obtain ⟨v,rd,rfl⟩ := LeafPage.Numeric.physical pg
  exact ⟨_,d,rd,arg,ref⟩

local notation "p" => NavigationRoute.port
def frames (c : Config) (x : Leaf) (k) (t : Sentinels.Symbolic.Tree k) :=
  (descent (Key.named c.tag x) k (tree c k t) []).2

structure Arrived (c : Config) (k : ℕ) (t : Sentinels.Symbolic.Tree k) (x : Leaf) (i : ℕ)
    (s u : Full) : Prop where
  page : u.reg (p 20)=.ptr (c.page (aim c x k t).1)
  key : u.reg (p 22)=.ptr i
  compare : u.reg (p 2)=.scalar (Perturb.Sparse.Physical.encode (order c x k t))
  stack : HierarchySeekMachine.Stack (Locate.addr c) (Arena.project u.heap) (u.reg (p 28)) (frames c x k t)
  headers : HierarchySeekMachine.Headers.Chain (Locate.addr c) (Arena.project u.heap)
    (insert (Registry.Native.fresh s.heap) s.heap.keys) (u.reg (p 28)) (frames c x k t)
  degree : u.reg (p 26)=s.reg (p 26)
  before : Preserves s.heap u.heap
  trash : ∃ids,Arena.Managed (F:=4) u.heap ids ∧ ids.length=count c x k t ∧
    u.reg (p 32)=Arena.front ids .nil ∧ u.reg (p 35)=.nil ∧
    u.reg (p 23)=.ptr (Registry.Native.fresh s.heap) ∧
    ids.toFinset=u.heap.keys\(insert (Registry.Native.fresh s.heap) s.heap.keys) ∧
    Registry.Native.fresh s.heap∈u.heap.keys

theorem arrive {s u : Full} {z : Sentinels.Symbolic.Tree (k+1)}
    (done : Decided c fb k z x i s u) : Arrived c (k+1) z x i s u := by
  obtain ⟨v,path,heap,reg,head,zero⟩ := done.trace
  obtain ⟨a,_,ids,top,found⟩ := path.path
  refine ⟨?_,(reg 22 (by decide)).trans found.query,done.sign,?_,?_,
    (reg 26 (by decide)).trans (found.degree.trans top.degree),by rw [heap];exact path.previous,
    ids,by rw [heap];exact found.managed,found.count,head.trans found.head,zero.trans found.null,
    (reg 23 (by decide)).trans (found.saved.trans top.save),?_,?_⟩
  · have page := found.page
    rw [aim_named] at page
    exact (reg 20 (by decide)).trans page
  · rw [heap,show u.reg (p 28)=v.reg (pin 28) from reg 28 (by decide)]
    exact found.stack
  · rw [heap,show u.reg (p 28)=v.reg (pin 28) from reg 28 (by decide)]
    have chain := found.headers
    rw [top.heap,Registry.Native.addKey] at chain
    exact chain
  · rw [heap,found.rows,top.heap,Registry.Native.addKey];rfl
  · rw [heap];apply Payload.kept found.kept
    rw [top.heap,Registry.Native.addKey]
    exact Finset.mem_insert_self ..

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
