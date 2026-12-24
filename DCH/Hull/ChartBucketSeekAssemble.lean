module

public import DCH.Hull.ChartBucketSeekWire
import Mathlib.Tactic

/-! The old editable representation and a real descent provide the
complete native input of the first parent. In particular the caller
does not supply lists bracketing the insertion, the new bounds or
either descriptor register. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves)
open NavigationChildren (Cell)
open NavigationOverflow (sequence)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open PairPage (Named)
open scoped Classical

def arg (c : Config) (epoch : Epoch) (x : Leaf) := PairPage.item c (epoch.tree.fresh+1,x)
def lo (c : Config) (epoch : Epoch) (x : Leaf) (z : Parent) (o : Ordering) :=
  left o (focusAt c z x).entry (arg c epoch x)
def hi (c : Config) (epoch : Epoch) (x : Leaf) (z : Parent) (o : Ordering) :=
  right o (focusAt c z x).entry (arg c epoch x)

structure Splice where
  pre : List Cell
  current : Cell
  rest : List Cell
  one : ℕ
  two : ℕ
  loc : ℕ

def Splice.children (r : Splice) := r.pre++r.current::r.rest
def Splice.descriptors (r : Splice) := r.pre.map Cell.descriptor++r.one::r.two::r.rest.map Cell.descriptor

structure Prepared (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent) (o : Ordering)
    (a : Layout) (r : Splice) (u : Split.Log.Mem) : Prop where
  children : a.children=r.children
  budget : a.ordinary.length+a.history.length≤5+30*z.2.arity
  resident : ∃v n,NavigationRepack.Resident (externalHeap u.heap a.children) (c.page z.1) a.descriptor a.header v n
    a.ordinary a.history
  spine : NavigationChildren.Spine u.heap a.children
  head : ∃row,u.heap.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start a.children
  prior : ∀j∈r.pre,j.descriptor≠r.current.descriptor
  length : (sequence (focusAt c z x) (lo c epoch x z o) (hi c epoch x z o)).length=z.2.arity+1
  cursor : u.reg 0=.ptr r.current.descriptor
  first : u.reg 1=.ptr r.one
  second : u.reg 2=.ptr r.two
  low : Wire post (a.kept (c.page z.1) u.heap) fb (slots a.slot (epoch.tree.fresh+1) r.loc)
    r.one (lo c epoch x z o)
  high : Wire post (a.kept (c.page z.1) u.heap) fb (slots a.slot (epoch.tree.fresh+1) r.loc)
    r.two (hi c epoch x z o)
  wired : List.Forall₂ (Wire post (a.kept (c.page z.1) u.heap) fb (slots a.slot (epoch.tree.fresh+1) r.loc))
    r.descriptors (sequence (focusAt c z x) (lo c epoch x z o) (hi c epoch x z o))

variable {c post : Config} {q q' : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m b : Fleet} {i : ℕ} {x : Leaf} {t : Sentinels.Symbolic.Tree (k+1)} {s v : Full}
    {u : Split.Log.Mem} {extra : Fin 16→Word} {a : Layout}

theorem unique {cs xs : List Cell} {j : Cell} (one : ((cs++j::xs).map Cell.descriptor).Nodup) :
    ∀p∈cs,p.descriptor≠j.descriptor := by
  intro p mem eq
  rw [List.map_append,List.map_cons,List.nodup_append] at one
  exact one.2.2 p.descriptor (List.mem_map_of_mem mem) j.descriptor List.mem_cons_self eq

theorem assemble_in {base result : Rows 6} (entry : Entered c epoch fb q m k t x i s v post b q')
    (back : Returned c x k t (take v extra) u) (unused : ¬c.active (epoch.tree.fresh+1))
    {source : Rows 6} (prior_ : Preserves source q)
    (input : BucketMemory.Native.Historical.SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (old : Table c base source fb (bottom c x k t) a)
    (priorRows : Preserves base s.heap) (before : Preserves base result)
    (after : Preserves result v.heap)
    (freshRows : ∀j,j∉s.heap.keys → result.lookup j=v.heap.lookup j) :
    ∃r,Prepared c post epoch fb x (bottom c x k t) (order c x (k+1) t) a r ⟨u.reg,result⟩ := by
  let z := bottom c x k t
  let o := order c x (k+1) t
  let addr := c.page z.1
  let f := focusAt c z x
  let index := epoch.tree.fresh+1
  obtain ⟨mid,_,found,made⟩ := entry.steps
  obtain ⟨_,_,leaf,_,_⟩ := made.fresh
  have keep := a.mono addr before
  have ext_ : Extension c post (a.kept addr base) (a.kept addr result) index :=
    ⟨leaf.tag,leaf.address,unused,keep⟩
  obtain ⟨l,use⟩ := made.support
  have supported : LeafPage.Available c.tag fb (a.kept addr result) x (post.page index) l := by
    apply use source _ prior_ input
    · exact fun j row hit => keep j row (old.keys _ _ hit)
    · intro j new_
      have free : j∉a.mask addr := fun hit => new_ (Payload.kept found.before (Payload.kept priorRows (old.live _ hit)))
      rw [a.outside _ _ free,freshRows j (fun mem => new_ (Payload.kept found.before mem))];rfl
  obtain ⟨pre,p,rest,eq,lt,hit,rt⟩ := cut old x
  obtain ⟨d,e,row,added,rd,first,rv,second,target,lower,upper⟩ := made.ordered
  have query : f.entry.data.1=(aim c x (k+1) t).1 := (congrArg Prod.fst back.focus).symm
  have cursor : p.descriptor=d := by
    apply owner (h:=a.kept addr base) (k:=v.heap)
      (show Extension c post (a.kept addr base) v.heap index from
        ⟨leaf.tag,leaf.address,unused,fun j row h => entry.preserved _ _ (priorRows _ _ (a.subset _ _ _ _ h))⟩)
      hit query
    exact ⟨_,LeafPage.data rd,first⟩
  have fresh : Wire post (a.kept addr result) fb (slots a.slot index l) e (arg c epoch x) := by
    apply new_wire (h:=v.heap) leaf.tag x supported (fun i row rd => after _ _ (a.subset _ _ i row rd))
    exact ⟨_,LeafPage.data rv,second⟩
  have previous : Wire post (a.kept addr result) fb (slots a.slot index l) d f.entry := by
    rw [←cursor];exact extend ext_ hit
  obtain ⟨one,two⟩ := wire_both o previous fresh
  let r : Splice := ⟨pre,p,rest,older o d e,newer o d e,l⟩
  have wire : List.Forall₂ (Wire post (a.kept addr result) fb (slots a.slot index l))
      r.descriptors (sequence f (lo c epoch x z o) (hi c epoch x z o)) :=
    List.rel_append (extend_list ext_ lt) (.cons one (.cons two (extend_list ext_ rt)))
  obtain ⟨image,n,res⟩ := old.resident
  obtain ⟨header,read,link⟩ := old.head
  have nd := old.distinct
  rw [eq] at nd
  have measured := old.measured
  rw [eq] at measured
  have budget : a.ordinary.length+a.history.length≤5+30*z.2.arity := by
    have ordinary : a.ordinary.length≤1+12*z.2.arity := old.ordinary
    have history : a.history.length≤4+6*NavigationTraversal.count (store c z).dir := old.history
    have nodes := NavigationCanonical.measured (store c z).dir
    have num : (PageCollectMachine.items (store c z).dir).length=z.2.arity :=
      old.alignment.length_eq.symm.trans old.measured
    rw [num] at nodes
    clear * - ordinary history nodes
    omega
  refine ⟨r,eq,budget,⟨image,n,NavigationSpliceRepack.lift res (NavigationSpliceRepack.hide before _)⟩,
    Split.Log.spine old.spine before,⟨header,before _ _ read,link⟩,unique nd,?_,?_,?_,?_,one,two,wire⟩
  · have len := wire.length_eq
    simp only [r,Splice.descriptors,List.length_append,List.length_map,List.length_cons] at len measured
    rw [←len]
    omega
  · change u.reg 0=.ptr p.descriptor
    rw [cursor];exact (back.keep 0 (by decide)).trans ((take_reg v extra 0).trans target)
  · exact (back.keep 1 (by decide)).trans ((take_reg v extra 1).trans lower)
  · exact (back.keep 2 (by decide)).trans ((take_reg v extra 2).trans upper)

theorem assemble (entry : Entered c epoch fb q m k t x i s v post b q')
    (back : Returned c x k t (take v extra) u) (unused : ¬c.active (epoch.tree.fresh+1))
    {source : Rows 6} (prior_ : Preserves source q)
    (input : BucketMemory.Native.Historical.SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (old : Table c s.heap source fb (bottom c x k t) a) :
    ∃r,Prepared c post epoch fb x (bottom c x k t) (order c x (k+1) t) a r u := by
  have heap : u.heap=v.heap := back.heap
  have before : Preserves s.heap u.heap := heap.symm ▸ entry.preserved
  exact assemble_in entry back unused prior_ input old (fun _ _ rd => rd) before
    (fun _ _ rd => heap ▸ rd) (fun _ _ => by rw [heap])

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
