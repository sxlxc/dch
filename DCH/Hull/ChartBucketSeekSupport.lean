module

public import DCH.Hull.ChartBucketFirstKeys
import Mathlib.Tactic

/-! The newly registered terminal can be used in any parent whose
retirement set is disjoint from the input key archive. This fact
uses the actual allocations. It avoids assuming a ready descriptor
on the heap after an enclosing page has been retired. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Key)
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open LeafPage (Available Made data)
open scoped Classical

def Supported (tag : Point→ℕ) (fb : LeafPage.Record) (x : Leaf) (r i : ℕ) (h q k : Rows 6) :=
  ∃l,∀d z : Rows 6,Preserves d q → SideAt fb tag d i (.key (Key.named tag x)) →
    Preserves d z → (∀j,j∉h.keys → z.lookup j=k.lookup j) →
    Available tag fb z x r l

variable {c : Config} {epoch : Epoch} {m : Fleet} {q h k h' k' : Rows 6}
    {fb : LeafPage.Record} {i r l e a n w d : ℕ} {x : Leaf} {v : LeafPage.Row}

theorem support {book : Enrol.Book}
    (rd : q.lookup i=some v) (made : Made h k v l e a r)
    (tip : LeafPage.Tip.Built k h' (Key.named c.tag x) (LeafPage.page a) r n w d)
    (add : Enrol.Added c epoch.tree.fresh r h' k' epoch.db book (LeafPage.decorated a d)) :
    Supported c.tag fb x r i h q k' := by
  refine ⟨l,?_⟩
  intro source z prior input fromQ fromNew
  have distinct := made.apart
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  have keep (j) (mem : j∈[n,w,d]) : z.lookup j=h'.lookup j := by
    have missing := tip.fresh j mem
    have off : j≠r := fun eq => missing (eq ▸ Finmap.mem_of_lookup_eq_some made.node)
    have fresh : j∉h.keys := fun value => missing (Payload.kept made.earlier value)
    rw [fromNew j fresh]
    apply add.same _ _ off
    rw [tip.keys]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    simp only [Finset.mem_insert]
    tauto
  have old_ (j) (mem : j∈[l,e,a]) (live : j∈k.keys) (off : j≠r) : z.lookup j=k.lookup j := by
    have new_ := made.fresh j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at *;tauto)
    rw [fromNew j new_,add.same j _ off,tip.same j live off]
    rw [tip.keys]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem live))
  have clone := (old_ l (by simp) (Finmap.mem_of_lookup_eq_some made.clone) distinct.1.2.2).trans made.clone
  have side := (old_ e (by simp) (Finmap.mem_of_lookup_eq_some made.limits) distinct.2.1.2).trans made.limits
  have header := (old_ a (by simp) (Finmap.mem_of_lookup_eq_some made.heap) distinct.2.2.1).trans made.heap
  have node := (fromNew r (made.fresh r (by simp))).trans add.back
  obtain ⟨_,_,_,sourceRead,_⟩ := input.1
  obtain ⟨row,sourceAt,_⟩ := LeafPage.Numeric.physical sourceRead
  obtain rfl := Option.some.inj ((prior _ _ sourceAt).symm.trans rd)
  obtain ⟨key,closed⟩ := LeafPage.clone_correct input sourceAt fromQ clone
  refine ⟨?_,closed⟩
  intro α addr slot p site arg_
  constructor
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    change ∃v j,(Arena.project z).lookup (addr p)=some v ∧ v 3=.ptr j ∧ _
    rw [site]
    exact ⟨_,d,data node,rfl,tip.ref_after keep addr p site⟩
  · change ∃j b t,Sentinels.Symbolic.RecordKeys.HierarchySeekMachine.Held _ (addr p) 1 (.ptr j) ∧
      Sentinels.Symbolic.RecordKeys.HierarchySeekMachine.Held _ j 3 (.ptr b) ∧
      Sentinels.Symbolic.RecordKeys.HierarchySeekMachine.Held _ b 2 (.ptr (slot p)) ∧
      Sentinels.Symbolic.RecordKeys.HierarchySeekMachine.Held _ b 3 (.ptr t) ∧
      Sentinels.Symbolic.RecordKeys.PageKeyMachine.CutAt _ _ (slot p) _ ∧ _
    rw [site,arg_]
    exact ⟨a,e,l,⟨_,data node,rfl⟩,⟨_,data header,rfl⟩,⟨_,data side,rfl⟩,⟨_,data side,rfl⟩,
      key.1,key.1,key.2,key.2⟩

theorem supported_runs (s : Registry.Native.Mem) (old : Archive c s.heap m epoch q fb)
    (unused : ¬c.active epoch.tree.fresh) (ptr : s.reg 1=.ptr i)
    (arg : SideAt fb c.tag q i (.key (Key.named c.tag x))) :
    ∃t r,LeafPage.program.Runs s t 147 (s.size+11) ∧ t.reg 0=.ptr r ∧
      Supported c.tag fb x r i s.heap q t.heap := by
  obtain ⟨_,_,_,rd,_⟩ := arg.1
  obtain ⟨row,hit,_⟩ := LeafPage.Numeric.physical rd
  obtain ⟨v,l,e,a,r,first,page_,key,made⟩ := LeafPage.allocate_runs s ptr (old.reads _ _ hit)
  have held := arg.mono (h:=q) (k:=v.heap) (fun j row rd => made.earlier _ _ (old.reads _ _ rd))
  obtain ⟨u,n,w,d,second,dest,_,tip⟩ := LeafPage.Tip.program_runs v _ key held.1 page_ made.node
  have keep : Preserves s.heap u.heap := by
    intro j val h
    have live := made.earlier _ _ h
    have ne : j≠r := fun eq => made.fresh r (by simp) (eq ▸ Finmap.mem_of_lookup_eq_some h)
    exact (tip.same j (Finmap.mem_of_lookup_eq_some live) ne).trans live
  have before := LeafPage.lift_archive old keep
  have free : r∉BucketMemory.Native.storage c.registry :=
    fun h => (made.vacant old.index).free (Finset.mem_union_right _ h)
  obtain ⟨t,b,third,add,root⟩ := Enrol.register_runs (c:=c) (db:=epoch.db) u
    before.index.joint.registry before.index.joint.closed unused free _ tip.resident dest
  have all := Routine.seq_runs 13 (Routine.seq_runs 13 first second) third
  have sz := first.output_size
  have su := second.output_size
  exact ⟨t,r,all.mono (by decide) (by omega),root,support (epoch:=epoch) hit made tip add⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
