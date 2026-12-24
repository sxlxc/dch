module

public import DCH.Parametric.TicketTreeEnlarge
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Install a fresh point in the directory. Balancing the search path
preserves every immutable row and every caller-owned record. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


structure Change (h k : Rows) (d e : Directory) : Prop where
  grows : d.ids⊆e.ids
  stable : ∀ i∈d.ids, e.read (.ptr i)=d.read (.ptr i)
  linked : ∀i∈d.ids,e.owner i=d.owner i
  kept : ∀i∉names d.tree,i∈h.keys → k.lookup i=h.lookup i ∧ i∉names e.tree
  extra : ∀i∈h.keys,i∉d.ids → i∉e.ids

theorem Change.refl (h : Rows) (d : Directory) : Change h h d d :=
  ⟨Finset.Subset.refl _,fun _ _ => rfl,fun _ _ => rfl,fun _ m _ => ⟨rfl,m⟩,fun _ _ => id⟩

variable {h : Rows} {d : Directory} {b : TicketBook}

def toll (d : Directory) := pointProbe.insertionRate*(d.tree.depth+1)

theorem At.publish (at_ : At h d b) {a : ℕ} (free : a∉h.keys)
    (s : Mem) (p : Point) (payload : s.reg 5=.ptr a)
    (heap : s.heap=h.insert a (encode (toLex p,b.next)))
    (rt : s.reg 0=root d.tree) (input : args (s.reg 6) (s.reg 13) (toLex p)) :
    ∃ t e, pointProbe.insertion.Runs s t (toll d) (s.size+1) ∧ t.reg 0=root e.tree ∧
      At t.heap e (b.push p) ∧ Change h t.heap d e ∧ a∈e.ids ∧
      e.read (.ptr a)=(toLex p,b.next) := by
  let v := (toLex p,b.next)
  let f := d.add a v
  have index : pointProbe.Index (Prod.fst ∘ f.read) f.ids s.heap d.tree := by
    rw [heap];exact at_.enlarge free v
  have stored : Records s.heap f := by rw [heap];exact at_.records free v
  have member : a∈f.ids := Finset.mem_insert_self ..
  have entry : f.read (.ptr a)=v := Function.update_self ..
  have arg : pointProbe.arg (s.reg 6) (s.reg 13) ((Prod.fst ∘ f.read) (s.reg 5)) := by
    rw [payload,Function.comp_apply,entry];exact input
  obtain ⟨t,x,eq,go,ptr,next_,kept,apart⟩ :=
    pointProbe.insertion_runs s index rt ⟨a,member,payload⟩ arg
  let e := {f with tree := changed d.tree x (Prod.fst ∘ f.read)}
  have model : contents e.read e.tree=(b.push p).index.1 := by
    change contents f.read (changed d.tree x (Prod.fst ∘ f.read))=(LineMap.write _ _ _).ret.1
    rw [contents_changed,eq,payload,entry,show contents f.read d.tree=b.index.1 from
      at_.contents_add free v,(LineMap.write_ok ..).1]
    rfl

  have count : e.ids.card=(b.push p).next := by
    change (insert a d.ids).card=b.next+1
    rw [Finset.card_insert_of_notMem (show a∉d.ids from fun m => free (at_.resident m)),at_.count]
  refine ⟨t,e,go,ptr,⟨next_,model,?_,count⟩,⟨Finset.subset_insert ..,
    fun _ m => at_.agree free v m,?_,?_,?_⟩,member,entry⟩
  · intro i hi
    exact (kept i (Finset.disjoint_left.mp index.disjoint hi)
      (Finmap.mem_of_lookup_eq_some (stored i hi))).trans (stored i hi)
  · intro i m
    exact Function.update_of_ne (show i≠a from fun eq => free (eq ▸ at_.resident m)) ..
  · intro i ne live
    have diff : i≠a := fun eq => free (eq ▸ live)
    have same : s.heap.lookup i=h.lookup i := by rw [heap,Finmap.lookup_insert_of_ne _ diff]
    have inS : i∈s.heap.keys := by
      obtain ⟨w,rd⟩ := Finmap.mem_iff.mp live
      exact Finmap.mem_of_lookup_eq_some (same.trans rd)
    exact ⟨(kept i ne inS).trans same,apart i ne inS⟩
  · intro i live out hi
    exact (Finset.mem_insert.mp hi).elim (fun eq => free (eq ▸ live)) out

end DCH.Parametric.Outer.Catalog.TicketTree
