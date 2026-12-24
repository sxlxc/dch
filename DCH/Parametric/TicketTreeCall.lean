module

public import DCH.Parametric.TicketTreeDetach
import Mathlib.Tactic

/-! Cost, frame, and result of the six-field dictionary. Only the owned
part grows. The statement includes the old and new physical ticket handles. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {h frame : ArenaRows} {d : Directory} {b : TicketBook} {p : Point}

theorem Local.empty {s : Full} (root_ : s.reg 0=.nil) (count : s.reg 16=.nil)
    (power : s.reg 17=.nil) :
    Local ∅ s TicketTree.empty TicketBook.empty :=
  ⟨empty_at _,.inl ⟨rfl,count,power⟩,root_⟩

open IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRetirement

structure Expanded (h k : ArenaRows) (d e : Directory) (head : Word) : Prop where
  live : h.keys⊆k.keys
  kept : ∀i∈h.keys,i∉d.area → k.lookup i=h.lookup i ∧ i∉e.area
  meta_ : ∀i∈h.keys,Arena.metadata (F:=4) k i=Arena.metadata h i
  fresh : ∃xs,Arena.Managed (F:=4) k xs ∧ xs.toFinset=k.keys \ h.keys ∧ head=Arena.front xs .nil

theorem Issued.expanded {s t : Full} {e : Directory} {k : ArenaRows}
    (out : Issued frame.keys s t d e b p)
    (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (eq : t.heap=k ∪ frame) (sep : k.Disjoint frame) :
    Expanded h k d e (t.reg 19) := by
  have old : h.keys⊆s.heap.keys := by rw [heap,Finmap.keys_union];exact Finset.subset_union_left
  have sub : h.keys⊆k.keys := by
    intro i hi
    have m := out.live (old hi)
    rw [eq,Finmap.keys_union] at m
    exact (Finset.mem_union.mp m).resolve_right (dis i hi)
  have rd (i) (hi : i∈h.keys) : s.heap.lookup i=h.lookup i := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_keys.mp hi)]
  have wr (i) (hi : i∈k.keys) : t.heap.lookup i=k.lookup i := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_keys.mp hi)]
  obtain ⟨xs,m,part,head⟩ := out.fresh
  have dom : xs.toFinset=k.keys \ h.keys := by
    rw [part,eq,heap,Finmap.keys_union,Finmap.keys_union]
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun x => ⟨x.1.resolve_right (fun y => x.2 (.inr y)),fun y => x.2 (.inl y)⟩,
      fun x => ⟨.inl x.1,not_or.mpr ⟨x.2,sep i x.1⟩⟩⟩
  refine ⟨sub,?_,?_,xs,Managed.move m ?_,dom,head⟩
  · intro i hi miss
    have inside : i∈(low s).heap.keys := by simpa [low] using old hi
    exact ⟨(wr i (sub hi)).symm.trans ((out.kept i (old hi) miss).trans (rd i hi)),
      (out.change.outside inside miss).2⟩
  · intro i hi
    simpa only [Arena.metadata,wr i (sub hi),rd i hi] using out.meta_ i (old hi)
  · intro i hi
    have mem := List.mem_toFinset.mpr hi
    rw [dom] at mem
    exact (wr i (Finset.mem_sdiff.mp mem).1).symm

structure Output (h frame : ArenaRows) (t : Full) (d : Directory)
    (b : TicketBook) (p : Point) (k : ArenaRows) (e : Directory) : Prop where
  union : t.heap=k ∪ frame
  apart : k.Disjoint frame
  expanded : Expanded h k d e (t.reg 19)
  bound : k.keys.card≤h.keys.card+2
  local_ : Local k t e b
  result : ∃ i∈e.ids,t.reg 18=.ptr i ∧ (Arena.project k).lookup i=some (payload (toLex p,b.tag p) (e.owner i))
  located : ∃ i∈e.ids,t.reg 18=.ptr i ∧ e.read (.ptr i)=(toLex p,b.tag p)
  stable : ∀i∈d.ids,e.read (.ptr i)=d.read (.ptr i)
  linked : ∀i∈d.ids,e.owner i=d.owner i
  survives : ∀i∈d.ids,i∈e.ids ∧ (Arena.project k).lookup i=(Arena.project h).lookup i

theorem call (s : Full) (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (local_ : Local h s d b) (x : s.reg 6=.scalar p.1) (y : s.reg 13=.scalar p.2) (start : s.reg 19=.nil) :
    ∃ t k e,issue.Runs s t (41+18*cost d) (s.size+2) ∧ Output h frame t d (b.intern p).ret p k e := by
  obtain ⟨t,e,go,out⟩ := issue_runs (local_.attach heap dis) x y start
  have same (i) (hi : i∈frame.keys) : t.heap.lookup i=frame.lookup i := by
    have a := local_.attach heap dis
    rw [out.kept i (a.active hi) (Finset.disjoint_left.mp a.isolated hi),heap,Finmap.lookup_union_right (fun m => dis i m hi)]
  let k := localRows t.heap frame
  obtain ⟨eq,sep,rep⟩ := out.ready.detach same
  refine ⟨t,k,e,go,eq,sep,out.expanded heap dis eq sep,?_,rep,?_,?_,out.change.stable,out.change.linked,?_⟩
  · have size := go.output_size
    unfold Store.size at size
    rw [eq,heap,split_size sep,split_size dis] at size
    change (localRows t.heap frame).keys.card≤_
    omega
  · obtain ⟨i,m,w,r⟩ := out.answer.located
    exact ⟨i,m,w.2.2,(rep.model.rows i m).trans (by rw [Directory.row,r])⟩
  · obtain ⟨i,m,w,r⟩ := out.answer.located
    exact ⟨i,m,w.2.2,r⟩
  · intro i hi
    have new_ := out.change.grows hi
    refine ⟨new_,?_⟩
    rw [rep.model.rows i new_,local_.model.rows i hi,Directory.row,Directory.row,
      out.change.stable i hi,out.change.linked i hi]

end DCH.Parametric.Outer.Catalog.TicketTree
