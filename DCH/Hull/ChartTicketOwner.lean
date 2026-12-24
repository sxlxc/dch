module

public import DCH.Hull.ChartTicketInsert
public import DCH.Parametric.TicketTreeExponent
public import DCH.Machine.Call
import Mathlib.Tactic

/-! The actual add routine places the ticket address in field four of its returned roster row. Uniqueness identifies the output even under a different time allowance. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {opsM : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec opsM rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {v : Roster.Image a} {h k frame : Rows 6}
  {d e : TicketTree.Directory} {p : Point} {addr : Address → ℕ}


theorem same_output {R F : ℕ} {P : Routine R F} {s u t : Store R F} {x y b n : ℕ}
    (a : P.Runs s u x y) (z : P.Runs s t b n) : u=t := by
  obtain ⟨i,rfl,c,_⟩ := a.call
  obtain ⟨j,rfl,f,_⟩ := z.call
  exact congrArg P.memory (c.unique f).1


structure Uptake (h k : Rows 6) (was now : List ℕ) (d e : TicketTree.Directory) : Prop where
  outside : ∀i∈h.keys,i∉d.area → i∉was → k.lookup i=h.lookup i ∧ i∉e.area ∧ i∉now
  tickets : ∀i∈d.ids,i∈e.ids ∧ e.coord i=d.coord i ∧
    ∀r,h.lookup i=some r → ∃u,k.lookup i=some u ∧ u 4=r 4

theorem Wiring.add_ticket (W : Wiring K) (s : Memory K 6) (union : s.heap=h ∪ frame)
    (dis : h.Disjoint frame) (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope)
    (p : Point) (big room fresh) (arg : Argument s p) {t : Memory K 6} {x y : ℕ}
    (run : W.add.Runs s t x y) :
    let b := (a.add p big room fresh).ret
    ∃k z idx e i r l row,t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      W.Entry b z idx e b.book ⟨t.extra,k⟩ scope ∧ Uptake h k v.live z.live d e ∧ t.reg (port 6)=.ptr i ∧
      k.lookup i=some r ∧ r 4=.ptr l ∧ l∈e.ids ∧ e.coord l=p ∧
      k.lookup l=some row ∧ row 3=.scalar (Perturb.serialExponent 3 (b.book.tag p)) := by
  obtain ⟨m,g,e,xs,go,eq,sep,ready,ext_,held,arg',ticket,active,ptr,coord⟩ :=
    W.issue_runs s union dis ok p arg
  obtain ⟨⟨r,read⟩,miss⟩ := ready.indexed.locate active
  obtain ⟨u,k,z,step,heap,apart,bound⟩ := Roster.bound_insert_runs W.distinct m p big room fresh
    eq sep ready.mounted arg' ptr read miss
  have full := Routine.seq_runs (port 0) go step
  have same : t=u := same_output run full
  subst t
  have index := ready.indexed.insert eq active coord read bound
  obtain ⟨row,lk,power⟩ := index.index.exponent index.unique (i:=ticket) active coord
  obtain ⟨cell,rd,link⟩ := bound.owner
  refine ⟨k,z,_,_,_,cell,ticket,row,heap,apart,⟨bound.mounted,index,
    W.local_move ready.book index.index rfl rfl bound.kept⟩,⟨?_,?_⟩,bound.address,rd,link,
    active,coord,lk,power⟩
  · intro i hi outside miss_
    obtain ⟨same,no⟩ := ext_.kept i hi outside
    have other : i≠ticket := fun eq => no (Finset.mem_union_left _ (eq.symm ▸ active))
    have inside : i∈m.heap.keys := by
      rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ (ext_.live hi)
    have ne : i≠m.heap.keys.sup Nat.succ := Nat.ne_of_lt (Finset.le_sup (f:=Nat.succ) inside)
    have away : i∉z.live := by
      rw [bound.order];exact mt List.mem_cons.mp (not_or.mpr ⟨ne,miss_⟩)
    exact ⟨(bound.untouched i other away).trans same,no,away⟩
  · intro i hi
    obtain ⟨still,key,keep⟩ := ext_.tickets i hi
    refine ⟨still,key,?_⟩
    intro w hit
    by_cases eq : i=ticket
    · subst i
      cases Option.some.inj (read.symm.trans (keep.trans hit))
      exact ⟨_,bound.pointsTo,rfl⟩
    · have away : i∉z.live := fun mem => index.separate i mem (Finset.mem_union_left _ still)
      exact ⟨w,(bound.untouched i eq away).trans (keep.trans hit),rfl⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
