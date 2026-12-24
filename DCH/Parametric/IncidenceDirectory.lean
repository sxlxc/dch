module

public import DCH.Parametric.IncidenceRetarget
import Mathlib.Tactic

/-! An incidence descriptor names the actual, canonical and settled link
rows of one line or sentinel. All three lists coexist with hierarchy data. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence
open Incidence.Native (Sites Tail Holds values Scoped Framed)
open scoped Classical

inductive Lane | actual | canonical | settled deriving DecidableEq
def Lane.slot : Lane→Fin 6 | .actual => 0 | .canonical => 1 | .settled => 2
def Lane.get (s : State) : Lane→Fields | .actual => s.actual | .canonical => s.canonical | .settled => s.settled
def Lane.put (s : State) (v : Fields) : Lane→State
  | .actual => {s with actual:=v} | .canonical => {s with canonical:=v} | .settled => {s with settled:=v}

@[simp] theorem Lane.get_put (s : State) (v : Fields) (j k : Lane) : j.get (k.put s v)=if j=k then v else j.get s := by
  cases j <;> cases k <;> rfl

structure Directory where
  nodes : Sites
  link : Lane→Ref→ℕ
  uniform : ∀k,Set.InjOn (link k) (↑nodes.live : Set Ref)
  split : ∀j k,j≠k → Disjoint (nodes.live.image (link j)) (nodes.live.image (link k))
  separate : ∀k,Disjoint (nodes.live.image nodes.address) (nodes.live.image (link k))

def Directory.sites (c : Directory) (k : Lane) : Sites := ⟨c.nodes.live,c.link k,c.uniform k⟩
abbrev Extra := Lane→Ref→Fin 2→Word
def Directory.tail (c : Directory) (e : Extra) (k : Lane) : Tail := fun r => ![.ptr (c.nodes.address r),e k r 0,e k r 1]
def Directory.area (c : Directory) (k : Lane) := c.nodes.live.image (c.link k)
def Directory.areaAll (c : Directory) := c.area .actual ∪ c.area .canonical ∪ c.area .settled
theorem Directory.inside (c : Directory) (k : Lane) : c.area k⊆c.areaAll := by
  cases k <;> intro i hi <;> simp_all [Directory.areaAll]

structure At (c : Directory) (e : Extra) (h : Rows 6) (s : State) : Prop where
  descriptors : ∀r∈c.nodes.live,∃row,h.lookup (c.nodes.address r)=some row ∧ ∀k : Lane,row k.slot=.ptr (c.link k r)
  lanes : ∀k,Holds (c.sites k) h (values (c.sites k) (k.get s) (c.tail e k))
  books : ∀k,∃ b,Incidence.Rep (k.get s) b ∧ Scoped (c.sites k) b

theorem At.replace {c e h t s k v} (old : At c e h s)
    (changed : Holds (c.sites k) t (values (c.sites k) v (c.tail e k)))
    (book : ∃ b,Incidence.Rep v b ∧ Scoped (c.sites k) b) (frame : Framed (c.sites k) h t) :
    At c e t (k.put s v) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨row,rd,ports⟩ := old.descriptors r hr
    have miss := Finset.disjoint_left.mp (c.separate k) (Finset.mem_image_of_mem c.nodes.address hr)
    exact ⟨row,(frame.2 _ miss).trans rd,ports⟩
  · intro j
    rw [Lane.get_put]
    by_cases eq : j=k
    · subst j;simpa using changed
    · simp only [eq,ite_false]
      intro r hr
      have miss := Finset.disjoint_left.mp (c.split j k eq) (Finset.mem_image_of_mem (c.link j) hr)
      exact (frame.2 _ miss).trans (old.lanes j r hr)
  · intro j
    rw [Lane.get_put]
    by_cases eq : j=k
    · subst j;simpa using book
    · simp only [eq,ite_false];exact old.books j

def page (c : Directory) (dest : Option ℕ) := Incidence.Native.ownerWord c.nodes dest
def Room (c : Directory) (dest : Option ℕ) := ∀u,dest=some u → Ref.head u∈c.nodes.live

theorem At.room {c e h s} (old : At c e h s) (k : Lane) (i : ℕ) : Room c ((k.get s).owner i) := by
  obtain ⟨b,rep,scope⟩ := old.books k
  exact fun u own => (scope u i ((rep.owns i u).mp own)).1

theorem page_inj {c : Directory} {a b} (ar : Room c a) (br : Room c b) : page c a=page c b ↔ a=b := by
  cases a with
  | none => cases b <;> simp [page,Incidence.Native.ownerWord]
  | some a =>
    cases b with
    | none => simp [page,Incidence.Native.ownerWord]
    | some b =>
      constructor
      · intro eq
        have same := c.nodes.distinct (ar a rfl) (br b rfl) (Word.ptr.inj eq)
        exact congrArg some (Ref.head.inj same)
      · exact congrArg _

end DCH.IntervalTree.Registry.Native
