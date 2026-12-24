module

public import DCH.IntervalTree.Registry
public import DCH.Merger.Machine.BridgeScript
public import DCH.Machine.HeapFrame
import Mathlib.Tactic

/-! Write a finite collection of pointer-machine fields through already
loaded handles. Distinct sites are named by their resident addresses.
Updates to different fields of a single site compose in program order. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Incidence.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

structure Sites where
  live : Finset Ref
  address : Ref→ℕ
  distinct : Set.InjOn address (↑live : Set Ref)

abbrev Values := Ref→Fin 6→Word
def Holds (d : Sites) (h : Rows 6) (v : Values) := ∀r∈d.live,h.lookup (d.address r)=some (v r)
structure Patch (R : ℕ) where
  site : Ref
  slot : Fin 6
  word : Word
  ptr : Fin R
  src : Fin R

def Patch.atom (w : Patch R) : Atom R 6 := .write w.ptr w.slot w.src
def Patch.apply (w : Patch R) (v : Values) : Values := Function.update v w.site (Function.update (v w.site) w.slot w.word)
def Patch.ready (w : Patch R) (d : Sites) (reg : Fin R→Word) :=
  w.site∈d.live ∧ reg w.ptr=.ptr (d.address w.site) ∧ reg w.src=w.word

def changedRows (d : Sites) (v : Values) (h : Rows 6) (w : Patch R) := h.insert (d.address w.site) ((w.apply v) w.site)

theorem patch_exec {d v} (w : Patch R) {s : Store R 6} (held : Holds d s.heap v) (ready : w.ready d s.reg) :
    w.atom.exec s=some ⟨s.reg,changedRows d v s.heap w⟩ ∧ Holds d (changedRows d v s.heap w) (w.apply v) := by
  obtain ⟨live,ptr,src⟩ := ready
  constructor
  · simp [Patch.atom,Atom.exec,ptr,held _ live,src,changedRows,Patch.apply]
  · intro r hr
    by_cases eq : r=w.site
    · subst r;exact Finmap.lookup_insert _
    · have ne : d.address r≠d.address w.site := fun same => eq (d.distinct hr live same)
      simp [changedRows,Patch.apply,Finmap.lookup_insert_of_ne _ ne,eq,held _ hr]

def changes (v : Values) (ws : List (Patch R)) := ws.foldl (fun x w => w.apply x) v
def stores (ws : List (Patch R)) : Script R 6 := ops (ws.map Patch.atom)
def Framed (d : Sites) (h k : Rows 6) := k.keys=h.keys ∧ ∀i,i∉d.live.image d.address → k.lookup i=h.lookup i

theorem stores_exec {d : Sites} {s : Store R 6} {v} (ws : List (Patch R)) (held : Holds d s.heap v)
    (ready : ∀w∈ws,w.ready d s.reg) :
    ∃ t,(stores ws).exec s=some t ∧ t.reg=s.reg ∧ Holds d t.heap (changes v ws) ∧ Framed d s.heap t.heap := by
  induction ws generalizing v s with
  | nil => exact ⟨s,rfl,rfl,held,rfl,fun _ _ => rfl⟩
  | cons w ws ih =>
    have at_ := ready w List.mem_cons_self
    obtain ⟨one,next⟩ := patch_exec w held at_
    let t : Store R 6 := ⟨s.reg,changedRows d v s.heap w⟩
    obtain ⟨u,rest,regs,end_,keys,foreign⟩ := ih (s:=t) next (fun x hx => ready x (.tail _ hx))
    have same : t.heap.keys=s.heap.keys := by
      ext i;simp [t,changedRows,Finmap.mem_keys]
      intro eq;exact eq ▸ Finmap.mem_of_lookup_eq_some (held w.site at_.1)
    refine ⟨u,?_,regs,end_,keys.trans same,?_⟩
    · change (w.atom.exec s).bind (stores ws).exec=some u
      rw [one];exact rest
    · intro i hi
      have ne : i≠d.address w.site := fun eq => hi (eq ▸ Finset.mem_image_of_mem d.address at_.1)
      exact (foreign _ hi).trans (Finmap.lookup_insert_of_ne _ ne)

theorem changes_at (v : Values) (w : Patch R) (r : Ref) (j : Fin 6) :
    w.apply v r j=if r=w.site ∧ j=w.slot then w.word else v r j := by
  by_cases first : r=w.site <;> by_cases slot : j=w.slot <;> simp [Patch.apply,first,slot]

end DCH.IntervalTree.Incidence.Native
