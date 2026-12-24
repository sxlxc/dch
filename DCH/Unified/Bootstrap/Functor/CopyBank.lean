module

public import DCH.Unified.Bootstrap.Functor.StepOps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Merger.Physical.BridgeCode (Script Atom ops)

variable {R W : ℕ} {ι : Fin W ↪ Fin R} {src : Fin W → Option (Fin R)}

def wordOf (reg : Fin R → Word) (i : Option (Fin R)) : Word :=
  match i with
  | some k => reg k
  | none => .nil

def assignFrom (i : Fin R) (source : Option (Fin R)) : Atom R 12 :=
  match source with
  | some k => .assignment (.copy k i)
  | none => .assignment (.clear i)

def copyList (ι : Fin W ↪ Fin R) (src : Fin W → Option (Fin R)) (is : List (Fin W)) : Script R 12 :=
  ops (is.map fun i => assignFrom (ι i) (src i))

theorem assignFrom_exec (s : PointerMachine.Store R 12) (i : Fin R) (k : Option (Fin R)) :
    (assignFrom i k).exec s = some (s.put i (wordOf s.reg k)) := by cases k <;> rfl

theorem copyList_cost (ι : Fin W ↪ Fin R) (src : Fin W → Option (Fin R)) (is : List (Fin W)) :
    (copyList ι src is).cost = 2 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [copyList, List.map_cons, ops, Script.cost, List.length_cons] at ih ⊢
    omega

def SeparateSources (ι : Fin W ↪ Fin R) (src : Fin W → Option (Fin R)) :=
  ∀ i k, src i = some k → k ∉ Set.range ι

theorem copyList_exec (dis : SeparateSources ι src) (is : List (Fin W))
    (s : PointerMachine.Store R 12) :
    ∃ t, (copyList ι src is).exec s = some t ∧ t.heap = s.heap ∧
      (∀ i ∈ is, t.reg (ι i) = wordOf s.reg (src i)) ∧
      ∀ k, (∀ i ∈ is, ι i ≠ k) → t.reg k = s.reg k := by
  induction is generalizing s with
  | nil => exact ⟨s, rfl, rfl, by simp, fun _ _ => rfl⟩
  | cons i is ih =>
    let v := s.put (ι i) (wordOf s.reg (src i))
    obtain ⟨t, ev, heap, copied, kept⟩ := ih v
    have stable (j) : wordOf v.reg (src j) = wordOf s.reg (src j) := by
      cases eq : src j with
      | none => rfl
      | some k =>
        have ne : k ≠ ι i := fun e => dis j k eq ⟨i, e.symm⟩
        exact Function.update_of_ne ne ..
    refine ⟨t, ?_, heap, ?_, ?_⟩
    · simp only [copyList, List.map_cons, ops, Script.exec, assignFrom_exec, Option.bind_some]
      exact ev
    · intro j hj
      by_cases mem : j ∈ is
      · exact (copied j mem).trans (stable j)
      · obtain rfl := (List.mem_cons.mp hj).resolve_right mem
        rw [kept (ι j) (fun k h e => mem (ι.injective e ▸ h))]
        exact Function.update_self ..
    · intro k h
      exact (kept k (fun j hj => h _ (.tail _ hj))).trans (Function.update_of_ne
        (h i List.mem_cons_self).symm ..)

def fillBank (ι : Fin W ↪ Fin R) (src : Fin W → Option (Fin R)) :=
  copyList ι src (List.finRange W)

theorem fillBank_runs (dis : SeparateSources ι src) (s : PointerMachine.Store R 12) (g : Fin R) :
    ∃ t, ((fillBank ι src).code g).Runs s t (2 * W) s.size ∧ t.heap = s.heap ∧
      (∀ i, t.reg (ι i) = wordOf s.reg (src i)) ∧
      ∀ k, k ∉ Set.range ι → t.reg k = s.reg k := by
  obtain ⟨t, ev, eq, read, keep⟩ := copyList_exec dis (List.finRange W) s
  have run := ((copyList ι src (List.finRange W)).sound g ev).1
  rw [copyList_cost, List.length_finRange] at run
  exact ⟨t, run, eq, fun i => read i (List.mem_finRange _),
    fun k h => keep k (fun i _ e => h ⟨i, e⟩)⟩

end DCH.Unified.Bootstrap.Functor
