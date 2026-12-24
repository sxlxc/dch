module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseBound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame
open scoped Classical

namespace Hardware
variable {M : PointerMachine} {s t : M.State} {i : ℕ}

def Releases (s : M.State) (i : ℕ) : Prop :=
  ∃ p k, M.code s.pc = .release p k ∧ s.reg p = .ptr i ∧ i ∈ s.heap

private theorem disappears (ok : M.step s = some t) (live : i ∈ s.heap) (gone : i ∉ t.heap) :
    Releases s i := by
  cases op : M.code s.pc with
  | halt => simp [step,op] at ok
  | less x y _ _ | arithmetic _ x y _ _ =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [step,op,hx,hy] at ok
    subst t
    exact (gone live).elim
  | read p i r _ | write p i r _ =>
    cases hp : s.reg p with
    | nil | scalar => simp [step,op,hp] at ok
    | ptr a =>
      cases lk : s.heap.lookup a with
      | none => simp [step,op,hp,lk] at ok
      | some row =>
        simp [step,op,hp,lk] at ok
        subst t
        apply False.elim ∘ gone
        first | exact live | exact Finmap.mem_insert.mpr (.inr live)
  | release p k =>
    cases hp : s.reg p with
    | nil | scalar => simp [step,op,hp] at ok
    | ptr a =>
      by_cases mem : a ∈ s.heap
      · simp [step,op,hp,mem] at ok
        subst t
        have eq : i = a := by
          by_contra ne
          exact gone (Finmap.mem_erase.mpr ⟨ne,live⟩)
        exact ⟨p,k,op,by rw [eq,hp],live⟩
      simp [step,op,hp,mem] at ok
  | alloc =>
    simp [step,op] at ok
    subst t
    exact (gone (Finmap.mem_insert.mpr (.inr live))).elim
  | equal | clear | constant | copy =>
    simp [step,op] at ok
    subst t
    exact (gone live).elim

private theorem release_in_call {ops states} (path : M.transitions.Execution s ops t states)
    (live : i ∈ s.heap) (gone : i ∉ t.heap) : ∃ u ∈ states, Releases u i := by
  induction path with
  | refl => exact (gone live).elim
  | @stepL s mid t pc ops states st _ ih =>
    by_cases mem : i ∈ mid.heap
    · obtain ⟨u,m,h⟩ := ih mem gone
      exact ⟨u,.tail _ m,h⟩
    exact ⟨s,List.mem_cons_self,disappears st.2 live mem⟩

/-- Include allocations made inside the call. Every address that was
live at any point and is absent on return has a release instruction
in the actual state sequence of that call. -/
theorem temporary {ops states} (path : M.transitions.Execution s ops t states)
    (seen : ∃ u ∈ states, i ∈ u.heap) (gone : i ∉ t.heap) : ∃ u ∈ states, Releases u i := by
  induction path with
  | refl =>
    obtain ⟨_,m,h⟩ := seen
    cases List.mem_singleton.mp m
    exact (gone h).elim
  | @stepL s mid t pc ops states st rest ih =>
    obtain ⟨u,m,h⟩ := seen
    rcases List.mem_cons.mp m with rfl|m
    · exact release_in_call (.stepL st rest) h gone
    obtain ⟨v,mv,hv⟩ := ih ⟨u,m,h⟩ gone
    exact ⟨v,.tail _ mv,hv⟩

def Audited (P : Machine) (s t : State) (work peak : ℕ) :=
  ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
    call.time ≤ work ∧ call.space ≤ peak ∧
    ∀ i, (i ∈ s.heap ∨ ∃ u ∈ call.states, i ∈ u.heap) → i ∉ t.heap →
      ∃ u ∈ call.states, Releases u i

theorem audited {P : Machine} {a b : State} {k n : ℕ} (run : P.Runs a b k n) :
    Audited P a b k n := by
  obtain ⟨last,halt,trace⟩ := run
  obtain ⟨call,time,space⟩ := trace.call halt
  refine ⟨last,halt,call,time,space,?_⟩
  intro i live gone
  exact live.elim (fun h => release_in_call call.exec h gone) (fun h => temporary call.exec h gone)

end Hardware
end DCH.Unified.Merger.DisjointCoreTwoPhase
