module

public import DCH.Parametric.IncidenceSplice
import Mathlib.Tactic

/-! Only linked members and their sentinels must be resident. A removed
line may retain stale neighbor words until its next insertion. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Incidence.Native
open scoped Classical

def Scoped (d : Sites) (book : Book) := ∀u i,i∈book u → Ref.head u∈d.live ∧ Ref.line i∈d.live

theorem Scoped.edge {d b} (old : Scoped d b) {u p n} (head : Ref.head u∈d.live) (edge : (p,n)∈edges u (b u)) :
    p∈d.live ∧ n∈d.live := by
  have member {x} (which : p=x ∨ n=x) : x∈d.live := by
    cases x with
    | head j => exact edge_head edge which ▸ head
    | line i => exact (old u i (edge_line edge which)).2
  exact ⟨member (.inl rfl),member (.inr rfl)⟩

theorem Scoped.neighbors {d m book i u} (scope : Scoped d book) (rep : Rep m book) (own : m.owner i=some u) :
    Ref.head u∈d.live ∧ m.prev (.line i)∈d.live ∧ m.next (.line i)∈d.live ∧ 0<m.count u := by
  have mem := (rep.owns _ _).mp own
  have root := (scope u i mem).1
  obtain ⟨before,after,cut⟩ := List.append_of_mem mem
  obtain ⟨p,n,leading,trailing,split,_⟩ := cut_edges u i before after
  have left : (p,.line i)∈edges u (book u) := by rw [cut,split];simp
  have right : (.line i,n)∈edges u (book u) := by rw [cut,split];simp
  have prev := (rep.linked _ _ _ left).2
  have next := (rep.linked _ _ _ right).1
  exact ⟨root,prev ▸ (scope.edge root left).1,next ▸ (scope.edge root right).2,
    by rw [rep.size,cut];simp⟩

theorem Scoped.first {d m book} (scope : Scoped d book) (rep : Rep m book) {u} (head : Ref.head u∈d.live) :
    m.next (.head u)∈d.live := by
  obtain ⟨n,first,_⟩ := first_edge u (book u)
  have linked : (.head u,n)∈edges u (book u) := first ▸ List.mem_cons_self
  exact (rep.linked _ _ _ linked).1 ▸ (scope.edge head linked).2

theorem Scoped.remove {d b} (scope : Scoped d b) (i : ℕ) (owner : Option ℕ) : Scoped d (removeBook b i owner) := by
  cases owner with
  | none => exact scope
  | some u =>
    intro v j hj
    by_cases eq : v=u
    · subst v;exact scope _ _ (List.mem_of_mem_erase (by simpa [removeBook] using hj))
    · exact scope _ _ (by simpa [removeBook,eq] using hj)

theorem Scoped.add {d b i} (scope : Scoped d b) (line : Ref.line i∈d.live) (dest : Option ℕ)
    (valid : ∀u,dest=some u → Ref.head u∈d.live) : Scoped d (appendBook b i dest) := by
  cases dest with
  | none => exact scope
  | some u =>
    intro v j hj
    by_cases eq : v=u
    · subst v;rcases (show j=i ∨ j∈b u by simpa [appendBook] using hj) with rfl|mem
      · exact ⟨valid _ rfl,line⟩
      · exact scope _ _ mem
    · exact scope _ _ (by simpa [appendBook,eq] using hj)

end DCH.IntervalTree.Incidence.Native
