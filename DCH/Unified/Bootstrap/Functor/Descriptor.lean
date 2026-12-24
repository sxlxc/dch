module

public import DCH.Unified.Bootstrap.Functor.CarryMarks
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

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {m a : Rows 12} {keys targets : Finset ℕ} {row : Fin 12 → Word}
  {k i : ℕ} {bs tail : List ℕ} {vs : List (Slot j)} {v : Slot j} {rs : List (List (Slot j))}

def SafeRow (targets : Finset ℕ) (r : Fin 12 → Word) :=
  ∀ f : Fin 10, ChartIndex.Within targets (r (Fin.castAdd 2 f))

theorem front_safe (sub : tail.toFinset ⊆ targets) :
    ChartIndex.Within targets (Arena.front tail .nil) := by
  cases tail with
  | nil => simp [Arena.front, ChartIndex.Within]
  | cons i is =>
    intro a ptr
    obtain rfl := Word.ptr.inj ptr
    exact sub (by simp)

theorem first_safe (sub : (ids vs).toFinset ⊆ targets) :
    ChartIndex.Within targets (firstSlot vs) := by
  rw [ids_eq] at sub
  have eq : firstSlot vs = Arena.front (vs.map Slot.addr) .nil := by cases vs <;> rfl
  rw [eq]; exact front_safe sub

theorem spine_safe (path : Arena.SpineAt 2 m tail) (sub : tail.toFinset ⊆ targets)
    (mem : i ∈ tail) (rd : m.lookup i = some row) : ChartIndex.Within targets (row 2) := by
  induction tail with
  | nil => contradiction
  | cons a xs ih =>
    have inc : xs.toFinset ⊆ targets := fun z hz => sub (List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp hz)))
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨w, read, next⟩ := path.1
      obtain rfl := Option.some.inj (rd.symm.trans read)
      rw [next]; exact front_safe inc
    · exact ih path.2 inc rest

theorem peer_safe (links : BucketLinks m k vs) (sub : (ids vs).toFinset ⊆ targets)
    (mem : v ∈ vs) (rd : m.lookup v.addr = some row) :
    row 6 = .scalar k ∧ ChartIndex.Within targets (row 8) := by
  induction vs with
  | nil => contradiction
  | cons w ws ih =>
    have inc : (ids ws).toFinset ⊆ targets :=
      fun i hi => sub (List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp hi)))
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨r, read, rank, next, _⟩ := links.1
      obtain rfl := Option.some.inj (rd.symm.trans read)
      exact ⟨rank, next.symm ▸ first_safe inc⟩
    · exact ih links.2 inc rest

theorem levels_safe (h : Levels m k rs bs) (sub : (ids rs.flatten).toFinset ⊆ targets)
    (mem : v ∈ rs.flatten) (rd : m.lookup v.addr = some row) :
    (∃ n : ℕ, row 6 = .scalar n) ∧ ChartIndex.Within targets (row 8) := by
  induction bs generalizing rs k with
  | nil => rw [Levels] at h; simp [h] at mem
  | cons i bs ih =>
    cases rs with
    | nil => contradiction
    | cons vs rs =>
      rw [List.flatten_cons] at mem
      rw [ids_eq, List.flatten_cons, List.map_append, List.toFinset_append, Finset.union_subset_iff] at sub
      rcases List.mem_append.mp mem with hv | hv
      · obtain ⟨rank, next⟩ := peer_safe (targets := targets) (vs := vs) h.2.1 (by rw [ids_eq]; exact sub.1) hv rd
        exact ⟨⟨_, rank⟩, next⟩
      · exact ih h.2.2 (by rw [ids_eq]; exact sub.2) hv

theorem slot_safe (h : Slots12 J b tk keys m vs a)
    (inside : a.keys ⊆ targets) (sub : (ids vs).toFinset ⊆ targets)
    (mem : v ∈ vs) (rd : m.lookup v.addr = some row) :
    ChartIndex.Within targets (row 0) ∧ ChartIndex.Within targets (row 1) ∧
    ChartIndex.Within targets (row 3) ∧ ChartIndex.Within targets (row 4) ∧
    row 5 = .scalar v.weight ∧ ChartIndex.Within targets (row 7) := by
  induction h with
  | nil => contradiction
  | @cons w ws rest st lk _ _ _ ih =>
    simp only [Finmap.keys_union, Finset.union_subset_iff] at inside
    have inc : (ids ws).toFinset ⊆ targets :=
      fun i hi => sub (List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp hi)))
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨r, read, root, rb, first, last, weight, link⟩ := lk
      obtain rfl := Option.some.inj (rd.symm.trans read)
      obtain ⟨rootIn, tree, head, end_⟩ := stored_links st
      rw [root, rb, first, last, link]
      exact ⟨fun _ e => Word.ptr.inj e ▸ inside.2.1 rootIn, fun i e => inside.1 (tree i e),
        fun i e => inside.1 (head i e), fun i e => inside.1 (end_ i e), weight, first_safe inc⟩
    · exact ih inside.2.2 inc rest

end DCH.Unified.Bootstrap.Functor
