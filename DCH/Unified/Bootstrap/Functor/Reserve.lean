module

public import DCH.Unified.Bootstrap.Functor.OwnerWalk
import Mathlib.Tactic

/-! Reserving the new slot and linking its scan cell only overwrites
the old back link when that link was null. The bucket search may still
follow every previously non-null field 2. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {m m' : Rows 12} {hdr anchor : ℕ} {next : Word}

def Keeps (m m' : Rows 12) (hdr : ℕ) :=
  ∀ i r, m.lookup i = some r → ∃ w, m'.lookup i = some w ∧
    w 6 = r 6 ∧ (i ≠ hdr → w 0 = r 0 ∧ w 1 = r 1) ∧ (r 2 ≠ .nil → w 2 = r 2)

theorem Keeps.header (h : Keeps m m' hdr) (k : Fin 12) (hk : k = 0 ∨ k = 1) (v : Word) :
    Keeps m (putField m' hdr k v) hdr := by
  intro i r rd
  obtain ⟨w, read, rank, same, back⟩ := h i r rd
  by_cases e : i = hdr
  · subst i
    refine ⟨_, putField_read read _ _, ?_, by simp, ?_⟩ <;>
      rcases hk with rfl | rfl <;> simp [rank] <;> exact back
  · exact ⟨w, by rw [putField_other e, read], rank, same, back⟩

theorem Keeps.link (h : Keeps m m' hdr) {i : ℕ}
    (nil : ∀ r, m.lookup i = some r → r 2 = .nil) (v : Word) :
    Keeps m (putField m' i 2 v) hdr := by
  intro k r rd
  obtain ⟨w, read, rank, same, back⟩ := h k r rd
  by_cases e : k = i
  · subst k
    exact ⟨_, putField_read read _ _, by simpa using rank, by simpa using same,
      fun ne => (ne (nil _ rd)).elim⟩
  · exact ⟨w, by rw [putField_other e, read], rank, same, back⟩

theorem reserve_keeps {z : AddStore J} {ticket : ℕ}
    (sub : ∀ i ∈ m, i ∈ z.heap)
    (nil : ∀ r, m.lookup (match next with | .ptr i => i | _ => anchor) = some r → r 2 = .nil)
    (valid : next = .nil ∨ ∃ i, next = .ptr i) :
    Keeps m (reserved J z m hdr anchor ticket next) hdr := by
  let a := m.insert (scratchAddr J z) (fun _ => .nil)
  have keep : Keeps m (a.insert (cellAddr J z) (pairRow (.ptr ticket, next) .nil)) hdr := by
    intro i r rd
    have mem := sub i (Finmap.mem_of_lookup_eq_some rd)
    have n : i ≠ scratchAddr J z := fun e => fresh_notMem z.heap (show scratchAddr J z ∈ z.heap.keys from e ▸ Finmap.mem_keys.mpr mem)
    have c : i ≠ cellAddr J z := by
      intro e
      have h : i ∈ (z.heap.insert (scratchAddr J z) (fun _ => .nil)).keys :=
        Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr mem))
      exact fresh_notMem _ (e ▸ h)
    exact ⟨r, by rw [Finmap.lookup_insert_of_ne _ c, show a = _ from rfl,
      Finmap.lookup_insert_of_ne _ n, rd], rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  have base := keep.header 0 (.inl rfl) (.ptr (cellAddr J z))
  rcases valid with rfl | ⟨i, rfl⟩
  · exact (base.header 1 (.inr rfl) _).link nil _
  · exact base.link nil _

theorem end_nil {xs : List ℕ} (spine : Arena.SpineAt 2 m xs) (ne : xs ≠ []) :
    ∀ r, m.lookup (xs.getLast ne) = some r → r 2 = .nil := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    cases xs with
    | nil =>
      obtain ⟨⟨w, rd, last⟩, _⟩ := spine
      intro r read
      obtain rfl := Option.some.inj (read.symm.trans rd)
      exact last
    | cons k ks => exact ih spine.2 (by simp)

theorem rank_kept {g i stop size : ℕ} {ids spine : List ℕ}
    (h : RankPrefix m g i ids stop size) (keep : Keeps m m' hdr)
    (start : Arena.front spine .nil = .ptr i) (path : Arena.SpineAt 2 m spine)
    (out : hdr ∉ spine) : RankPrefix m' g i ids stop size := by
  induction h generalizing spine with
  | @finish i r n read count small =>
    cases spine with
    | nil => contradiction
    | cons k ks =>
      obtain rfl := Word.ptr.inj start
      obtain ⟨w, rd, _, eq, _⟩ := keep _ _ read
      exact .finish rd ((eq (fun e => out (e ▸ List.mem_cons_self))).2.trans count) small
  | @full i r j ids stop size read count next rec ih =>
    cases spine with
    | nil => contradiction
    | cons k ks =>
      obtain rfl := Word.ptr.inj start
      obtain ⟨⟨w, rd, link⟩, tail⟩ := path
      obtain rfl := Option.some.inj (rd.symm.trans read)
      obtain ⟨v, rv, _, eq, bk⟩ := keep _ _ read
      have ne : w 2 ≠ .nil := by rw [next]; simp
      exact .full rv ((eq (fun e => out (e ▸ List.mem_cons_self))).2.trans count)
        ((bk ne).trans next) (ih (link.symm.trans next) tail (fun h => out (.tail _ h)))

end DCH.Unified.Bootstrap.Functor
