module

public import DCH.Unified.Bootstrap.Functor.RebaseSlots
import Mathlib.Tactic

/-! Transport of a scan and its complete scrub under ticket dictionary
growth. In particular, rows allocated by a tree rotation or insertion
must have blank owner fields if they are outside the old footprint. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog PrimaryCatalog PrimaryTicket
open JoinDelete.Physical (Directory)
open scoped Classical

def ClearMark (r : Fin 12 → Word) := r 7 = .nil ∧ r 8 = .nil ∧ r 9 = .nil

structure MarkExtension (a b : Rows 12) : Prop where
  inc : a.keys ⊆ b.keys
  same : ∀ i r r', a.lookup i = some r → b.lookup i = some r' →
    r' 7 = r 7 ∧ r' 8 = r 8 ∧ r' 9 = r 9
  extra : ∀ i r, b.lookup i = some r → i ∉ a.keys → ClearMark r

variable {a b : Rows 12} {i : ℕ} {r r' : Fin 12 → Word}

theorem MarkExtension.clear (ext : MarkExtension a b) (blank : BlankMarks a) : BlankMarks b := by
  intro k v rd
  by_cases mem : k ∈ a.keys
  · obtain ⟨w, read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    obtain ⟨h, s, p⟩ := ext.same k w v read rd
    rw [h, s, p]
    exact blank k w read
  · exact ext.extra k v rd mem

theorem MarkExtension.scrub (ext : MarkExtension a b) (r r' : Fin 12 → Word) (i : ℕ) :
    MarkExtension (a.insert i (markRow r .nil .nil .nil)) (b.insert i (markRow r' .nil .nil .nil)) := by
  constructor
  · rw [PolyNavAlloc.rows_keys_insert, PolyNavAlloc.rows_keys_insert]
    exact Finset.insert_subset_insert i ext.inc
  · intro k v w rd rd'
    by_cases e : k = i
    · subst k
      rw [Finmap.lookup_insert] at rd rd'
      obtain rfl := Option.some.inj rd
      obtain rfl := Option.some.inj rd'
      simp [markRow]
    · rw [Finmap.lookup_insert_of_ne _ e] at rd rd'
      exact ext.same k v w rd rd'
  · intro k v rd miss
    rw [PolyNavAlloc.rows_keys_insert, Finset.mem_insert, not_or] at miss
    rw [Finmap.lookup_insert_of_ne _ miss.1] at rd
    exact ext.extra k v rd miss.2

variable {d d' : Directory} {m clean : Rows 12} {prev h t : Word} {ps : List Point} {ids : List ℕ}

theorem path_untouched (path : LivePath12 d m a prev h t ps ids clean)
    (outside : ∀ p ∈ ps, d.base p ≠ i) : clean.lookup i = a.lookup i := by
  induction path with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ ih =>
    rw [ih (fun p hp => outside p (.tail _ hp)),
      Finmap.lookup_insert_of_ne _ (outside _ List.mem_cons_self).symm]

theorem rebase_path (path : LivePath12 d m a prev h t ps ids clean)
    (ext : MarkExtension a b) (blank : BlankMarks clean)
    (same : ∀ p ∈ ps, d'.base p = d.base p)
    (coords : ∀ p ∈ ps, ∃ w, b.lookup (d'.base p) = some w ∧
      w 0 = .scalar p.1 ∧ w 1 = .scalar p.2) :
    ∃ clean', LivePath12 d' m b prev h t ps ids clean' ∧ BlankMarks clean' := by
  induction path generalizing b with
  | nil => exact ⟨_, .nil, ext.clear blank⟩
  | @cons a prev i row base p ps ids last clean read ticket back rd _ _ ptr rest ih =>
    obtain ⟨w, hw, x, y⟩ := coords p List.mem_cons_self
    have eq := same p List.mem_cons_self
    have mark : w 9 = .ptr i := (ext.same _ base w rd (eq ▸ hw)).2.2.trans ptr
    have next (q) (hq : q ∈ ps) : ∃ z,
        (b.insert (d.base p) (markRow w .nil .nil .nil)).lookup (d'.base q) = some z ∧
          z 0 = .scalar q.1 ∧ z 1 = .scalar q.2 := by
      obtain ⟨z, hz, x', y'⟩ := coords q (.tail p hq)
      by_cases he : d'.base q = d.base p
      · rw [he, Finmap.lookup_insert]
        rw [he, ← eq, hw] at hz
        obtain rfl := Option.some.inj hz
        exact ⟨_, rfl, by simpa [markRow] using x', by simpa [markRow] using y'⟩
      · rw [Finmap.lookup_insert_of_ne _ he]
        exact ⟨z, hz, x', y'⟩
    obtain ⟨out, tail, clear⟩ := ih (ext.scrub base w _) blank (fun q hq => same q (.tail _ hq)) next
    rw [← eq] at tail ticket
    exact ⟨out, .cons read ticket back hw x y mark tail, clear⟩

end DCH.Unified.Bootstrap.Functor
