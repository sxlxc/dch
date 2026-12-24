module
public import DCH.Unified.Merger.DisjointCore.OriginSlots
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.IncidentLane
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row)
open scoped Classical

variable {h g : Heap} {p : Word} {xs : List (Loc × IncidentRec)} {v : Loc} {u : IncidentRec}

theorem Book.old (a : Book h g p xs) {i : ℕ} (live : i ∈ h) : i ∈ g := by
  rw [← Finmap.mem_keys,a.domain]
  exact Finset.mem_union_left _ (Finmap.mem_keys.mpr live)

theorem Book.cut (a : Book h g p xs) {i : ℕ} {r : Row} (lk : h.lookup i = some r) :
    ∃ q, g.lookup i = some q ∧ q 7 = r 7 := by
  induction a with
  | nil => exact ⟨_,lk,rfl⟩
  | @cons g v r' u xs prev rd vacant fresh ih =>
    obtain ⟨q,get,eq⟩ := ih
    have ne : i ≠ u.addr := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some get)
    rw [install,Finmap.lookup_insert_of_ne _ ne]
    by_cases e : i = v.addr
    · subst i
      obtain rfl := Option.some.inj (get.symm.trans rd)
      exact ⟨_,Finmap.lookup_insert _,eq⟩
    exact ⟨_,(Finmap.lookup_insert_of_ne _ e).trans get,eq⟩

/-- The concrete lookup facts used by the front readers follow from the
allocation order and the original locator rows. -/
theorem Book.indexed (a : Book h g p xs)
    (base : ∀ z ∈ xs, ∃ r, h.lookup z.1.addr = some r ∧ r 7 = optPtr z.1.shortcut)
    (m : (v,u) ∈ xs) : IndexedLoc g v u := by
  induction a with
  | nil => contradiction
  | @cons g w r d xs prev lk vacant fresh ih =>
    obtain ⟨row,rd,cut⟩ := base _ List.mem_cons_self
    have ne : w.addr ≠ d.addr := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
    rcases List.mem_cons.mp m with eq | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨q,get,eq⟩ := prev.cut rd
      obtain rfl := Option.some.inj (get.symm.trans lk)
      exact ⟨⟨_,(Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _),rfl,
        eq.trans cut⟩,Finmap.lookup_insert _⟩
    have path := ih (fun z n => base z (.tail _ n)) tail
    obtain ⟨q,read,ptr,sc⟩ := path.loc
    have diff : v.addr ≠ w.addr := by
      intro e
      rw [e,lk] at read
      obtain rfl := Option.some.inj read
      rw [vacant] at ptr
      contradiction
    have separate : u.addr ≠ w.addr := fun e =>
      prev.distinct.2 _ tail (e.symm ▸ Finmap.mem_of_lookup_eq_some rd)
    have keep {i : ℕ} {a : Row} (off : i ≠ w.addr) (hit : g.lookup i = some a) :
        (install g w r d).lookup i = some a := by
      have live := Finmap.mem_of_lookup_eq_some hit
      rw [install,Finmap.lookup_insert_of_ne _ (show i ≠ d.addr from fun e => fresh (e ▸ live)),
        Finmap.lookup_insert_of_ne _ off,hit]
    exact ⟨⟨_,keep diff read,ptr,sc⟩,keep separate path.record⟩

end DCH.Unified.Merger.DisjointCore.IncidentLane
