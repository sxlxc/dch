module

public import DCH.Unified.Bootstrap.Functor.UnlinkClosure
public import DCH.Unified.Bootstrap.Functor.EraseBank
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


variable {b : TicketBook} {tk : ℕ → ℕ} {keys : Finset ℕ} {m rows rest : Rows 12}
  {vs : List (Slot j)} {rs : List (List (Slot j))} {v w : Slot j} {r : Fin 12 → Word} {i : ℕ}


theorem commit_other (ne : i ≠ w.addr) : (committed m w).lookup i = m.lookup i := by
  rw [committed, putField_other ne, putField_other ne, putField_other ne]

theorem commit_slot (rd : m.lookup w.addr = some r) :
    (committed m w).lookup w.addr = some (Function.update
      (Function.update (Function.update r 1 w.rb) 3 w.first) 4 w.last) :=
  putField_read (putField_read (putField_read rd _ _) _ _) _ _

theorem commit_keep (w : Slot j) (rd : m.lookup i = some r) :
    ∃ row, (committed m w).lookup i = some row ∧
      ∀ k : Fin 12, k ≠ 1 → k ≠ 3 → k ≠ 4 → row k = r k := by
  by_cases eq : i = w.addr
  · subst i
    exact ⟨_, commit_slot rd, fun k a b c => by simp [a, b, c]⟩
  · exact ⟨_, (commit_other eq).trans rd, fun _ _ _ _ => rfl⟩

theorem commit_links {next : Word} (links : v.Links m next) (addr : w.addr = v.addr)
    (root : w.root = v.root) (weight : w.weight = v.weight) :
    w.Links (committed m w) next := by
  obtain ⟨r, rd, h0, _, _, _, h5, h7⟩ := links
  rw [← addr] at rd
  exact ⟨_, commit_slot rd, h0.trans (congrArg Word.ptr root.symm), rfl, rfl, rfl,
    by simpa [weight] using h5, h7⟩

theorem change_addr (addr : w.addr = v.addr) (mem : v ∈ vs)
    (nd : (vs.map Slot.route).Nodup) :
    ∀ a ∈ vs, (changeSlot v w a).addr = a.addr := by
  intro a ha
  unfold changeSlot
  split
  next eq => exact addr.trans (congrArg Slot.addr (List.inj_on_of_nodup_map nd mem ha eq.symm))
  next => rfl

theorem same_first {g : Slot j → Slot j} (same : ∀ a ∈ vs, (g a).addr = a.addr) :
    firstSlot (vs.map g) = firstSlot vs := by
  cases vs with
  | nil => rfl
  | cons => exact congrArg Word.ptr (same _ List.mem_cons_self)

theorem commit_peers {k : ℕ} {g : Slot j → Slot j} (links : BucketLinks m k vs)
    (same : ∀ a ∈ vs, (g a).addr = a.addr) : BucketLinks (committed m w) k (vs.map g) := by
  induction vs with
  | nil => trivial
  | cons a vs ih =>
    obtain ⟨r, rd, rank, peer, last⟩ := links.1
    obtain ⟨_, read, keep⟩ := commit_keep w rd
    have tail := fun v hv => same v (List.mem_cons_of_mem a (show v ∈ vs from hv))
    rw [List.map_cons, BucketLinks, same _ List.mem_cons_self, same_first tail]
    exact ⟨⟨_, read, (keep 6 (by decide) (by decide) (by decide)).trans rank,
      (keep 8 (by decide) (by decide) (by decide)).trans peer,
      (keep 11 (by decide) (by decide) (by decide)).trans last⟩, ih links.2 tail⟩

theorem commit_levels {k : ℕ} {bs : List ℕ} (levels : Levels m k rs bs)
    (same : ∀ a ∈ rs.flatten, (changeSlot v w a).addr = a.addr)
    (miss : w.addr ∉ bs) : Levels (committed m w) k (changeRanks v w rs) bs := by
  induction bs generalizing k rs with
  | nil => rw [Levels] at levels; rw [levels]; rfl
  | cons i bs ih =>
    obtain ⟨⟨r, rd, head, len⟩, peers, tail⟩ := levels
    rw [show rs.flatten = rs.head?.getD [] ++ rs.tail.flatten by cases rs <;> rfl] at same
    have eq := fun a ha => same a (List.mem_append_left _ (show a ∈ rs.head?.getD [] from ha))
    rw [List.mem_cons, not_or] at miss
    obtain ⟨ne, out⟩ := miss
    rw [Levels, show (changeRanks v w rs).head?.getD [] =
      (rs.head?.getD []).map (changeSlot v w) by cases rs <;> rfl,
      show (changeRanks v w rs).tail = changeRanks v w rs.tail by cases rs <;> rfl]
    refine ⟨⟨_, (commit_other (Ne.symm ne)).trans rd, by rwa [same_first eq], by rwa [List.length_map]⟩,
      commit_peers peers eq, ih tail (fun a ha => same a (List.mem_append_right _ ha)) out⟩

end DCH.Unified.Bootstrap.Functor
