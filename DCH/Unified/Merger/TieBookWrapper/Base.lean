module
public import DCH.Unified.JoinDelete.SubOps
public import DCH.Unified.Merger.FingerTree24Mut.Core
public import DCH.Merger.TiePublic
public import DCH.Merger.ShortcutEdit
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

abbrev Mem := Store 16 10
abbrev Code := Routine 16 10
abbrev Micro := Step 16 10
abbrev Heap := Rows 10
abbrev Row := Fin 10 → Word
abbrev Name := Point → ℕ
abbrev Entries := List (ℕ × Point)
abbrev hd (xs : Entries) := xs.head?.map Prod.fst
abbrev lastId (xs : Entries) := xs.getLast?.map Prod.fst

def bit (b : Bool) : Word := .scalar (if b then 1 else 0)
structure Value where
  base : ℕ
  inner : ℕ
  side : Bool

abbrev Data := Point → Value
def values (d : Directory) (I : Inputs) (H : Finset Point) (u : Name) : Data :=
  fun p => ⟨d.base p, u p, Tie.leader I H p⟩

def cell (v : Data) (p : Point) (n b : Option ℕ) : Row :=
  mkRow (.ptr (v p).base) (.ptr (v p).inner) (optPtr b) (optPtr n)
    (bit (v p).side) .nil .nil .nil .nil .nil

def header (root : ℕ) (w : Word) : Row :=
  mkRow (.ptr root) w .nil .nil .nil .nil .nil .nil .nil .nil

def Book (v : Data) (S : Set Point) (name : Name) (h : Heap) (w : Word) : Prop :=
  ∃ xs : Entries, DLL (cell v) h none (hd xs) xs ∧ w = optPtr (hd xs) ∧
    (∀ i p, (i,p) ∈ xs ↔ p ∈ S ∧ i = name p)

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ :=
    List.nodup_iff_injective_getElem.mp hnd heq
  exact congrArg Fin.val hfin

theorem leftRead {h f : Heap} {i : ℕ} {r : Row} (a : h.lookup i = some r) :
    (h ∪ f).lookup i = some r :=
  (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some a)).trans a

theorem rightRead {h f : Heap} {i : ℕ} {r : Row} (sep : h.Disjoint f)
    (a : f.lookup i = some r) : (h ∪ f).lookup i = some r :=
  (Finmap.lookup_union_right (fun m => sep i m (Finmap.mem_of_lookup_eq_some a))).trans a

theorem sepKeys {h g f : Heap} (eq : g.keys = h.keys) (s : h.Disjoint f) : g.Disjoint f :=
  rows_disjoint_iff_keys.mpr (eq.symm ▸ rows_disjoint_iff_keys.mp s)

theorem emptySep (h : Heap) : (∅ : Heap).Disjoint h := fun _ m _ => Finmap.notMem_empty m

theorem visibleSize (I : Inputs) : I.visible.length ≤ I.left.length + I.right.length := by
  have sub : I.visible.toFinset ⊆ I.points := fun _ m => Tie.visible_point (List.mem_toFinset.mp m)
  have le := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (Tie.Book.nodup I)] at le
  exact le.trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

end DCH.Unified.Merger.TieBookWrapper
