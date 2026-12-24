module

public import DCH.Unified.Bootstrap.PolyPage
public import DCH.Unified.PhysJoinDelete
public import DCH.Parametric.TicketTreePool
public import DCH.Machine.ArenaSweep
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Part 1 of the polymorphic 12-field primary catalog: widened ticket dictionary
(`TicketRep12`, `ticketLookup12`, `ticketIntern12`, `ticketClear12`) plus shared
`Rows 12` disjoint-heap and closure helpers.

Unifying 12-field ticket-row layout (`tkAddr`):
- Fields `0..3` = `TicketTree.payload`: `0 = .scalar p.1`, `1 = .scalar p.2`,
  `2 = .scalar (tag p)`, `3 = .scalar (3^(tag p))` — matches BOTH
  `PolyPage.PointAt12` AND `DirStored10` (`d.base p := tkAddr (b.tag p)`);
- Fields `4..5` = `TicketTree` `Arena` metadata (field `5 = Arena.after 4` is the
  release spine swept by `Arena.sweepFrom`);
- Field `6` = `.ptr (c.nodes.address (.line i))` (owned by `PolyNav`, untouched here);
- Field `7` = `.ptr (handle p)` (`PhysJoinDelete` descriptor handle when live, `.nil` otherwise);
- Field `8` = `.ptr slotNode` (live tournament slot record holding `p`, `.nil` otherwise);
- Field `9` = `.ptr scanCell` (live-point scan-list cell, `.nil` otherwise).

Because `TicketTree.augment` is widened `6 → 12` via `Barrier.widen_framed 6`,
existing rows keep fields `6..11` completely untouched, newly allocated rows have
fields `6..11` initialized to `.nil`, and arbitrary caller frames need zero
assumptions. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryTicket
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops assign)
open IntervalTree.Sentinels.Symbolic RecordKeys
open DCH.Unified.Bootstrap.PolyPage
open Cslib.Algorithms.Lean RBTree
open scoped Classical

/-! ### 1. Shared `Rows 12` Disjoint-Heap and Pointer-Closure Helpers -/

section HeapHelpers

def Closed6 (S : Finset ℕ) (h : Rows 12) : Prop :=
  ∀ i row, h.lookup i = some row →
    ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a → a ∈ S

def Closed10 (S : Finset ℕ) (h : Rows 12) : Prop :=
  ∀ i row, h.lookup i = some row →
    ∀ f : Fin 10, ∀ a, row (Fin.castAdd 2 f) = .ptr a → a ∈ S

theorem rows_disjoint_comm {F : ℕ} {h1 h2 : Rows F} (h : h1.Disjoint h2) : h2.Disjoint h1 :=
  fun i hi2 hi1 => h i hi1 hi2

theorem rows_disjoint_iff_keys {F : ℕ} {h1 h2 : Rows F} :
    h1.Disjoint h2 ↔ Disjoint h1.keys h2.keys := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi1 hi2; exact h i (Finmap.mem_keys.mp hi1) (Finmap.mem_keys.mp hi2)
  · intro h i hi1 hi2; exact h (Finmap.mem_keys.mpr hi1) (Finmap.mem_keys.mpr hi2)

theorem rows_union_card {F : ℕ} {h1 h2 : Rows F} (h : h1.Disjoint h2) :
    (h1 ∪ h2).keys.card = h1.keys.card + h2.keys.card := by
  rw [Finmap.keys_union, Finset.card_union_of_disjoint (rows_disjoint_iff_keys.mp h)]

theorem rows_union_comm {F : ℕ} {h1 h2 : Rows F} (h : h1.Disjoint h2) :
    h1 ∪ h2 = h2 ∪ h1 := by
  apply Finmap.ext_lookup; intro i
  by_cases hi1 : i ∈ h1
  · have hi2 : i ∉ h2 := fun m => h i hi1 m
    rw [Finmap.lookup_union_left hi1, Finmap.lookup_union_right hi2]
  · by_cases hi2 : i ∈ h2
    · rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_left hi2]
    · rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_right hi2,
        Finmap.lookup_eq_none.mpr hi1, Finmap.lookup_eq_none.mpr hi2]

theorem rows_union_assoc {F : ℕ} (h1 h2 h3 : Rows F) :
    (h1 ∪ h2) ∪ h3 = h1 ∪ (h2 ∪ h3) := by
  apply Finmap.ext_lookup; intro i
  by_cases hi1 : i ∈ h1
  · have hi12 : i ∈ h1 ∪ h2 := Finmap.mem_union.mpr (.inl hi1)
    rw [Finmap.lookup_union_left hi12, Finmap.lookup_union_left hi1, Finmap.lookup_union_left hi1]
  · by_cases hi2 : i ∈ h2
    · have hi12 : i ∈ h1 ∪ h2 := Finmap.mem_union.mpr (.inr hi2)
      rw [Finmap.lookup_union_left hi12, Finmap.lookup_union_right hi1,
        Finmap.lookup_union_right hi1, Finmap.lookup_union_left hi2]
    · have hi12 : i ∉ h1 ∪ h2 := fun m => (Finmap.mem_union.mp m).elim hi1 hi2
      rw [Finmap.lookup_union_right hi12, Finmap.lookup_union_right hi1,
        Finmap.lookup_union_right hi2]

theorem rows_disjoint_union_left {F : ℕ} {h1 h2 h3 : Rows F} :
    (h1 ∪ h2).Disjoint h3 ↔ h1.Disjoint h3 ∧ h2.Disjoint h3 := by
  simp only [rows_disjoint_iff_keys, Finmap.keys_union, Finset.disjoint_union_left]

theorem rows_disjoint_union_right {F : ℕ} {h1 h2 h3 : Rows F} :
    h1.Disjoint (h2 ∪ h3) ↔ h1.Disjoint h2 ∧ h1.Disjoint h3 := by
  simp only [rows_disjoint_iff_keys, Finmap.keys_union, Finset.disjoint_union_right]

theorem rows_insert_union {F : ℕ} {h1 h2 : Rows F} {a : ℕ} {row : Fin F → Word}
    (ha : a ∉ h2) : (h1 ∪ h2).insert a row = h1.insert a row ∪ h2 := by
  apply Finmap.ext_lookup; intro i
  by_cases eq : i = a
  · subst eq
    rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)),
      Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ eq]
    by_cases hi1 : i ∈ h1
    · rw [Finmap.lookup_union_left hi1,
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hi1)),
        Finmap.lookup_insert_of_ne _ eq]
    · have hn : i ∉ h1.insert a row := fun m => (Finmap.mem_insert.mp m).elim eq hi1
      rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_right hn]

theorem rows_erase_union {F : ℕ} {h1 h2 : Rows F} {a : ℕ} (ha : a ∉ h2) :
    (h1 ∪ h2).erase a = h1.erase a ∪ h2 := by
  apply Finmap.ext_lookup; intro i
  by_cases eq : i = a
  · subst eq
    have hn : i ∉ h1.erase i := Finmap.notMem_erase_self
    rw [Finmap.lookup_erase, Finmap.lookup_union_right hn, Finmap.lookup_eq_none.mpr ha]
  · rw [Finmap.lookup_erase_ne eq]
    by_cases hi1 : i ∈ h1
    · have hm : i ∈ h1.erase a := Finmap.mem_erase.mpr ⟨eq, hi1⟩
      rw [Finmap.lookup_union_left hi1, Finmap.lookup_union_left hm, Finmap.lookup_erase_ne eq]
    · have hn : i ∉ h1.erase a := fun m => hi1 (Finmap.mem_erase.mp m).2
      rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_right hn]

theorem rows_disjoint_insert_left {F : ℕ} {h1 h2 : Rows F} {a : ℕ} {row : Fin F → Word}
    (hd : h1.Disjoint h2) (ha : a ∉ h2) : (h1.insert a row).Disjoint h2 := by
  intro i hi1 hi2
  rcases Finmap.mem_insert.mp hi1 with rfl | hmem
  · exact ha hi2
  · exact hd i hmem hi2

theorem rows_disjoint_erase_left {F : ℕ} {h1 h2 : Rows F} {a : ℕ}
    (hd : h1.Disjoint h2) : (h1.erase a).Disjoint h2 :=
  fun i hi1 hi2 => hd i (Finmap.mem_erase.mp hi1).2 hi2

theorem clearedRows_union_disjoint {F : ℕ} {h frame : Rows F} {xs : List ℕ}
    (hdis : h.Disjoint frame) (hkeys : xs.toFinset = h.keys) :
    Arena.clearedRows (h ∪ frame) xs = frame := by
  apply Finmap.ext_lookup; intro i
  rw [Arena.clearedRows_lookup]
  by_cases hi : i ∈ xs
  · rw [ite_eq_left hi]
    have hmem : i ∈ h := Finmap.mem_keys.mp (hkeys ▸ List.mem_toFinset.mpr hi)
    exact (Finmap.lookup_eq_none.mpr (fun hf => hdis i hmem hf)).symm
  · rw [ite_eq_right hi]
    have hnotH : i ∉ h := fun hm => hi (List.mem_toFinset.mp (hkeys.symm ▸ Finmap.mem_keys.mpr hm))
    exact Finmap.lookup_union_right hnotH

theorem finmap_eq_empty_of_keys {F : ℕ} {h : Rows F} (hk : h.keys = ∅) : h = ∅ := by
  apply Finmap.ext_lookup; intro a
  have hnm : a ∉ h := fun hm => by
    have : a ∈ h.keys := Finmap.mem_keys.mpr hm
    rw [hk] at this; exact Finset.notMem_empty a this
  rw [Finmap.lookup_eq_none.mpr hnm, Finmap.lookup_empty]

theorem spineAt_mono {F : ℕ} {field : Fin (F + 2)} {h k : Rows (F + 2)} {xs : List ℕ}
    (hsp : Arena.SpineAt field h xs) (heq : ∀ a ∈ xs, k.lookup a = h.lookup a) :
    Arena.SpineAt field k xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨r, rd, hf⟩, rest⟩ := hsp
    exact ⟨⟨r, (heq a (.head _)).trans rd, hf⟩, ih rest (fun b hb => heq b (.tail _ hb))⟩

theorem spineAt_union_left {F : ℕ} {field : Fin (F + 2)} {h frame : Rows (F + 2)} {xs : List ℕ}
    (hsp : Arena.SpineAt field h xs) :
    Arena.SpineAt field (h ∪ frame) xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨r, rd, hf⟩, rest⟩ := hsp
    exact ⟨⟨r, by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd], hf⟩, ih rest⟩

theorem heap_union_extra {F K : ℕ} {k f : Rows F} (e : RecordFields.Extra K) :
    RecordFields.heap e (k ∪ f) = RecordFields.heap e k ∪ RecordFields.heap e f := by
  apply Finmap.ext_lookup; intro i
  by_cases hi : i ∈ k
  · have hi' : i ∈ RecordFields.heap e k := by
      rw [← Finmap.mem_keys, RecordFields.keys]; exact Finmap.mem_keys.mpr hi
    rw [RecordFields.lookup, Finmap.lookup_union_left hi, Finmap.lookup_union_left hi', RecordFields.lookup]
  · have hi' : i ∉ RecordFields.heap e k := by
      rw [← Finmap.mem_keys, RecordFields.keys]; exact fun m => hi (Finmap.mem_keys.mp m)
    rw [RecordFields.lookup, Finmap.lookup_union_right hi, Finmap.lookup_union_right hi', RecordFields.lookup]

theorem heap_disjoint_extra {F K : ℕ} {k f : Rows F} (e : RecordFields.Extra K)
    (dis : k.Disjoint f) :
    (RecordFields.heap e k).Disjoint (RecordFields.heap e f) := by
  intro i h1 h2
  have m1 : i ∈ k := Finmap.mem_keys.mp (by simpa [RecordFields.keys] using Finmap.mem_keys.mpr h1)
  have m2 : i ∈ f := Finmap.mem_keys.mp (by simpa [RecordFields.keys] using Finmap.mem_keys.mpr h2)
  exact dis i m1 m2

theorem heap_frame_eq {F K : ℕ} {h owned frame : Rows (F + K)} (hheap : h = owned ∪ frame)
    (dis : owned.Disjoint frame) :
    RecordFields.heap (Barrier.extraN K h) (Barrier.projectN K frame) = frame := by
  subst hheap
  apply Finmap.ext_lookup; intro i
  rw [RecordFields.lookup, Barrier.projectN_lookup]
  cases rd : frame.lookup i with
  | none => rfl
  | some row =>
    have hiF : i ∈ frame := Finmap.mem_of_lookup_eq_some rd
    have hnotO : i ∉ owned := fun h => dis i h hiF
    have hU : (owned ∪ frame).lookup i = some row := by
      rw [Finmap.lookup_union_right hnotO, rd]
    simp only [Option.map_some, Barrier.extraN, hU, Barrier.extend_split]

theorem fresh_notMem {F : ℕ} (h : Rows F) : h.keys.sup Nat.succ ∉ h.keys :=
  fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)

theorem separate_names_card (t : Columns.TreeMachine.Tree) (hsep : Columns.TreeMachine.Separate t) :
    (Columns.TreeMachine.names t).card = t.size := by
  induction t with
  | nil => simp [Columns.TreeMachine.names, RBNode.size]
  | node c l v r il ir =>
    obtain ⟨hl, hr, hdis, hsepl, hsepr⟩ := hsep
    simp only [Columns.TreeMachine.names, RBNode.size]
    rw [Finset.card_insert_of_notMem (by simp [hl, hr]),
      Finset.card_union_of_disjoint hdis, il hsepl, ir hsepr]

theorem contents_size {α : Type*} (read : Word → α) (t : Columns.TreeMachine.Tree) :
    (Columns.TreeMachine.contents read t).size = t.size := by
  induction t with
  | nil => rfl
  | node c l v r il ir =>
    change (Columns.TreeMachine.contents read l).size + (Columns.TreeMachine.contents read r).size + 1 =
      l.size + r.size + 1
    rw [il, ir]

end HeapHelpers

/-! ### 2. `TicketRep12` Invariant & Projections -/

section TicketRep

/-- Logical witness for the 12-field ticket dictionary. -/
structure TicketState where
  d : TicketTree.Directory
  all_ : List ℕ
  tkAddr : ℕ → ℕ

def ticketEmptyState : TicketState :=
  ⟨TicketTree.empty, [], fun _ => 0⟩

/-- Directory adapter exposing `tkAddr (b.tag p)` as `JoinDelete.Physical.Directory.base`. -/
def ticketDir (b : TicketBook) (tkAddr : ℕ → ℕ) : JoinDelete.Physical.Directory :=
  ⟨fun p => tkAddr (b.tag p), fun _ => 0, fun _ => none⟩

/-- 12-field ticket dictionary representation inside `tickets : Rows 12`.
Fields `0..3` hold `TicketTree.payload`, fields `4..5` hold `TicketTree` arena metadata
(field `5` is the release spine), and fields `6..11` are preserved for `PolyNav` and
`PrimaryCatalog`. -/
structure TicketRep12 (tickets : Rows 12) (b : TicketBook)
    (ttRoot ttCount ttPow allHead : Word) (ts : TicketState) : Prop where
  ttAt : TicketTree.At (Arena.project (Barrier.projectN 6 tickets)) ts.d b
  ttRootEq : ttRoot = Columns.TreeMachine.root ts.d.tree
  ttNums : (b.next = 0 ∧ ttCount = .nil ∧ ttPow = .nil) ∨
    (ttCount = .scalar b.next ∧ ttPow = .scalar (Perturb.serialExponent 3 b.next))
  ttUnique : TicketTree.Unique ts.d b
  bookSize : b.index.1.size = b.next
  keysEqArea : tickets.keys = ts.d.area
  ownerNonPtr : ∀ i ∈ ts.d.ids, ∀ a, ts.d.owner i ≠ .ptr a
  metaClosed : ∀ i row, tickets.lookup i = some row →
    (∀ a, row 4 = .ptr a → a ∈ tickets.keys) ∧ (∀ a, row 5 = .ptr a → a ∈ tickets.keys)
  pool : TicketTree.Pool (Barrier.projectN 6 tickets) ts.all_ allHead none
  tkSpec : ∀ p ∈ b.domain,
    ts.tkAddr (b.tag p) ∈ ts.d.ids ∧
    ts.d.read (.ptr (ts.tkAddr (b.tag p))) = (toLex p, b.tag p)

theorem ticketRep12_empty :
    TicketRep12 ∅ TicketBook.empty .nil .nil .nil .nil ticketEmptyState := by
  have hp6 : Barrier.projectN (F := 6) 6 ∅ = ∅ := by
    apply Finmap.ext_lookup; intro i; simp
  have hp4 : Arena.project (F := 4) (Barrier.projectN (F := 6) 6 ∅) = ∅ := by
    rw [hp6]; apply Finmap.ext_lookup; intro i; simp
  refine ⟨hp4.symm ▸ TicketTree.empty_at _, rfl, .inl ⟨rfl, rfl, rfl⟩,
    TicketTree.Unique.empty, rfl, by simp [ticketEmptyState, TicketTree.Directory.area, TicketTree.empty, Columns.TreeMachine.names],
    fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ _ rd => by simp at rd,
    ⟨trivial, List.nodup_nil, by simp [ticketEmptyState, hp6, Arena.covered], rfl⟩,
    fun p ⟨i, hi⟩ => by cases hi⟩

/-- Every ticketed point `p ∈ b.domain` satisfies `PolyPage.PointAt12` at `ts.tkAddr (b.tag p)`. -/
theorem TicketRep12.pointAt12 {tickets b ttRoot ttCount ttPow allHead ts}
    (hr : TicketRep12 tickets b ttRoot ttCount ttPow allHead ts)
    {p : Point} (hp : p ∈ b.domain) :
    PointAt12 tickets (ts.tkAddr (b.tag p)) (RecordKeys.Row.ofPoint b.tag p) := by
  obtain ⟨hmem, hread⟩ := hr.tkSpec p hp
  have hrow := hr.ttAt.rows (ts.tkAddr (b.tag p)) hmem
  rw [Arena.project_lookup, Barrier.projectN_lookup] at hrow
  obtain ⟨row6, rd6, hproj4⟩ := Option.map_eq_some_iff.mp hrow
  obtain ⟨row12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd6
  refine ⟨row12, rd12, ?_, ?_, ?_⟩
  · have h0 := congrFun hproj4 0
    simpa [Arena.dataFields, Barrier.projectRow, TicketTree.Directory.row,
      TicketTree.payload, hread, RecordKeys.Row.ofPoint] using h0
  · have h1 := congrFun hproj4 1
    simpa [Arena.dataFields, Barrier.projectRow, TicketTree.Directory.row,
      TicketTree.payload, hread, RecordKeys.Row.ofPoint] using h1
  · have h3 := congrFun hproj4 3
    simpa [Arena.dataFields, Barrier.projectRow, TicketTree.Directory.row,
      TicketTree.payload, hread, RecordKeys.Row.ofPoint, powers] using h3

/-- `tickets` directly supplies `DirStored10` for `PhysJoinDelete` on every subset of `b.domain`. -/
theorem TicketRep12.dirStored10 {tickets b ttRoot ttCount ttPow allHead ts}
    (hr : TicketRep12 tickets b ttRoot ttCount ttPow allHead ts)
    {S : Finset Point} (hS : (↑S : Set Point) ⊆ b.domain) :
    DirStored10 (ticketDir b ts.tkAddr) (Barrier.projectN 2 tickets) S := by
  refine ⟨fun p hp => ?_, fun p hp q hq eq => ?_⟩
  · obtain ⟨row12, rd12, h0, h1, _⟩ := hr.pointAt12 (hS (Finset.mem_coe.mpr hp))
    refine ⟨Barrier.projectRow 2 row12, ?_, ?_, ?_⟩
    · rw [Barrier.projectN_lookup]; dsimp only [ticketDir]; rw [rd12]; rfl
    · simpa [Barrier.projectRow, RecordKeys.Row.ofPoint] using h0
    · simpa [Barrier.projectRow, RecordKeys.Row.ofPoint] using h1
  · have hpD := hS hp
    have hqD := hS hq
    obtain ⟨_, hrp⟩ := hr.tkSpec p hpD
    obtain ⟨_, hrq⟩ := hr.tkSpec q hqD
    change ts.tkAddr (b.tag p) = ts.tkAddr (b.tag q) at eq
    rw [eq] at hrp
    have hpair := hrp.symm.trans hrq
    have hlex : toLex p = toLex q := congrArg Prod.fst hpair
    exact congrArg ofLex hlex

/-- Exact row count: `tickets.keys.card = 2 * b.next`. -/
theorem TicketRep12.card_eq {tickets b ttRoot ttCount ttPow allHead ts}
    (hr : TicketRep12 tickets b ttRoot ttCount ttPow allHead ts) :
    tickets.keys.card = 2 * b.next := by
  rw [hr.keysEqArea, TicketTree.Directory.area,
    Finset.card_union_of_disjoint hr.ttAt.index.disjoint, hr.ttAt.count,
    separate_names_card ts.d.tree hr.ttAt.index.separate,
    ← contents_size ts.d.read ts.d.tree, hr.ttAt.model, hr.bookSize]
  omega

/-- Linear space bound `tickets.keys.card ≤ 2 * count` whenever `b.next ≤ count`. -/
theorem TicketRep12.card_le {tickets b ttRoot ttCount ttPow allHead ts count}
    (hr : TicketRep12 tickets b ttRoot ttCount ttPow allHead ts) (hcnt : b.next ≤ count) :
    tickets.keys.card ≤ 2 * count := by
  rw [hr.card_eq]; omega

private theorem stored_tree_ptrs {h : TicketTree.Rows} {ids : Finset ℕ} {t : Columns.TreeMachine.Tree}
    (hst : Columns.TreeMachine.Stored h t) (href : Columns.TreeMachine.References ids t)
    {i : ℕ} (hi : i ∈ Columns.TreeMachine.names t) :
    ∃ v, h.lookup i = some v ∧ ∀ j : Fin 4, ∀ x, v j = .ptr x → x ∈ ids ∪ Columns.TreeMachine.names t := by
  induction hst with
  | nil => simp [Columns.TreeMachine.names] at hi
  | @node c l y r read _ _ il ir =>
    obtain ⟨⟨pid, hpid, hdata⟩, ll, rr⟩ := href
    rcases Finset.mem_insert.mp hi with rfl | hsub
    · refine ⟨Columns.TreeMachine.record c l y r, read, fun j x hxj => ?_⟩
      fin_cases j
      · cases c <;> simp [Columns.TreeMachine.record, Columns.TreeMachine.colorWord,
          IntervalTree.BTree.Addressed.DirectoryMachine.row] at hxj
      · simp only [Columns.TreeMachine.record, IntervalTree.BTree.Addressed.DirectoryMachine.row,
          hdata] at hxj
        exact Finset.mem_union_left _ (Word.ptr.inj hxj ▸ hpid)
      · cases l with
        | nil => simp [Columns.TreeMachine.record, Columns.TreeMachine.root,
            IntervalTree.BTree.Addressed.DirectoryMachine.row] at hxj
        | node _ _ yl _ =>
          simp only [Columns.TreeMachine.record, Columns.TreeMachine.root,
            IntervalTree.BTree.Addressed.DirectoryMachine.row] at hxj
          exact Finset.mem_union_right _ (by rw [← Word.ptr.inj hxj]; simp [Columns.TreeMachine.names])
      · cases r with
        | nil => simp [Columns.TreeMachine.record, Columns.TreeMachine.root,
            IntervalTree.BTree.Addressed.DirectoryMachine.row] at hxj
        | node _ _ yr _ =>
          simp only [Columns.TreeMachine.record, Columns.TreeMachine.root,
            IntervalTree.BTree.Addressed.DirectoryMachine.row] at hxj
          exact Finset.mem_union_right _ (by rw [← Word.ptr.inj hxj]; simp [Columns.TreeMachine.names])
    · rcases Finset.mem_union.mp hsub with hL | hR
      · obtain ⟨v, hv, hfn⟩ := il ll hL
        refine ⟨v, hv, fun j x hxj => ?_⟩
        rcases Finset.mem_union.mp (hfn j x hxj) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (by simp [Columns.TreeMachine.names, h2])
      · obtain ⟨v, hv, hfn⟩ := ir rr hR
        refine ⟨v, hv, fun j x hxj => ?_⟩
        rcases Finset.mem_union.mp (hfn j x hxj) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (by simp [Columns.TreeMachine.names, h2])

/-- Every pointer in fields `0..5` of `tickets` points inside `tickets.keys` (for `Barrier.widen_framed 6`
and `PolyNav.BucketRep.closed6`). -/
theorem TicketRep12.closed6 {tickets b ttRoot ttCount ttPow allHead ts}
    (hr : TicketRep12 tickets b ttRoot ttCount ttPow allHead ts) :
    Closed6 tickets.keys tickets := by
  intro i row rd f a hptr
  have hiMem : i ∈ tickets.keys := Finmap.mem_of_lookup_eq_some rd
  refine Fin.addCases (m := 4) (n := 2)
    (motive := fun f => row (Fin.castAdd 6 f) = .ptr a → a ∈ tickets.keys)
    (fun j hptrJ => ?_) (fun k hptrK => ?_) f hptr
  · rw [hr.keysEqArea, TicketTree.Directory.area, Finset.mem_union] at hiMem
    have hproj : (Arena.project (Barrier.projectN 6 tickets)).lookup i =
        some (Arena.dataFields (Barrier.projectRow 6 row)) := by
      rw [Arena.project_lookup, Barrier.projectN_lookup, rd]; rfl
    have hdataJ : Arena.dataFields (Barrier.projectRow 6 row) j = .ptr a := by
      simpa [Arena.dataFields, Barrier.projectRow] using hptrJ
    rcases hiMem with hid | hnd
    · have heq := Option.some.inj (hproj.symm.trans (hr.ttAt.rows i hid))
      have hj := (congrFun heq j).symm.trans hdataJ
      fin_cases j
      · simp [TicketTree.Directory.row, TicketTree.payload] at hj
      · simp [TicketTree.Directory.row, TicketTree.payload] at hj
      · simp only [TicketTree.Directory.row, TicketTree.payload] at hj
        exact (hr.ownerNonPtr i hid a hj).elim
      · simp [TicketTree.Directory.row, TicketTree.payload] at hj
    · obtain ⟨v, hrd4, hval⟩ := stored_tree_ptrs hr.ttAt.index.stored hr.ttAt.index.references hnd
      have heq := Option.some.inj (hproj.symm.trans hrd4)
      rw [hr.keysEqArea, TicketTree.Directory.area]
      exact hval j a (heq ▸ hdataJ)
  · fin_cases k
    · exact (hr.metaClosed i row rd).1 a hptrK
    · exact (hr.metaClosed i row rd).2 a hptrK

/-- Updating fields `6..11` of any row in `tickets` leaves `TicketRep12` completely invariant! -/
theorem TicketRep12.updateExtra {tickets tickets' b ttRoot ttCount ttPow allHead ts}
    (hr : TicketRep12 tickets b ttRoot ttCount ttPow allHead ts)
    (hkeys : tickets'.keys = tickets.keys)
    (hproj : Barrier.projectN 6 tickets' = Barrier.projectN 6 tickets) :
    TicketRep12 tickets' b ttRoot ttCount ttPow allHead ts := by
  refine ⟨hproj.symm ▸ hr.ttAt, hr.ttRootEq, hr.ttNums, hr.ttUnique, hr.bookSize,
    hkeys.trans hr.keysEqArea, hr.ownerNonPtr, ?_, hproj.symm ▸ hr.pool, hr.tkSpec⟩
  intro i row' rd'
  have h1 := congrArg (fun m => m.lookup i) hproj
  rw [Barrier.projectN_lookup, Barrier.projectN_lookup, rd'] at h1
  cases rd : tickets.lookup i with
  | none => rw [rd] at h1; cases h1
  | some row =>
    rw [rd] at h1
    have heq := Option.some.inj h1
    have h4 : row' 4 = row 4 := congrFun heq 4
    have h5 : row' 5 = row 5 := congrFun heq 5
    rw [hkeys, h4, h5]
    exact hr.metaClosed i row rd

/-- Field-5 release spine on `tickets` directly at `F = 12` (for `Arena.sweepFrom 0 10 5`). -/
theorem TicketRep12.spine12 {tickets b ttRoot ttCount ttPow allHead ts}
    (hr : TicketRep12 tickets b ttRoot ttCount ttPow allHead ts) :
    Arena.SpineAt (F := 10) 5 tickets ts.all_ ∧
    ts.all_.Nodup ∧ ts.all_.toFinset = tickets.keys ∧
    allHead = Arena.front ts.all_ .nil := by
  have hkeys : ts.all_.toFinset = tickets.keys := by
    have hk := hr.pool.keys
    simp only [Arena.covered, Barrier.projectN_keys] at hk
    exact hk
  have hsp : Arena.SpineAt (F := 10) 5 tickets ts.all_ := by
    have aux : ∀ xs : List ℕ, TicketTree.Spine (Barrier.projectN 6 tickets) xs →
        Arena.SpineAt (F := 10) 5 tickets xs := by
      intro xs
      induction xs with
      | nil => intro _; trivial
      | cons a rest ih =>
        rintro ⟨⟨r6, rd6, hf⟩, tail⟩
        rw [Barrier.projectN_lookup] at rd6
        obtain ⟨r12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd6
        exact ⟨⟨r12, rd12, hf⟩, ih tail⟩
    exact aux ts.all_ hr.pool.chain
  exact ⟨hsp, hr.pool.nodup, hkeys, hr.pool.head⟩

end TicketRep

/-! ### 3. Read-Only Lookup (`ticketLookup12`) at `F = 12` -/

section TicketLookup

abbrev TicketRegs : ℕ := 28

private theorem stable_routine {R F K : ℕ} {P : Routine R F} (ok : RecordFields.Stable P) :
    RecordFields.Stable (RecordFields.routine P K) := by
  intro pc
  have h := ok pc
  cases op : P.code pc <;> simp_all [RecordFields.routine, RecordFields.fields, RecordFields.Allowed]

def lookupCore6 : Routine 23 6 :=
  .seq 0 TicketTree.begin_ TicketTree.search

private theorem lookupCore6_stable : RecordFields.Stable lookupCore6 := by
  have hBeg : RecordFields.Stable TicketTree.begin_ :=
    (RecordFields.script_stable _ _).seq (RecordFields.script_stable _ _) _
  have hSch : RecordFields.Stable TicketTree.search :=
    stable_routine (TicketTree.stable_find.bank 7)
  exact hBeg.seq hSch 0

/-- Read-only 12-field ticket lookup.
Inputs: `reg 0 = ttRoot`, `reg 6 = .scalar p.1`, `reg 13 = .scalar p.2`,
`reg 16 = ttCount`, `reg 17 = ttPow`, `reg 23 = allHead`.
Output: `reg 18 = .ptr (ts.tkAddr (b.tag p))` if `p ∈ b.domain`, else `.nil`.
Zero heap modifications, zero allocations, preserves `0, 6, 13, 16, 17, 23..27`. -/
def ticketLookup12 : Routine TicketRegs 12 :=
  .seq 22 ((ops [.assignment (.copy 6 26), .assignment (.copy 13 27)] : Script TicketRegs 12).code 22)
    (.seq 22 ((RecordFields.routine lookupCore6 6).bank 5)
      ((ops [.assignment (.copy 5 18), .assignment (.copy 26 6), .assignment (.copy 27 13)] :
        Script TicketRegs 12).code 22))

def ticketLookupRate : ℕ := 3 * TicketTree.factor + 64

theorem ticketLookup12_runs (s : PointerMachine.Store TicketRegs 12) {tickets frame : Rows 12}
    {b : TicketBook} {ts : TicketState} {p : Point} {j : ℕ}
    (hheap : s.heap = tickets ∪ frame) (hdis : tickets.Disjoint frame)
    (hr : TicketRep12 tickets b (s.reg 0) (s.reg 16) (s.reg 17) (s.reg 23) ts)
    (hlim : b.next ≤ 2 ^ (j + 1))
    (hx : s.reg 6 = .scalar p.1) (hy : s.reg 13 = .scalar p.2) :
    ∃ t, ticketLookup12.Runs s t (ticketLookupRate * (j + 1)) s.size ∧
      t.heap = s.heap ∧
      TicketRep12 tickets b (t.reg 0) (t.reg 16) (t.reg 17) (t.reg 23) ts ∧
      t.reg 6 = .scalar p.1 ∧ t.reg 13 = .scalar p.2 ∧
      t.reg 23 = s.reg 23 ∧
      (p ∈ b.domain → t.reg 18 = .ptr (ts.tkAddr (b.tag p))) ∧
      (p ∉ b.domain → t.reg 18 = .nil) := by
  let s1 := (s.put 26 (.scalar p.1)).put 27 (.scalar p.2)
  have ev1 : (ops [.assignment (.copy 6 26), .assignment (.copy 13 27)] : Script TicketRegs 12).exec s =
      some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hx, hy, s1]
  have step1 := ((ops [.assignment (.copy 6 26), .assignment (.copy 13 27)] : Script TicketRegs 12).sound 22 ev1).1
  -- Run `lookupCore6` on projected 6-field base store
  let s1Base : TicketTree.Full := ⟨(PointerMachine.Store.base (R := 23) (K := 5) s1).reg, Barrier.projectN 6 s1.heap⟩
  have h1Nums : TicketTree.Numbers s1Base b.next := by
    unfold TicketTree.Numbers
    have h16 : s1Base.reg 16 = s.reg 16 := rfl
    have h17 : s1Base.reg 17 = s.reg 17 := rfl
    rw [h16, h17]; exact hr.ttNums
  have hBeg := TicketTree.begin_runs s1Base h1Nums
  let mBase := TicketTree.loaded s1Base b.next
  have hAtS : TicketTree.At (Arena.project s1Base.heap) ts.d b := by
    have hproj : s1Base.heap = Barrier.projectN 6 tickets ∪ Barrier.projectN 6 frame := by
      change Barrier.projectN 6 s.heap = _
      rw [hheap, Barrier.projectN_union]
    have hloc : TicketTree.Local (Barrier.projectN 6 tickets) s1Base ts.d b :=
      ⟨hr.ttAt, h1Nums, hr.ttRootEq⟩
    exact (hloc.attach hproj (Barrier.projectN_disjoint 6 hdis)).directory
  have hArg : TicketTree.Argument s1Base ts.d p := ⟨hr.ttRootEq, hx, hy⟩
  let z4 := Primal.Physical.SecondaryEpoch.project mBase
  have hAtZ4 : TicketTree.At (z4.base (K := 7)).heap ts.d b := hAtS
  obtain ⟨u4, hFind, hu4Heap, hu4In, _, hu4Res⟩ :=
    TicketTree.find_runs (z4.base (K := 7)) hAtZ4 (TicketTree.input_loaded hArg b)
  have hFindBank := TicketTree.find.bank_runs (z4.extra (K := 7)) hFind
  rw [PointerMachine.Store.extend_base] at hFindBank
  have hSearch6 := RecordFields.Stable.runs (TicketTree.stable_find.bank 7) (Arena.metadata mBase.heap) hFindBank
  dsimp only [z4] at hSearch6
  rw [Primal.Physical.SecondaryEpoch.restore] at hSearch6
  let t6 : TicketTree.Full := RecordFields.store (Arena.metadata mBase.heap) (u4.extend (z4.extra (K := 7)))
  have ht6Heap : t6.heap = s1Base.heap := by
    change RecordFields.heap (Arena.metadata mBase.heap) u4.heap = s1Base.heap
    rw [hu4Heap]; exact Arena.heap_project _
  have ht6Core : lookupCore6.Runs s1Base t6 (TicketTree.fee ts.d.tree.depth + 50) s1Base.size := by
    have hsz : (z4.base (K := 7)).size = s1Base.size := by
      simp [z4, Primal.Physical.SecondaryEpoch.project, PointerMachine.Store.size, PointerMachine.Store.base, mBase,
        TicketTree.loaded, PointerMachine.Store.put, ClearRegisters.clean]
    exact (Routine.seq_runs 0 hBeg (hSearch6.mono le_rfl hsz.le)).mono (by omega) (max_le le_rfl le_rfl)
  -- Lift `lookupCore6` from `F = 6` to `F = 12` via `Stable.runs`
  have hLift12 := RecordFields.Stable.runs lookupCore6_stable (Barrier.extraN 6 s1.heap) ht6Core
  have hBank12 := (RecordFields.routine lookupCore6 6).bank_runs (PointerMachine.Store.extra (R := 23) (K := 5) s1) hLift12
  have hEqS1 : (RecordFields.store (Barrier.extraN 6 s1.heap) s1Base).extend (PointerMachine.Store.extra (R := 23) (K := 5) s1) = s1 := by
    have hb : RecordFields.store (Barrier.extraN 6 s1.heap) s1Base = PointerMachine.Store.base (R := 23) (K := 5) s1 := by
      refine PointerMachine.Store.mk.injEq .. |>.mpr ⟨rfl, Barrier.heap_projectN 6 s1.heap⟩
    rw [hb, PointerMachine.Store.extend_base]
  rw [hEqS1] at hBank12
  let s2 : PointerMachine.Store TicketRegs 12 :=
    (RecordFields.store (Barrier.extraN 6 s1.heap) t6).extend (PointerMachine.Store.extra (R := 23) (K := 5) s1)
  have hs2Heap : s2.heap = s.heap := by
    change RecordFields.heap (Barrier.extraN 6 s1.heap) t6.heap = s.heap
    rw [ht6Heap]; exact Barrier.heap_projectN 6 s.heap
  have hs2Reg : ∀ i : Fin 23, s2.reg (Fin.castAdd 5 i) = t6.reg i := fun i => by
    dsimp only [s2, PointerMachine.Store.extend, RecordFields.store]; exact Fin.addCases_left ..
  have hs2Hi : ∀ i : Fin 5, s2.reg (Fin.natAdd 23 i) = s1.reg (Fin.natAdd 23 i) := fun i => by
    dsimp only [s2, PointerMachine.Store.extend, RecordFields.store]; exact Fin.addCases_right ..
  have hs2_0 : s2.reg 0 = Columns.TreeMachine.root ts.d.tree := by
    have h0 := hs2Reg 0
    change s2.reg 0 = (u4.extend (z4.extra (K := 7))).reg (Fin.castAdd 7 0) at h0
    rw [h0, PointerMachine.Store.extend]; exact hu4In.rt
  have hs2_5 : s2.reg 5 = u4.reg 5 := by
    have h5 := hs2Reg 5
    change s2.reg 5 = (u4.extend (z4.extra (K := 7))).reg (Fin.castAdd 7 5) at h5
    rw [h5, PointerMachine.Store.extend]; rfl
  have hs2_16 : s2.reg 16 = .scalar b.next := by
    have h16 := hs2Reg 16
    change s2.reg 16 = (u4.extend (z4.extra (K := 7))).reg (Fin.natAdd 16 0) at h16
    rw [h16, PointerMachine.Store.extend]; rfl
  have hs2_17 : s2.reg 17 = .scalar (Perturb.serialExponent 3 b.next) := by
    have h17 := hs2Reg 17
    change s2.reg 17 = (u4.extend (z4.extra (K := 7))).reg (Fin.natAdd 16 1) at h17
    rw [h17, PointerMachine.Store.extend]; rfl
  have hs2_23 : s2.reg 23 = s.reg 23 := hs2Hi 0
  have hs2_26 : s2.reg 26 = .scalar p.1 := hs2Hi 3
  have hs2_27 : s2.reg 27 = .scalar p.2 := hs2Hi 4
  let t := ((s2.put 18 (u4.reg 5)).put 6 (.scalar p.1)).put 13 (.scalar p.2)
  have ev3 : (ops [.assignment (.copy 5 18), .assignment (.copy 26 6), .assignment (.copy 27 13)] :
      Script TicketRegs 12).exec s2 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, PointerMachine.Store.put, hs2_5, hs2_26, hs2_27, t]
  have step3 := ((ops [.assignment (.copy 5 18), .assignment (.copy 26 6), .assignment (.copy 27 13)] :
    Script TicketRegs 12).sound 22 ev3).1
  have hFull : ticketLookup12.Runs s t _ _ := Routine.seq_runs 22 step1 (Routine.seq_runs 22 hBank12 step3)
  have hPrice := TicketTree.price hr.ttAt hlim
  have hFeeLe : TicketTree.fee ts.d.tree.depth ≤ TicketTree.cost ts.d := by
    unfold TicketTree.cost; omega
  have hCost1 : (ops [.assignment (.copy 6 26), .assignment (.copy 13 27)] : Script TicketRegs 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  have hCost3 : (ops [.assignment (.copy 5 18), .assignment (.copy 26 6), .assignment (.copy 27 13)] :
      Script TicketRegs 12).cost ≤ 6 := by
    simp [ops, Script.cost]
  have hSz1B : s1Base.size = s.size := by simp [s1Base, PointerMachine.Store.size, s1, PointerMachine.Store.put]
  have hSz2 : s2.size = s.size := by simp [PointerMachine.Store.size, hs2Heap]
  refine ⟨t, hFull.mono (by unfold ticketLookupRate; nlinarith) (by rw [hSz1B, hSz2]; omega),
    hs2Heap, ?_, by simp [t, PointerMachine.Store.put], rfl, by simp [t, PointerMachine.Store.put, hs2_23], ?_, ?_⟩
  · refine ⟨hr.ttAt, by simp [t, PointerMachine.Store.put, hs2_0],
      .inr ⟨by simp [t, PointerMachine.Store.put, hs2_16], by simp [t, PointerMachine.Store.put, hs2_17]⟩,
      hr.ttUnique, hr.bookSize, hr.keysEqArea, hr.ownerNonPtr, hr.metaClosed, hr.pool, hr.tkSpec⟩
  · intro hpD
    have ht18 : t.reg 18 = u4.reg 5 := by simp [t, PointerMachine.Store.put]
    rw [ht18]
    rcases hr.ttAt.located hu4Res with ⟨_, hmiss⟩ | ⟨i, hiIds, tagVal, hptr, hfind, hread⟩
    · obtain ⟨k, hk⟩ := hpD; rw [hmiss] at hk; cases hk
    · obtain ⟨hTkIds, hTkRead⟩ := hr.tkSpec p hpD
      have hcoord : ts.d.coord i = ts.d.coord (ts.tkAddr (b.tag p)) := by
        simp [TicketTree.Directory.coord, hptr ▸ hread, hTkRead]
      have heq := hr.ttUnique.unique i hiIds (ts.tkAddr (b.tag p)) hTkIds hcoord
      rw [hptr, heq]
  · intro hpND
    have ht18 : t.reg 18 = u4.reg 5 := by simp [t, PointerMachine.Store.put]
    rw [ht18]
    rcases hr.ttAt.located hu4Res with ⟨hnil, _⟩ | ⟨_, _, tagVal, _, hfind, _⟩
    · exact hnil
    · exact (hpND ⟨tagVal, hfind⟩).elim

end TicketLookup

/-! ### 4. Widened Ticket Intern (`ticketIntern12`) via `Barrier.widen_framed 6` -/

section TicketIntern

def internClearList : List (Fin TicketRegs) :=
  [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22]

def internMiss : Routine TicketRegs 12 :=
  .seq 25 ((ClearRegisters.code internClearList).code 25)
    (.seq 25 ((Barrier.widen TicketTree.augment 6).bank 3)
      ((ops [.assignment (.copy 19 23), .assignment (.constant 1 25)] : Script TicketRegs 12).code 25))

/-- Widened 12-field ticket intern (`6 → 12` via `Barrier.widen_framed 6`).
Inputs: `reg 0 = ttRoot`, `reg 6 = .scalar p.1`, `reg 13 = .scalar p.2`,
`reg 16 = ttCount`, `reg 17 = ttPow`, `reg 23 = allHead`.
Outputs:
- `reg 18 = .ptr (ts'.tkAddr ((b.intern p).ret.tag p))`
- `reg 25 = .scalar 1` if `p ∉ b.domain` (`isNew = true`), `.nil` if `p ∈ b.domain` (`isNew = false`)
- Existing rows in `tickets` keep fields `6..11` completely untouched; newly allocated
  rows have fields `6..11` initialized to `.nil`; `frame` is completely preserved with
  zero assumptions on `frame`. -/
def ticketIntern12 : Routine TicketRegs 12 :=
  .seq 25 ticketLookup12
    (.seq 25 ((assign (.clear 22) : Script TicketRegs 12).code 25)
      (.branch (.equal 18 22) internMiss ((assign (.clear 25) : Script TicketRegs 12).code 25)))

def ticketInternRate : ℕ := ticketLookupRate + 54 * TicketTree.factor + 200

private theorem rbnode_size_insert_fresh {α : Type*} (cmp : α → α → Ordering)
    (t : RBNode α) (v : α) (hmiss : t.find? (cmp v) = none) :
    (t.insert cmp v).size = t.size + 1 := by
  have hins : ∀ (u : RBNode α), u.find? (cmp v) = none → (u.ins cmp v).size = u.size + 1 := by
    intro u
    induction u with
    | nil => intro _; simp [RBNode.ins, RBNode.size]
    | node c l x r il ir =>
      intro hm
      simp only [RBNode.find?] at hm
      cases hcmp : cmp v x with
      | eq => rw [hcmp] at hm; cases hm
      | lt =>
        rw [hcmp] at hm
        have hL := il hm
        have hbal1 : ∀ (a : RBNode α) (y : α) (b : RBNode α),
            (RBNode.balance1 a y b).size = a.size + b.size + 1 := by
          intro a y b
          unfold RBNode.balance1
          split <;> simp [RBNode.size] <;> omega
        cases c <;> simp [RBNode.ins, hcmp, hbal1, RBNode.size, hL] <;> omega
      | gt =>
        rw [hcmp] at hm
        have hR := ir hm
        have hbal2 : ∀ (a : RBNode α) (y : α) (b : RBNode α),
            (RBNode.balance2 a y b).size = a.size + b.size + 1 := by
          intro a y b
          unfold RBNode.balance2
          split <;> simp [RBNode.size] <;> omega
        cases c <;> simp [RBNode.ins, hcmp, hbal2, RBNode.size, hR] <;> omega
  have hsb : ∀ (u : RBNode α), u.setBlack.size = u.size := by
    intro u; cases u <;> rfl
  unfold RBNode.insert
  cases t.isRed <;> simp [hsb, hins t hmiss]

private theorem thread_meta_closed {h : Rows 6} {xs : List ℕ}
    (hm : Arena.Managed (F := 4) h xs) :
    ∀ i ∈ xs,
      (∀ a, Arena.metadata (F := 4) h i 0 = .ptr a → a ∈ xs) ∧
      (∀ a, Arena.metadata (F := 4) h i 1 = .ptr a → a ∈ xs) := by
  have aux : ∀ (p : Word) (ys : List ℕ),
      (∀ a, p = .ptr a → a ∈ xs) →
      (∀ y ∈ ys, y ∈ xs) →
      Arena.Thread (Arena.metadata (F := 4) h) p ys .nil →
      ∀ i ∈ ys,
        (∀ a, Arena.metadata (F := 4) h i 0 = .ptr a → a ∈ xs) ∧
        (∀ a, Arena.metadata (F := 4) h i 1 = .ptr a → a ∈ xs) := by
    intro p ys
    induction ys generalizing p with
    | nil => intro _ _ _ _ hi; cases hi
    | cons y rest ih =>
      intro hp hsub ⟨h0, h1, htail⟩ i hi
      rcases List.mem_cons.mp hi with rfl | hrest
      · refine ⟨fun a ha => hp a (h0.symm.trans ha), fun a ha => ?_⟩
        exact hsub a (.tail _ (Arena.front_mem (ha.symm.trans h1)))
      · exact ih (.ptr y) (fun a ha => Word.ptr.inj ha ▸ hsub y (.head _))
          (fun z hz => hsub z (.tail _ hz)) htail i hrest
  exact aux .nil xs (fun _ h => by cases h) (fun _ h => h) hm.thread

private theorem publish_miss_owner {h : TicketTree.Rows} {d : TicketTree.Directory} {b : TicketBook}
    (at_ : TicketTree.At h d b) {a : ℕ} (free : a ∉ h.keys)
    (s : Columns.TreeMachine.Mem) (p : Point) (payload : s.reg 5 = .ptr a)
    (heap : s.heap = h.insert a (TicketTree.encode (toLex p, b.next)))
    (rt : s.reg 0 = Columns.TreeMachine.root d.tree)
    (input : TicketTree.args (s.reg 6) (s.reg 13) (toLex p)) :
    ∃ t e, TicketTree.pointProbe.insertion.Runs s t (TicketTree.toll d) (s.size + 1) ∧
      t.reg 0 = Columns.TreeMachine.root e.tree ∧
      TicketTree.At t.heap e (b.push p) ∧ TicketTree.Change h t.heap d e ∧
      a ∈ e.ids ∧ e.read (.ptr a) = (toLex p, b.next) ∧
      e.owner = Function.update d.owner a (.scalar b.next) := by
  let v := (toLex p, b.next)
  let f := d.add a v
  have index : TicketTree.pointProbe.Index (Prod.fst ∘ f.read) f.ids s.heap d.tree := by
    rw [heap]; exact at_.enlarge free v
  have stored : TicketTree.Records s.heap f := by rw [heap]; exact at_.records free v
  have member : a ∈ f.ids := Finset.mem_insert_self ..
  have entry : f.read (.ptr a) = v := Function.update_self ..
  have arg : TicketTree.pointProbe.arg (s.reg 6) (s.reg 13) ((Prod.fst ∘ f.read) (s.reg 5)) := by
    rw [payload, Function.comp_apply, entry]; exact input
  obtain ⟨t, x, eq, go, ptr, next_, kept, apart⟩ :=
    TicketTree.pointProbe.insertion_runs s index rt ⟨a, member, payload⟩ arg
  let e : TicketTree.Directory := { f with tree := Columns.TreeMachine.changed d.tree x (Prod.fst ∘ f.read) }
  have model : Columns.TreeMachine.contents e.read e.tree = (b.push p).index.1 := by
    change Columns.TreeMachine.contents f.read (Columns.TreeMachine.changed d.tree x (Prod.fst ∘ f.read)) =
      (LineMap.write _ _ _).ret.1
    rw [Columns.TreeMachine.contents_changed, eq, payload, entry,
      show Columns.TreeMachine.contents f.read d.tree = b.index.1 from at_.contents_add free v,
      (LineMap.write_ok ..).1]
    rfl
  have count : e.ids.card = (b.push p).next := by
    change (insert a d.ids).card = b.next + 1
    rw [Finset.card_insert_of_notMem (show a ∉ d.ids from fun m => free (at_.resident m)), at_.count]
  refine ⟨t, e, go, ptr, ⟨next_, model, ?_, count⟩, ⟨Finset.subset_insert ..,
    fun _ m => at_.agree free v m, ?_, ?_, ?_⟩, member, entry, rfl⟩
  · intro i hi
    exact (kept i (Finset.disjoint_left.mp index.disjoint hi)
      (Finmap.mem_of_lookup_eq_some (stored i hi))).trans (stored i hi)
  · intro i m
    exact Function.update_of_ne (show i ≠ a from fun eq => free (eq ▸ at_.resident m)) ..
  · intro i ne live
    have diff : i ≠ a := fun eq => free (eq ▸ live)
    have same : s.heap.lookup i = h.lookup i := by rw [heap, Finmap.lookup_insert_of_ne _ diff]
    have inS : i ∈ s.heap.keys := by
      obtain ⟨w, rd⟩ := Finmap.mem_iff.mp live
      exact Finmap.mem_of_lookup_eq_some (same.trans rd)
    exact ⟨(kept i ne inS).trans same, apart i ne inS⟩
  · intro i live out hi
    exact (Finset.mem_insert.mp hi).elim (fun eq => free (eq ▸ live)) out

private theorem stitch_runs_keep4 {h frame : TicketTree.ArenaRows} {xs ys : List ℕ}
    (s : TicketTree.Wide) (heap : s.heap = h ∪ frame)
    (old : TicketTree.Spine h xs) (fresh : TicketTree.Spine h ys) (short : ys.length ≤ 2)
    (diff : List.Disjoint ys xs) (unique : ys.Nodup)
    (next : s.reg 19 = Arena.front ys .nil) (last : s.reg 23 = Arena.front xs .nil) :
    ∃ t k, (TicketTree.stitch.code 0).Runs s t 7 s.size ∧ t.heap = k ∪ frame ∧
      TicketTree.Joined h k ys xs s t ∧
      ∀ j r1 r2, h.lookup j = some r1 → k.lookup j = some r2 → r2 4 = r1 4 := by
  cases ys with
  | nil =>
    let t := (s.put 22 .nil).put 19 (s.reg 23)
    have ev : TicketTree.stitch.exec s = some t := by
      simp [TicketTree.stitch, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target,
        t, Store.put, next, Arena.front]
    refine ⟨t, h, (TicketTree.stitch.sound 0 ev).1.mono (by decide) le_rfl, heap,
      ⟨rfl, fun _ _ => rfl, old, by simpa [t, Store.put] using last, fun i hi => by
        simp [t, Store.put, Function.update_of_ne (show i ≠ 19 by omega),
          Function.update_of_ne (show i ≠ 22 by omega)]⟩,
      fun j r1 r2 h1 h2 => by rw [Option.some.inj (h1.symm.trans h2)]⟩
  | cons a ys =>
    obtain ⟨⟨r, rd, link⟩, tail⟩ := fresh
    have hit : s.heap.lookup a = some r := by
      rw [heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
    have old_ : a ∉ xs := fun ha => diff (.head _) ha
    cases ys with
    | nil =>
      let k := TicketTree.tailLink h a r xs
      let t : TicketTree.Wide := ⟨((s.put 22 .nil).put 20 .nil).reg, k ∪ frame⟩
      have write : s.heap.insert a (Function.update r 5 (s.reg 23)) = k ∪ frame := by
        rw [heap, Finmap.insert_union, last]; rfl
      have ev : TicketTree.stitch.exec s = some t := by
        simp [TicketTree.stitch, assign, Merger.Physical.BridgeCode.load, Script.exec, Atom.exec,
          Assignment.eval, Comparison.target, t, Store.put, next, Arena.front, hit, link, write]
      refine ⟨t, k, (TicketTree.stitch.sound 0 ev).1.mono (by decide) le_rfl, rfl,
        ⟨TicketTree.tail_data rd _, fun i miss => Finmap.lookup_insert_of_ne _ (mt List.mem_singleton.mpr miss),
          TicketTree.tail_spine old old_ r, next, fun i hi => by
            simp [t, Store.put, Function.update_of_ne (show i ≠ 20 by omega),
              Function.update_of_ne (show i ≠ 22 by omega)]⟩,
        fun j r1 r2 h1 h2 => ?_⟩
      by_cases hja : j = a
      · subst hja
        have hr1 : r1 = r := Option.some.inj (h1.symm.trans rd)
        have hr2 : r2 = Function.update r 5 (Arena.front xs .nil) := by
          simp only [k, TicketTree.tailLink, Finmap.lookup_insert, Option.some.injEq] at h2
          exact h2.symm
        subst hr1; rw [hr2]; rfl
      · rw [show k.lookup j = h.lookup j from Finmap.lookup_insert_of_ne _ hja] at h2
        rw [Option.some.inj (h1.symm.trans h2)]
    | cons b ys =>
      have empty : ys = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at short; omega)
      subst ys
      obtain ⟨⟨v, read, _⟩, _⟩ := tail
      have hit' : s.heap.lookup b = some v := by
        rw [heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read), read]
      have no : b ∉ xs := fun hb => diff (.tail _ (.head _)) hb
      have ne : a ≠ b := by simpa using unique
      let k := TicketTree.tailLink h b v xs
      let t : TicketTree.Wide := ⟨((s.put 22 .nil).put 20 (.ptr b)).reg, k ∪ frame⟩
      have write : s.heap.insert b (Function.update v 5 (s.reg 23)) = k ∪ frame := by
        rw [heap, Finmap.insert_union, last]; rfl
      have ev : TicketTree.stitch.exec s = some t := by
        simp [TicketTree.stitch, assign, Merger.Physical.BridgeCode.load, Script.exec, Atom.exec,
          Assignment.eval, Comparison.target, t, Store.put, next, Arena.front, hit, hit', link, write]
      refine ⟨t, k, (TicketTree.stitch.sound 0 ev).1.mono (by decide) le_rfl, rfl,
        ⟨TicketTree.tail_data read _, fun i miss => Finmap.lookup_insert_of_ne _ (fun eq => miss (by simp [eq])),
          ⟨⟨r, (Finmap.lookup_insert_of_ne _ ne).trans rd, link⟩, TicketTree.tail_spine old no v⟩, next,
          fun i hi => by
            simp [t, Store.put, Function.update_of_ne (show i ≠ 20 by omega),
              Function.update_of_ne (show i ≠ 22 by omega)]⟩,
        fun j r1 r2 h1 h2 => ?_⟩
      by_cases hjb : j = b
      · subst hjb
        have hr1 : r1 = v := Option.some.inj (h1.symm.trans read)
        have hr2 : r2 = Function.update v 5 (Arena.front xs .nil) := by
          simp only [k, TicketTree.tailLink, Finmap.lookup_insert, Option.some.injEq] at h2
          exact h2.symm
        subst hr1; rw [hr2]; rfl
      · rw [show k.lookup j = h.lookup j from Finmap.lookup_insert_of_ne _ hjb] at h2
        rw [Option.some.inj (h1.symm.trans h2)]

private theorem augment_miss_runs {h frame : TicketTree.ArenaRows} {d : TicketTree.Directory}
    {b : TicketBook} {xs : List ℕ} {p : Point}
    (s : TicketTree.Wide) (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (rep : TicketTree.Local h (TicketTree.core s) d b) (start : s.reg 19 = .nil)
    (old : TicketTree.Pool h xs (s.reg 23) none)
    (x : s.reg 6 = .scalar p.1) (y : s.reg 13 = .scalar p.2)
    (one : TicketTree.Unique d b) (hmiss : p ∉ b.domain)
    (howner : ∀ i ∈ d.ids, ∀ a, d.owner i ≠ .ptr a)
    (hmeta : ∀ i row, h.lookup i = some row →
      (∀ a, row 4 = .ptr a → a ∈ h.keys) ∧ (∀ a, row 5 = .ptr a → a ∈ h.keys)) :
    let c := (b.intern p).ret
    ∃ t k e zs, TicketTree.augment.Runs s t (49 + 18 * TicketTree.cost d) (s.size + 2) ∧
      t.heap = k ∪ frame ∧ k.Disjoint frame ∧ TicketTree.Extends h k d e ∧
      TicketTree.Local k (TicketTree.core t) e c ∧ TicketTree.Pool k zs (t.reg 19) none ∧
      TicketTree.Unique e c ∧
      (∃ i ∈ e.ids, t.reg 18 = .ptr i ∧ e.read (.ptr i) = (toLex p, c.tag p)) ∧
      (∀ i ∈ e.ids, ∀ a, e.owner i ≠ .ptr a) ∧
      (∀ i row, k.lookup i = some row →
        (∀ a, row 4 = .ptr a → a ∈ k.keys) ∧ (∀ a, row 5 = .ptr a → a ∈ k.keys)) := by
  have hfindNone : b.index.find? (toLex p) = none := by
    cases hf : b.index.find? (toLex p) with
    | none => rfl
    | some k => exact (hmiss ⟨k, hf⟩).elim
  have hbPush : (b.intern p).ret = b.push p := by
    simp [TicketBook.intern, (LineMap.lookup_ok b.index p).1, hfindNone]
  -- Run `TicketTree.intern` on a guaranteed miss, retaining `e.owner = Function.update d.owner a (.scalar b.next)`
  let sCore := TicketTree.core s
  have hAtt := rep.attach heap dis
  have hArg : TicketTree.Argument sCore d p := ⟨hAtt.root_, x, y⟩
  let loadedS := TicketTree.loaded sCore b.next
  let w0 := TicketTree.low loadedS
  have hAt0 : TicketTree.At w0.heap d b := hAtt.directory
  have hIn0 := TicketTree.input_loaded hArg b
  obtain ⟨aFind, opFind, hFindHeap, preFind, nilFind, resFind⟩ := TicketTree.find_runs w0.base hAt0 hIn0
  have goFind := TicketTree.find.bank_runs w0.extra opFind
  rw [Store.extend_base] at goFind
  let uFind := aFind.extend w0.extra
  have huFindBase : uFind.base = aFind := Store.base_extend ..
  have huFindHeap : uFind.heap = w0.heap := hFindHeap
  have hFindNil : uFind.reg 5 = .nil := by
    have hres : TicketTree.result d.ids d.read (uFind.reg 5) (TicketTree.query d.read (toLex p) d.tree) := by
      change TicketTree.result d.ids d.read (uFind.base.reg 5) _; rw [huFindBase]; exact resFind
    rcases hAt0.located hres with ⟨hnil, _⟩ | ⟨_, _, j, _, hf, _⟩
    · exact hnil
    · rw [hfindNone] at hf; cases hf
  have hDecMiss : TicketTree.decideMiss.target uFind = some true := by
    have h15 : uFind.reg 15 = .nil := by change uFind.base.reg 15 = .nil; rw [huFindBase]; exact nilFind
    simp [TicketTree.decideMiss, Comparison.target, hFindNil, h15]
  -- Run `newPoint` with `publish_miss_owner`
  have hInU : TicketTree.Input uFind.base b d p := huFindBase.symm ▸ preFind
  obtain ⟨aAlloc, opAlloc, inA, ptrA, insA⟩ := TicketTree.allocate_runs uFind hInU
  obtain ⟨uSave, opSave, inU, heapSave, keptSave, bankSave⟩ := TicketTree.save_runs aAlloc inA true
  let pid := MakeRecord.fresh uFind.heap
  obtain ⟨wPub, e, goPub, rootPub, okPub, chgPub, memPub, rdPub, ownPub⟩ :=
    publish_miss_owner (huFindHeap.symm ▸ hAt0) (fresh_notMem uFind.heap) uSave.base p
      (keptSave.trans ptrA) (heapSave.trans insA) inU.rt inU.coord
  have callPub := TicketTree.pointProbe.insertion.bank_runs uSave.extra goPub
  rw [PointerMachine.Store.extend_base] at callPub
  let tNew := wPub.extend uSave.extra
  have opNew : TicketTree.newPoint.Runs uFind tNew (TicketTree.toll d + 22) (uFind.size + 2) := by
    have main := Routine.seq_runs 0 opAlloc (Routine.seq_runs 0 opSave callPub)
    have cap : aAlloc.size ≤ uFind.size + 1 := opAlloc.output_size
    have szU : uSave.base.size = aAlloc.size := congrArg (fun m => m.keys.card) heapSave
    exact main.mono (by omega) (by omega)
  have opChoose : TicketTree.choose.Runs uFind tNew (TicketTree.toll d + 23) (uFind.size + 2) :=
    (Routine.branch_runs (Q := (TicketTree.save false).code 0) hDecMiss opNew).mono (by omega) (by omega)
  have opIntern : TicketTree.intern.Runs w0 tNew (TicketTree.cost d) (w0.size + 2) := by
    have full := Routine.seq_runs 0 goFind opChoose
    have eqSz : uFind.size = w0.size := congrArg (fun m => m.keys.card) huFindHeap
    have hbaseSz : (PointerMachine.Store.base (K := 3) w0).size = w0.size := rfl
    exact full.mono (by unfold TicketTree.cost; omega) (by rw [hbaseSz, eqSz]; omega)
  have hReadyNew : TicketTree.Ready tNew e (b.intern p).ret p := by
    rw [hbPush]
    have hwritten : (b.push p).tag p = b.next := by
      simp [TicketBook.tag, TicketBook.push, LineMap.read_write]
    have hsame : ∀ j : Fin 3, tNew.extra j = uSave.extra j := fun j => by simp [tNew, Store.extra, Store.extend]
    rw [ptrA] at bankSave
    refine ⟨okPub, ?_, pid, memPub, ⟨(hsame 0).trans bankSave.1, (hsame 1).trans bankSave.2.1,
      (hsame 2).trans bankSave.2.2⟩, hwritten ▸ rdPub⟩
    change tNew.base.reg 0 = _; rw [show tNew.base = wPub from Store.base_extend ..]; exact rootPub
  -- Wrap `intern` in `Arena.program` + `begin_` = `TicketTree.issue`
  obtain ⟨tIss, ys, runArena, viewArena, hmArena, partArena, hdArena, _, sameMeta⟩ :=
    IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationArena.track_runs TicketTree.intern TicketTree.grows
      loadedS ((TicketTree.loaded_head sCore b.next).1.trans start) (TicketTree.loaded_head sCore b.next).2 opIntern
  change TicketTree.low tIss = tNew at viewArena
  have hLive : sCore.heap.keys ⊆ tIss.heap.keys := by
    obtain ⟨_, _, walk⟩ := opIntern
    have mono : ∀ {v w : TicketTree.intern.machine.State} {time peak},
        FingerTree.Code.Flow.Trace TicketTree.intern.machine v w time peak → v.heap.keys ⊆ w.heap.keys := by
      intro v w time peak path
      induction path with
      | refl => exact Finset.Subset.refl _
      | @step v w _ _ _ st _ ih =>
        exact (AllocationPhase.segment st (TicketTree.grows v.pc)).trans ih
      | weaken _ _ _ ih => exact ih
    have inc : w0.heap.keys ⊆ tNew.heap.keys := mono walk
    rw [← viewArena] at inc
    simpa [w0, TicketTree.low, loadedS, TicketTree.loaded, Store.put, ClearRegisters.clean] using inc
  have hChg : TicketTree.Change (TicketTree.low sCore).heap (TicketTree.low tIss).heap d e := by
    rw [viewArena]; exact huFindHeap ▸ chgPub
  have hKept : ∀ i ∈ sCore.heap.keys, i ∉ d.area → tIss.heap.lookup i = sCore.heap.lookup i := by
    intro i hi miss
    have live : i ∈ (TicketTree.low sCore).heap.keys := by simpa [TicketTree.low] using hi
    have ext := (hChg.outside live miss).1
    change (Arena.project tIss.heap).lookup i = (Arena.project (F := 4) sCore.heap).lookup i at ext
    have sm : Arena.metadata (F := 4) tIss.heap i = Arena.metadata (F := 4) sCore.heap i := sameMeta i hi
    rw [← Arena.heap_project (F := 4) tIss.heap, RecordFields.lookup, sm, ext,
      ← RecordFields.lookup, Arena.heap_project]
  have hRunIss : TicketTree.issue.Runs sCore tIss (41 + 18 * TicketTree.cost d) (sCore.size + 2) := by
    have full := Routine.seq_runs 0 (TicketTree.begin_runs sCore hAtt.count) runArena
    have szW0 : w0.size = sCore.size := by
      simp [w0, TicketTree.low, Store.size, loadedS, TicketTree.loaded, Store.put, ClearRegisters.clean]
    exact full.mono le_rfl (by rw [szW0]; omega)
  have hPost : TicketTree.Ready (TicketTree.low tIss) e (b.intern p).ret p := viewArena ▸ hReadyNew
  obtain ⟨_, _, hCnt, _⟩ := hPost.located
  have hOutside : Disjoint frame.keys e.area := by
    apply Finset.disjoint_left.mpr
    intro i hi
    have prior : i ∈ (TicketTree.low sCore).heap.keys := by simpa [TicketTree.low] using hAtt.active hi
    exact (hChg.outside prior (Finset.disjoint_left.mp hAtt.isolated hi)).2
  have hIssued : TicketTree.Issued frame.keys sCore tIss d e b p :=
    ⟨⟨hPost.valid, .inr ⟨hCnt.1, hCnt.2.1⟩, hPost.rt, hAtt.active.trans hLive, hOutside⟩,
      hPost, hChg, hKept, hLive, sameMeta, ys, hmArena, partArena, hdArena⟩
  -- Detach frame (mirrors `TicketTree.call`)
  have hSameFrame : ∀ i ∈ frame.keys, tIss.heap.lookup i = frame.lookup i := fun i hi => by
    rw [hIssued.kept i (hAtt.active hi) (Finset.disjoint_left.mp hAtt.isolated hi)]
    change s.heap.lookup i = frame.lookup i
    rw [heap, Finmap.lookup_union_right (fun m => dis i m hi)]
  set k0 := TicketTree.localRows tIss.heap frame with hk0Def
  obtain ⟨eqIss, sepIss, repIss⟩ := hIssued.ready.detach hSameFrame
  have hExp := hIssued.expanded heap dis eqIss sepIss
  have hOut : TicketTree.Output h frame tIss d (b.intern p).ret p k0 e := by
    refine ⟨eqIss, sepIss, hExp, ?_, repIss, ?_, ?_, hChg.stable, hChg.linked, ?_⟩
    · have sz := hRunIss.output_size
      unfold PointerMachine.Store.size at sz
      change tIss.heap.keys.card ≤ s.heap.keys.card + 2 at sz
      rw [eqIss, ← hk0Def, heap, TicketTree.split_size (hk0Def ▸ sepIss), TicketTree.split_size dis] at sz
      omega
    · obtain ⟨i, m, w, r⟩ := hPost.located
      exact ⟨i, m, w.2.2, (repIss.model.rows i m).trans (by rw [TicketTree.Directory.row, r])⟩
    · obtain ⟨i, m, w, r⟩ := hPost.located
      exact ⟨i, m, w.2.2, r⟩
    · intro i hi
      have new_ := hChg.grows hi
      refine ⟨new_, ?_⟩
      rw [repIss.model.rows i new_, rep.model.rows i hi, TicketTree.Directory.row,
        TicketTree.Directory.row, hChg.stable i hi, hChg.linked i hi]
  -- Stitch onto field-5 pool (mirrors `TicketTree.augment_runs`)
  let wMid := tIss.extend (PointerMachine.Store.extra (K := 1) s)
  have goIss := TicketTree.issue.bank_runs (PointerMachine.Store.extra (K := 1) s) hRunIss
  dsimp only [sCore, TicketTree.core] at goIss
  rw [PointerMachine.Store.extend_base] at goIss
  have sub : h.keys ⊆ k0.keys := hk0Def ▸ hExp.live
  obtain ⟨ys0, hm0, part0, hd0⟩ := hExp.fresh
  have part0' : ys0.toFinset = k0.keys \ h.keys := hk0Def ▸ part0
  have small0 : ys0.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup hm0.nodup, part0', Finset.card_sdiff_of_subset sub]
    have := hOut.bound; omega
  have apart0 : List.Disjoint ys0 xs := by
    intro i hi hx
    have inside := List.mem_toFinset.mpr hi
    rw [part0'] at inside
    exact (Finset.mem_sdiff.mp inside).2 (old.keys ▸ Arena.covered_subset none _ (List.mem_toFinset.mpr hx))
  have prior0 := TicketTree.spine_meta old.chain (hk0Def ▸ sub) hExp.meta_
  obtain ⟨uFin, gFin, end_, eqFin, joinFin, h4Eq⟩ :=
    stitch_runs_keep4 wMid eqIss prior0 (TicketTree.managed_spine hm0) small0 apart0 hm0.nodup hd0 old.head
  have fullRun := Routine.seq_runs 0 goIss end_
  have keysFin : gFin.keys = k0.keys := by
    rw [← Arena.project_keys (F := 4) gFin, joinFin.data, Arena.project_keys]
  have storedFin : TicketTree.At (Arena.project gFin) e (b.intern p).ret :=
    joinFin.data.symm ▸ repIss.model
  obtain ⟨tid, htidMem, htidWord, htidRead⟩ := hOut.located
  -- Prove `metaClosed` on `gFin`
  have hMetaK0 : ∀ i row, k0.lookup i = some row →
      (∀ a, row 4 = .ptr a → a ∈ k0.keys) ∧ (∀ a, row 5 = .ptr a → a ∈ k0.keys) := by
    intro i row rd
    have rd' : (TicketTree.localRows tIss.heap frame).lookup i = some row := rd
    have hiK : i ∈ k0.keys := Finmap.mem_of_lookup_eq_some rd
    by_cases hiH : i ∈ h.keys
    · obtain ⟨rOld, rdOld⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hiH)
      have hmEq := hExp.meta_ i hiH
      have h4 : row 4 = rOld 4 := by
        have := congrFun hmEq 0
        simp only [Arena.metadata, Arena.linkFields, rd', rdOld, Option.map_some, Option.getD_some] at this
        exact this
      have h5 : row 5 = rOld 5 := by
        have := congrFun hmEq 1
        simp only [Arena.metadata, Arena.linkFields, rd', rdOld, Option.map_some, Option.getD_some] at this
        exact this
      exact ⟨fun a ha => sub ((hmeta i rOld rdOld).1 a (h4 ▸ ha)),
        fun a ha => sub ((hmeta i rOld rdOld).2 a (h5 ▸ ha))⟩
    · have hiYs : i ∈ ys0 := List.mem_toFinset.mp (part0'.symm ▸ Finset.mem_sdiff.mpr ⟨hiK, hiH⟩)
      have hcl := thread_meta_closed hm0 i hiYs
      have hsubY : ∀ a ∈ ys0, a ∈ k0.keys := fun a ha =>
        (Finset.mem_sdiff.mp (part0' ▸ List.mem_toFinset.mpr ha)).1
      refine ⟨fun a ha => hsubY a (hcl.1 a (by simp [Arena.metadata, Arena.linkFields, rd', ha])),
        fun a ha => hsubY a (hcl.2 a (by simp [Arena.metadata, Arena.linkFields, rd', ha]))⟩
  have hMetaG : ∀ i row, gFin.lookup i = some row →
      (∀ a, row 4 = .ptr a → a ∈ gFin.keys) ∧ (∀ a, row 5 = .ptr a → a ∈ gFin.keys) := by
    intro i row rd
    have hiK : i ∈ k0.keys := keysFin ▸ Finmap.mem_of_lookup_eq_some rd
    have hMemAll : i ∈ ys0 ++ xs := by
      have h1 : (ys0 ++ xs).toFinset = gFin.keys := by
        rw [List.toFinset_append, keysFin, part0']
        have hx : xs.toFinset = h.keys := by
          have := old.keys; simp only [Arena.covered] at this; exact this
        rw [hx, Finset.sdiff_union_of_subset sub]
      exact List.mem_toFinset.mp (h1.symm ▸ keysFin.symm ▸ hiK)
    have h5 : ∀ a, row 5 = .ptr a → a ∈ gFin.keys := by
      have aux5 : ∀ l : List ℕ, TicketTree.Spine gFin l → (∀ z ∈ l, z ∈ gFin.keys) →
          i ∈ l → ∀ a, row 5 = .ptr a → a ∈ gFin.keys := by
        intro l hsp hsubL hiL a ha
        induction l with
        | nil => cases hiL
        | cons x rest ih =>
          obtain ⟨⟨rx, rdx, hfx⟩, htail⟩ := hsp
          rcases List.mem_cons.mp hiL with rfl | hrest
          · have : rx = row := Option.some.inj (rdx.symm.trans rd)
            subst this
            exact hsubL a (.tail _ (Arena.front_mem (ha.symm.trans hfx)))
          · exact ih htail (fun z hz => hsubL z (.tail _ hz)) hrest
      have hAllSub : ∀ z ∈ ys0 ++ xs, z ∈ gFin.keys := fun z hz => by
        have h1 : (ys0 ++ xs).toFinset = gFin.keys := by
          rw [List.toFinset_append, keysFin, part0']
          have hx : xs.toFinset = h.keys := by
            have := old.keys; simp only [Arena.covered] at this; exact this
          rw [hx, Finset.sdiff_union_of_subset sub]
        exact h1 ▸ List.mem_toFinset.mpr hz
      exact aux5 (ys0 ++ xs) joinFin.spine hAllSub hMemAll
    obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hiK)
    exact ⟨fun a ha => keysFin.symm ▸ (hMetaK0 i r0 rd0).1 a ((h4Eq i r0 row rd0 rd).symm.trans ha), h5⟩
  refine ⟨uFin, gFin, e, ys0 ++ xs,
    fullRun.mono (by omega) (max_le le_rfl goIss.output_size), eqFin, ?_,
    ⟨keysFin.symm ▸ sub, ?_, keysFin.symm ▸ hOut.bound, ?_⟩,
    repIss.transfer storedFin (joinFin.held 0 (by decide)) (joinFin.held 16 (by decide)) (joinFin.held 17 (by decide)),
    ⟨joinFin.spine, List.nodup_append.mpr ⟨hm0.nodup, old.nodup, fun _ hi _ hj eq => apart0 hi (eq.symm ▸ hj)⟩, ?_, joinFin.head⟩,
    hOut.unique rep one, ⟨tid, htidMem, (joinFin.held 18 (by decide)).trans htidWord, htidRead⟩, ?_, hMetaG⟩
  · intro i hi; exact sepIss i (show i ∈ k0.keys by rw [← keysFin]; exact hi)
  · intro a ha miss
    have no : a ∉ ys0 := fun mem => (Finset.mem_sdiff.mp (part0' ▸ List.mem_toFinset.mpr mem)).2 ha
    rw [joinFin.other a no]; exact hExp.kept a ha miss
  · intro a ha
    have old_ : a ∈ h.keys := rep.model.areaKeys (Finset.mem_union_left _ ha)
    have no : a ∉ ys0 := fun mem => (Finset.mem_sdiff.mp (part0' ▸ List.mem_toFinset.mpr mem)).2 old_
    refine ⟨(hOut.survives a ha).1, hOut.coord ha, ?_⟩
    rw [joinFin.other a no, ← Arena.heap_project (F := 4) (TicketTree.localRows tIss.heap frame),
      RecordFields.lookup, hExp.meta_ _ old_, (hOut.survives a ha).2, ← RecordFields.lookup, Arena.heap_project]
  · rw [List.toFinset_append, Arena.covered_union, keysFin, part0', old.keys, Finset.sdiff_union_of_subset sub]
  · intro i hi a hptr
    rw [ownPub] at hptr
    by_cases heq : i = uFind.heap.keys.sup Nat.succ
    · subst heq; simp at hptr
    · rw [Function.update_of_ne heq] at hptr
      have hiD : i ∈ d.ids := by
        have hspan := hOut.span rep one memPub (by simp [TicketTree.Directory.coord, rdPub])
        rw [hspan] at hi
        exact (Finset.mem_insert.mp hi).resolve_left heq
      exact howner i hiD a hptr

theorem ticketIntern12_runs (s : PointerMachine.Store TicketRegs 12) {tickets frame : Rows 12}
    {b : TicketBook} {ts : TicketState} {p : Point} {j : ℕ}
    (hheap : s.heap = tickets ∪ frame) (hdis : tickets.Disjoint frame)
    (hr : TicketRep12 tickets b (s.reg 0) (s.reg 16) (s.reg 17) (s.reg 23) ts)
    (hlim : b.next ≤ 2 ^ (j + 1))
    (hx : s.reg 6 = .scalar p.1) (hy : s.reg 13 = .scalar p.2) :
    let b' := (b.intern p).ret
    ∃ t tickets' ts' work,
      ticketIntern12.Runs s t work (s.size + 3) ∧
      work ≤ ticketInternRate * (j + 1) ∧
      t.heap = tickets' ∪ frame ∧ tickets'.Disjoint frame ∧
      TicketRep12 tickets' b' (t.reg 0) (t.reg 16) (t.reg 17) (t.reg 23) ts' ∧
      t.reg 18 = .ptr (ts'.tkAddr (b'.tag p)) ∧
      t.reg 25 = (if p ∈ b.domain then .nil else .scalar 1) ∧
      tickets.keys ⊆ tickets'.keys ∧
      (∀ q ∈ b.domain, ts'.tkAddr (b'.tag q) = ts.tkAddr (b.tag q)) ∧
      (∀ i ∈ ts.d.ids, tickets'.lookup i = tickets.lookup i) ∧
      (∀ i ∈ tickets.keys, ∀ row row', tickets.lookup i = some row → tickets'.lookup i = some row' →
        ∀ k : Fin 6, row' (Fin.natAdd 6 k) = row (Fin.natAdd 6 k)) ∧
      (∀ i ∈ tickets'.keys \ tickets.keys, ∀ row', tickets'.lookup i = some row' →
        ∀ k : Fin 6, row' (Fin.natAdd 6 k) = .nil) := by
  dsimp only
  -- Step 1: read-only lookup
  obtain ⟨s1, runLk, hs1Heap, hr1, hs1_6, hs1_13, hs1_23, hHit, hMiss⟩ :=
    ticketLookup12_runs s hheap hdis hr hlim hx hy
  let s2 := s1.put 22 .nil
  have ev2 : (assign (.clear 22) : Script TicketRegs 12).exec s1 = some s2 := rfl
  have step2 := ((assign (.clear 22) : Script TicketRegs 12).sound 25 ev2).1
  have hs1Sz : s1.size = s.size := by simp [PointerMachine.Store.size, hs1Heap]
  have hs2Sz : s2.size = s.size := by simp [s2, PointerMachine.Store.put, PointerMachine.Store.size, hs1Heap]
  by_cases hpD : p ∈ b.domain
  · -- HIT branch: zero heap changes, `b' = b`
    obtain ⟨tid, htid⟩ := hpD
    have hbEq : (b.intern p).ret = b := by
      simp [TicketBook.intern, (LineMap.lookup_ok b.index p).1, htid]
    have h18 : s2.reg 18 = .ptr (ts.tkAddr (b.tag p)) := by
      simp [s2, PointerMachine.Store.put, hHit ⟨tid, htid⟩]
    have h22 : s2.reg 22 = .nil := by simp [s2, PointerMachine.Store.put]
    have hbr : (Comparison.equal 18 22).target s2 = some false := by
      simp [Comparison.target, h18, h22]
    let t := s2.put 25 .nil
    have ev3 : (assign (.clear 25) : Script TicketRegs 12).exec s2 = some t := rfl
    have step3 := ((assign (.clear 25) : Script TicketRegs 12).sound 25 ev3).1
    have hrun : ticketIntern12.Runs s t _ _ := Routine.seq_runs 25 runLk
      (Routine.seq_runs 25 step2 (Routine.branch_runs (P := internMiss) hbr step3))
    have hpkHit : max s.size (max s1.size (max s2.size s2.size)) ≤ s.size + 3 := by
      rw [hs1Sz, hs2Sz]; omega
    refine ⟨t, tickets, ts, _, hrun.mono le_rfl hpkHit, ?_,
      hs1Heap.trans hheap, hdis, ?_, ?_, ?_, Finset.Subset.refl _, ?_,
      fun _ _ => rfl, ?_, fun i hi => by simp at hi⟩
    · have hc2 : (assign (.clear 22) : Script TicketRegs 12).cost ≤ 2 := by simp [assign, Script.cost]
      have hc3 : (assign (.clear 25) : Script TicketRegs 12).cost ≤ 2 := by simp [assign, Script.cost]
      unfold ticketInternRate; nlinarith
    · rw [hbEq]
      simpa [t, s2, PointerMachine.Store.put] using hr1
    · rw [hbEq]; simpa [t, PointerMachine.Store.put] using h18
    · simp [t, PointerMachine.Store.put, show p ∈ b.domain from ⟨tid, htid⟩]
    · intro q _; rw [hbEq]
    · intro i _ row row' rd1 rd2 k
      rw [Option.some.inj (rd1.symm.trans rd2)]
  · -- MISS branch: run `internMiss` (`Barrier.widen TicketTree.augment 6`)
    have hfindNone : b.index.find? (toLex p) = none := by
      cases hf : b.index.find? (toLex p) with
      | none => rfl
      | some k => exact (hpD ⟨k, hf⟩).elim
    have hbEq : (b.intern p).ret = b.push p := by
      simp [TicketBook.intern, (LineMap.lookup_ok b.index p).1, hfindNone]
    have h18 : s2.reg 18 = .nil := by simp [s2, PointerMachine.Store.put, hMiss hpD]
    have h22 : s2.reg 22 = .nil := by simp [s2, PointerMachine.Store.put]
    have hbr : (Comparison.equal 18 22).target s2 = some true := by
      simp [Comparison.target, h18, h22]
    -- Clear scratch registers so `Barrier.widen_framed` register condition holds
    let s3 := ClearRegisters.clean s2 internClearList
    have stepClear := ClearRegisters.runs s2 internClearList 25
    have hs3Heap : s3.heap = tickets ∪ frame := hs1Heap.trans hheap
    have hs3Sz : s3.size = s.size := by
      change s3.heap.keys.card = s.heap.keys.card; rw [hs3Heap, hheap]
    let s3Base25 : PointerMachine.Store (24 + 1) 12 := PointerMachine.Store.base (R := 25) (K := 3) s3
    let g := s3Base25.heap.keys.sup Nat.succ
    have hgFresh : g ∉ s3Base25.heap.keys := fresh_notMem s3Base25.heap
    have hgNotTk : g ∉ tickets.keys := fun hm =>
      hgFresh (by change g ∈ s3.heap.keys; rw [hs3Heap, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
    have hgNotFr : g ∉ frame.keys := fun hm =>
      hgFresh (by change g ∈ s3.heap.keys; rw [hs3Heap, Finmap.keys_union]; exact Finset.mem_union_right _ hm)
    -- Prepare `Barrier.widen_framed` hypotheses
    have hRegsSafe : ∀ r : Fin 24, ∀ a, s3Base25.reg (Fin.castAdd 1 r) = .ptr a → a ∈ tickets.keys := by
      intro r a hrEq
      have hrS3 : s3.reg (Fin.castAdd 3 (Fin.castAdd 1 r)) = .ptr a := hrEq
      fin_cases r
      · -- reg 0 = ttRoot
        change s3.reg 0 = .ptr a at hrS3
        have h0 : s3.reg 0 = Columns.TreeMachine.root ts.d.tree := by
          have : s3.reg 0 = s2.reg 0 := by simp [s3, ClearRegisters.clean, internClearList]
          rw [this]; simpa [s2, PointerMachine.Store.put] using hr1.ttRootEq
        rw [h0] at hrS3
        cases htr : ts.d.tree with
        | nil => rw [htr] at hrS3; cases hrS3
        | node _ _ v _ =>
          rw [htr] at hrS3
          have := Word.ptr.inj hrS3
          subst this
          rw [hr.keysEqArea, TicketTree.Directory.area, htr]
          exact Finset.mem_union_right _ (by simp [Columns.TreeMachine.names])
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · change s3.reg 6 = .ptr a at hrS3
        have h6 : s3.reg 6 = .scalar p.1 := by
          have : s3.reg 6 = s2.reg 6 := by simp [s3, ClearRegisters.clean, internClearList]
          rw [this]; simpa [s2, PointerMachine.Store.put] using hs1_6
        rw [h6] at hrS3; cases hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · change s3.reg 13 = .ptr a at hrS3
        have h13 : s3.reg 13 = .scalar p.2 := by
          have : s3.reg 13 = s2.reg 13 := by simp [s3, ClearRegisters.clean, internClearList]
          rw [this]; simpa [s2, PointerMachine.Store.put] using hs1_13
        rw [h13] at hrS3; cases hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · change s3.reg 16 = .ptr a at hrS3
        have h16 : s3.reg 16 = s1.reg 16 := by
          have : s3.reg 16 = s2.reg 16 := by simp [s3, ClearRegisters.clean, internClearList]
          rw [this]; rfl
        rw [h16] at hrS3
        rcases hr1.ttNums with ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hrS3 <;> cases hrS3
      · change s3.reg 17 = .ptr a at hrS3
        have h17 : s3.reg 17 = s1.reg 17 := by
          have : s3.reg 17 = s2.reg 17 := by simp [s3, ClearRegisters.clean, internClearList]
          rw [this]; rfl
        rw [h17] at hrS3
        rcases hr1.ttNums with ⟨_, _, h1⟩ | ⟨_, h1⟩ <;> rw [h1] at hrS3 <;> cases hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · simp [s3, ClearRegisters.clean, internClearList] at hrS3
      · -- reg 23 = allHead
        change s3.reg 23 = .ptr a at hrS3
        have h23 : s3.reg 23 = s.reg 23 := by
          have : s3.reg 23 = s2.reg 23 := by simp [s3, ClearRegisters.clean, internClearList]
          rw [this]; simpa [s2, PointerMachine.Store.put] using hs1_23
        rw [h23] at hrS3
        have hmem := Arena.front_mem (hrS3.symm.trans hr.pool.head)
        have hkeys : ts.all_.toFinset = tickets.keys := by
          have := hr.pool.keys; simp only [Arena.covered, Barrier.projectN_keys] at this; exact this
        exact hkeys ▸ List.mem_toFinset.mpr hmem
    -- Run `augment_miss_runs` on the projected 6-field store with barrier row `g`
    let base6 : TicketTree.Wide :=
      ⟨s3Base25.base.reg, (Barrier.projectN 6 s3Base25.heap).insert g (fun _ => .nil)⟩
    let tk6 := Barrier.projectN 6 tickets
    let fr6g := (Barrier.projectN 6 frame).insert g (fun _ => .nil)
    have hDis6g : tk6.Disjoint fr6g := by
      intro i h1 h2
      rcases Finmap.mem_insert.mp h2 with rfl | hF
      · exact hgNotTk (by simpa [tk6] using Finmap.mem_keys.mpr h1)
      · exact Barrier.projectN_disjoint 6 hdis i h1 hF
    have hBase6Heap : base6.heap = tk6 ∪ fr6g := by
      change (Barrier.projectN 6 s3.heap).insert g (fun _ => .nil) = _
      rw [hs3Heap, Barrier.projectN_union, rows_union_comm (Barrier.projectN_disjoint 6 hdis),
        rows_insert_union (fun hm => hgNotTk (by simpa [tk6] using Finmap.mem_keys.mpr hm)),
        rows_union_comm hDis6g]
    have hLoc6 : TicketTree.Local tk6 (TicketTree.core base6) ts.d b := by
      refine ⟨hr.ttAt, ?_, ?_⟩
      · unfold TicketTree.Numbers
        have h16 : (TicketTree.core base6).reg 16 = s1.reg 16 := by
          change s3.reg 16 = s1.reg 16; simp [s3, ClearRegisters.clean, internClearList, s2, Store.put]
        have h17 : (TicketTree.core base6).reg 17 = s1.reg 17 := by
          change s3.reg 17 = s1.reg 17; simp [s3, ClearRegisters.clean, internClearList, s2, Store.put]
        rw [h16, h17]; exact hr1.ttNums
      · change s3.reg 0 = _
        have : s3.reg 0 = s1.reg 0 := by simp [s3, ClearRegisters.clean, internClearList, s2, Store.put]
        rw [this]; exact hr1.ttRootEq
    have hStart19 : base6.reg 19 = .nil := by
      change s3.reg 19 = .nil; simp [s3, ClearRegisters.clean, internClearList]
    have hPool6 : TicketTree.Pool tk6 ts.all_ (base6.reg 23) none := by
      have : base6.reg 23 = s.reg 23 := by
        change s3.reg 23 = s.reg 23
        simp [s3, ClearRegisters.clean, internClearList, s2, Store.put, hs1_23]
      rw [this]; exact hr.pool
    have hX6 : base6.reg 6 = .scalar p.1 := by
      change s3.reg 6 = _; simp [s3, ClearRegisters.clean, internClearList, s2, Store.put, hs1_6]
    have hY13 : base6.reg 13 = .scalar p.2 := by
      change s3.reg 13 = _; simp [s3, ClearRegisters.clean, internClearList, s2, Store.put, hs1_13]
    have hMeta6 : ∀ i row, tk6.lookup i = some row →
        (∀ a, row 4 = .ptr a → a ∈ tk6.keys) ∧ (∀ a, row 5 = .ptr a → a ∈ tk6.keys) := by
      intro i row rd
      rw [Barrier.projectN_lookup] at rd
      obtain ⟨r12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd
      simpa [tk6, Barrier.projectRow] using hr.metaClosed i r12 rd12
    obtain ⟨t6, k6, eDir, zs, runAug6, ht6Heap, hDisK6, hExt6, hLoc6', hPool6', hUniq6',
        ⟨tid, htidIds, htidReg, htidRead⟩, hOwnNonPtr', hMeta6'⟩ :=
      augment_miss_runs base6 hBase6Heap hDis6g hLoc6 hStart19 hPool6 hX6 hY13
        hr.ttUnique hpD hr.ownerNonPtr hMeta6
    -- Lift `TicketTree.augment` via `Barrier.widen_framed 6`!
    obtain ⟨runWide, hgInT6, hProjOut, hFrameOut, hExtOut⟩ :=
      Barrier.widen_framed TicketTree.augment 6 s3Base25 hs3Heap hdis hRegsSafe hr.closed6 runAug6
    have runWideBank := (Barrier.widen TicketTree.augment 6).bank_runs (Store.extra (R := 25) (K := 3) s3) runWide
    rw [Store.extend_base] at runWideBank
    let outHeap : Rows 12 := (RecordFields.heap (Barrier.extraN 6 s3.heap) t6.heap).erase g
    let outReg25 : Fin 25 → Word :=
      (Store.extend (R := 24) (K := 1) (F := 12) ⟨t6.reg, outHeap⟩ (fun _ => .ptr g)).reg
    let s4 : Store TicketRegs 12 := Store.extend (R := 25) (K := 3) ⟨outReg25, outHeap⟩ (Store.extra (R := 25) (K := 3) s3)
    let t := (s4.put 23 (s4.reg 19)).put 25 (.scalar 1)
    have ev4 : (ops [.assignment (.copy 19 23), .assignment (.constant 1 25)] : Script TicketRegs 12).exec s4 =
        some t := rfl
    have step4 := ((ops [.assignment (.copy 19 23), .assignment (.constant 1 25)] : Script TicketRegs 12).sound 25 ev4).1
    have hMissRun : internMiss.Runs s2 t _ _ :=
      Routine.seq_runs 25 stepClear (Routine.seq_runs 25 runWideBank step4)
    have hFull : ticketIntern12.Runs s t _ _ := Routine.seq_runs 25 runLk
      (Routine.seq_runs 25 step2 (Routine.branch_runs (Q := (assign (.clear 25) : Script TicketRegs 12).code 25) hbr hMissRun))
    -- Separate `outHeap = tickets' ∪ frame`
    let tickets' : Rows 12 := RecordFields.heap (Barrier.extraN 6 s3.heap) k6
    have hgNotK6 : g ∉ k6 := fun hm => hDisK6 g hm (Finmap.mem_insert.mpr (.inl rfl))
    have hDisTkFr' : tickets'.Disjoint frame := by
      have h1 := heap_disjoint_extra (Barrier.extraN 6 s3.heap)
        (fun i hi1 hi2 => hDisK6 i hi1 (Finmap.mem_insert.mpr (.inr hi2)))
      rwa [heap_frame_eq hs3Heap hdis] at h1
    have hOutHeapEq : outHeap = tickets' ∪ frame := by
      have hFr6gErase : fr6g.erase g = Barrier.projectN 6 frame := by
        apply Finmap.ext_lookup; intro i
        by_cases eq : i = g
        · subst eq
          rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr
            (fun hm => hgNotFr (by simpa using Finmap.mem_keys.mpr hm))]
        · rw [Finmap.lookup_erase_ne eq, Finmap.lookup_insert_of_ne _ eq]
      have hT6Erase : t6.heap.erase g = k6 ∪ Barrier.projectN 6 frame := by
        rw [ht6Heap, rows_union_comm hDisK6, rows_erase_union hgNotK6, hFr6gErase,
          rows_union_comm (fun i h1 h2 => hDisK6 i h2 (Finmap.mem_insert.mpr (.inr h1)))]
      change (RecordFields.heap (Barrier.extraN 6 s3.heap) t6.heap).erase g = _
      rw [← RecordFields.erase (Barrier.extraN 6 s3.heap) t6.heap g, hT6Erase,
        heap_union_extra, heap_frame_eq hs3Heap hdis]
    have hProjTk' : Barrier.projectN 6 tickets' = k6 := Barrier.projectN_heap _ k6
    -- Compute `b'.index.1.size = b'.next` and `tickets'.keys = eDir.area`
    have hBookSize' : (b.intern p).ret.index.1.size = (b.intern p).ret.next := by
      rw [hbEq]
      have hfind : b.index.1.find? (Ordering.byKey Prod.fst compare (toLex p, b.next)) = none := by
        cases hf : b.index.1.find? (fun x => compare (toLex p) x.1) with
        | none => exact hf
        | some kv =>
          have : b.index.find? (toLex p) = some kv.2 := by
            rw [← (LineMap.lookup_ok b.index p).1]
            change (LineMap.search (toLex p) b.index.1).ret = some kv.2
            rw [(LineMap.search_spec (toLex p) b.index.1).1, hf]; rfl
          rw [hfindNone] at this; cases this
      have hwr : (b.push p).index.1 =
          b.index.1.insert (Ordering.byKey Prod.fst compare) (toLex p, b.next) := by
        change (LineMap.write b.index p b.next).ret.1 = _
        rw [(LineMap.write_ok b.index p b.next).1]; rfl
      rw [hwr, rbnode_size_insert_fresh _ b.index.1 (toLex p, b.next) hfind, hr.bookSize]; rfl
    have hKeysArea' : tickets'.keys = eDir.area := by
      have hsub : eDir.area ⊆ tickets'.keys := by
        have := hLoc6'.model.areaKeys; rw [← hProjTk', Barrier.projectN_keys] at this; exact this
      have hcardE : eDir.area.card = 2 * (b.intern p).ret.next := by
        rw [TicketTree.Directory.area, Finset.card_union_of_disjoint hLoc6'.model.index.disjoint,
          hLoc6'.model.count, separate_names_card eDir.tree hLoc6'.model.index.separate,
          ← contents_size eDir.read eDir.tree, hLoc6'.model.model, hBookSize']
        omega
      have hcardK : tickets'.keys.card ≤ 2 * (b.intern p).ret.next := by
        have h1 : tickets'.keys.card = k6.keys.card := congrArg Finset.card (RecordFields.keys _ _)
        have h2 := hExt6.bound
        have h3 : tk6.keys.card = 2 * b.next := by rw [Barrier.projectN_keys]; exact hr.card_eq
        rw [hbEq]; change tickets'.keys.card ≤ 2 * (b.next + 1); omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    -- Update `tkAddr` for the newly issued tag `b.next = b'.tag p`
    let tkAddr' : ℕ → ℕ := Function.update ts.tkAddr ((b.intern p).ret.tag p) tid
    let ts' : TicketState := ⟨eDir, zs, tkAddr'⟩
    have hTagNew : (b.intern p).ret.tag p = b.next := by
      rw [hbEq]; simp [TicketBook.tag, TicketBook.push, LineMap.read_write]
    have hTkSpec' : ∀ q ∈ (b.intern p).ret.domain,
        ts'.tkAddr ((b.intern p).ret.tag q) ∈ eDir.ids ∧
        eDir.read (.ptr (ts'.tkAddr ((b.intern p).ret.tag q))) = (toLex q, (b.intern p).ret.tag q) := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [ts', tkAddr', Function.update_self]
        exact ⟨htidIds, htidRead⟩
      · have hqOld : q ∈ b.domain := by
          rw [hbEq] at hq
          obtain ⟨k, hk⟩ := hq
          change (LineMap.write b.index p b.next).ret.find? (toLex q) = some k at hk
          rw [LineMap.read_write, ite_eq_right hqp] at hk
          exact ⟨k, hk⟩
        have htagEq : (b.intern p).ret.tag q = b.tag q := (b.intern_ok p).1.tag q hqOld
        have hneTag : b.tag q ≠ (b.intern p).ret.tag p := by
          rw [hTagNew]; exact (b.named hqOld).1.ne
        simp only [ts', tkAddr', htagEq, Function.update_of_ne hneTag]
        obtain ⟨hiOld, hrdOld⟩ := hr.tkSpec q hqOld
        have hsurv := hExt6.tickets (ts.tkAddr (b.tag q)) hiOld
        refine ⟨hsurv.1, ?_⟩
        -- `eDir.read (.ptr old) = d.read (.ptr old)` from `hExt6.tickets`? Check `hExt6.tickets.2.2`:
        -- `k6.lookup old = tk6.lookup old`!
        have hrowNew := hLoc6'.model.rows (ts.tkAddr (b.tag q)) hsurv.1
        have hrowOld := hr.ttAt.rows (ts.tkAddr (b.tag q)) hiOld
        rw [Arena.project_lookup, hsurv.2.2, ← Arena.project_lookup] at hrowNew
        have heqRow := Option.some.inj (hrowNew.symm.trans hrowOld)
        have h0 := congrFun heqRow 0
        have h1 := congrFun heqRow 1
        have h3 := congrFun heqRow 3
        simp only [TicketTree.Directory.row, TicketTree.payload] at h0 h1 h3
        have hcoord : eDir.coord (ts.tkAddr (b.tag q)) = q := by
          rw [hsurv.2.1]; simp [TicketTree.Directory.coord, hrdOld]
        have hfst : (eDir.read (.ptr (ts.tkAddr (b.tag q)))).1 = toLex q := by
          simpa [TicketTree.Directory.coord] using congrArg toLex hcoord
        have hexp : Perturb.serialExponent 3 (eDir.read (.ptr (ts.tkAddr (b.tag q)))).2 =
            Perturb.serialExponent 3 (b.tag q) := by
          rw [hrdOld] at h3
          exact_mod_cast Word.scalar.inj h3
        have hsnd : (eDir.read (.ptr (ts.tkAddr (b.tag q)))).2 = b.tag q := by
          have hpow : (3 : ℕ) ^ (eDir.read (.ptr (ts.tkAddr (b.tag q)))).2 = 3 ^ (b.tag q) := by
            simpa [Perturb.serialExponent] using hexp
          exact Nat.pow_right_injective (by decide : 1 < 3) hpow
        exact Prod.ext hfst hsnd
    -- Extract registers of `s4` and `t`
    have hs4Reg : ∀ i : Fin 24, s4.reg (Fin.castAdd 4 i) = t6.reg i := fun i => by
      have h1 : Fin.castAdd 4 i = Fin.castAdd 3 (Fin.castAdd 1 i) := Fin.ext rfl
      rw [h1]
      dsimp only [s4, Store.extend, outReg25]
      rw [Fin.addCases_left, Fin.addCases_left]
    have ht0 : t.reg 0 = t6.reg 0 := by simpa [t, Store.put] using hs4Reg 0
    have ht16 : t.reg 16 = t6.reg 16 := by simpa [t, Store.put] using hs4Reg 16
    have ht17 : t.reg 17 = t6.reg 17 := by simpa [t, Store.put] using hs4Reg 17
    have ht18 : t.reg 18 = .ptr tid := by
      have := hs4Reg 18; simpa [t, Store.put, htidReg] using this
    have ht23 : t.reg 23 = t6.reg 19 := by
      have := hs4Reg 19; simpa [t, Store.put] using this
    have ht25 : t.reg 25 = .scalar 1 := by simp [t, PointerMachine.Store.put]
    -- Time and peak bounds
    have hBase6Sz : base6.size = s.size + 1 := by
      change ((Barrier.projectN 6 s3.heap).insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
      have h1 : ((Barrier.projectN 6 s3.heap).insert g (fun _ => .nil)).keys =
          insert g s3.heap.keys := by
        ext x; simp [Finmap.mem_keys]
        rw [← Finmap.mem_keys, Barrier.projectN_keys, Finmap.mem_keys]
      have hgNotS3 : g ∉ s3.heap.keys := hgFresh
      rw [h1, Finset.card_insert_of_notMem hgNotS3, hs3Heap, hheap]
    have hPrice := TicketTree.price hr.ttAt hlim
    have hClearLen : internClearList.length = 18 := by decide
    have hCost2 : (assign (.clear 22) : Script TicketRegs 12).cost ≤ 2 := by simp [assign, Script.cost]
    have hCost4 : (ops [.assignment (.copy 19 23), .assignment (.constant 1 25)] : Script TicketRegs 12).cost ≤ 4 := by
      simp [ops, Script.cost]
    have hs4Sz : s4.size ≤ s.size + 3 := by
      have h1 := runWideBank.output_size
      change s4.size ≤ max (s3Base25.size + 1) (base6.size + 2) at h1
      have h2 : s3Base25.size = s.size := hs3Sz
      omega
    refine ⟨t, tickets', ts', _,
      hFull.mono le_rfl (by rw [hs1Sz, hs2Sz, show s3Base25.size = s.size from hs3Sz, hBase6Sz]; omega),
      ?_, hOutHeapEq, hDisTkFr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ticketInternRate
      have : 18 * TicketTree.cost ts.d ≤ 54 * TicketTree.factor * (j + 1) := by nlinarith
      nlinarith
    · refine ⟨hProjTk'.symm ▸ hLoc6'.model, ht0.trans hLoc6'.root_, ?_, hUniq6', hBookSize',
        hKeysArea', hOwnNonPtr', ?_, hProjTk'.symm ▸ (ht23.symm ▸ hPool6'), hTkSpec'⟩
      · rw [ht16, ht17]; exact hLoc6'.count
      · intro i row rd
        have rd6 : k6.lookup i = some (Barrier.projectRow 6 row) := by
          rw [← hProjTk', Barrier.projectN_lookup, rd]; rfl
        simpa [tickets', RecordFields.keys, Barrier.projectRow] using hMeta6' i _ rd6
    · rw [ht18]; simp [ts', tkAddr']
    · simp [ht25, hpD]
    · rw [RecordFields.keys]; simpa [tk6] using hExt6.live
    · intro q hq
      have htagEq : (b.intern p).ret.tag q = b.tag q := (b.intern_ok p).1.tag q hq
      have hneTag : b.tag q ≠ (b.intern p).ret.tag p := by
        rw [hTagNew]; exact (b.named hq).1.ne
      simp [ts', tkAddr', htagEq, Function.update_of_ne hneTag]
    · intro i hi
      have hsurv := hExt6.tickets i hi
      have hiTk : i ∈ tickets.keys := hr.keysEqArea.symm ▸ Finset.mem_union_left _ hi
      have hU : s3.heap.lookup i = tickets.lookup i := by
        rw [hs3Heap, Finmap.lookup_union_left (Finmap.mem_keys.mp hiTk)]
      rw [show tickets'.lookup i = (k6.lookup i).map (fun r => RecordFields.extend r (Barrier.extraN 6 s3.heap i))
        from RecordFields.lookup .., hsurv.2.2]
      rw [Barrier.projectN_lookup]
      cases rd : tickets.lookup i with
      | none =>
        obtain ⟨_, h⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hiTk)
        rw [rd] at h; cases h
      | some r =>
        simp only [Option.map_some, Barrier.extraN, hU, rd, Barrier.extend_split]
    · intro i hi row row' rd rd' k
      have hlk := RecordFields.lookup (Barrier.extraN 6 s3.heap) k6 i
      rw [rd'] at hlk
      obtain ⟨r6, _, hExtEq⟩ := Option.map_eq_some_iff.mp hlk.symm
      rw [← hExtEq, RecordFields.last]
      have hU : s3.heap.lookup i = some row := by
        rw [hs3Heap, Finmap.lookup_union_left (Finmap.mem_keys.mp hi), rd]
      simp [Barrier.extraN, hU, Barrier.extraRow]
    · intro i hi row' rd' k
      obtain ⟨hiNew, hiNotOld⟩ := Finset.mem_sdiff.mp hi
      have hiNotFr : i ∉ frame.keys := fun hf => hDisTkFr' i (Finmap.mem_keys.mp hiNew) (Finmap.mem_keys.mp hf)
      have hiNotS3 : i ∉ s3.heap.keys := by
        intro hm; rw [hs3Heap, Finmap.keys_union, Finset.mem_union] at hm
        exact hm.elim hiNotOld hiNotFr
      have hlk := RecordFields.lookup (Barrier.extraN 6 s3.heap) k6 i
      rw [rd'] at hlk
      obtain ⟨r6, _, hExtEq⟩ := Option.map_eq_some_iff.mp hlk.symm
      rw [← hExtEq, RecordFields.last, Barrier.extraN_outside 6 s3.heap hiNotS3]

end TicketIntern

/-! ### 5. Hardware `.release` Teardown (`ticketClear12`) via `Arena.sweepFrom` -/

section TicketClear

def sweepTicketEmbed : Fin 4 ↪ Fin TicketRegs where
  toFun := ![23, 20, 21, 22]
  inj' := by decide

/-- Bulk-release every row in `tickets` along field `5` via `Arena.sweepFrom`
(real hardware `.release`), then clear registers `0, 16, 17, 23` to `.nil`.
Preserves `frame` completely with zero leaked rows! -/
def ticketClear12 : Routine TicketRegs 12 :=
  .seq 25 ((assign (.clear 22) : Script TicketRegs 12).code 25)
    (.seq 25 (RegisterMap.program (Arena.sweepFrom 0 10 5) sweepTicketEmbed)
      ((ops [.assignment (.clear 0), .assignment (.clear 16),
             .assignment (.clear 17), .assignment (.clear 23)] : Script TicketRegs 12).code 25))

theorem ticketClear12_runs (s : PointerMachine.Store TicketRegs 12) {tickets frame : Rows 12}
    {b : TicketBook} {ts : TicketState}
    (hheap : s.heap = tickets ∪ frame) (hdis : tickets.Disjoint frame)
    (hr : TicketRep12 tickets b (s.reg 0) (s.reg 16) (s.reg 17) (s.reg 23) ts) :
    ∃ t work,
      ticketClear12.Runs s t work s.size ∧
      work ≤ 4 * tickets.keys.card + 20 ∧
      t.heap = frame ∧
      TicketRep12 ∅ TicketBook.empty (t.reg 0) (t.reg 16) (t.reg 17) (t.reg 23) ticketEmptyState := by
  let s1 := s.put 22 .nil
  have ev1 : (assign (.clear 22) : Script TicketRegs 12).exec s = some s1 := rfl
  have step1 := ((assign (.clear 22) : Script TicketRegs 12).sound 25 ev1).1
  obtain ⟨hSp, hNd, hKeys, hHead⟩ := hr.spine12
  let base : Arena.Mem 0 10 := RegisterMap.gather sweepTicketEmbed s1
  have hBaseSp : Arena.SpineAt (F := 10) 5 base.heap ts.all_ := by
    change Arena.SpineAt (F := 10) 5 s.heap ts.all_
    rw [hheap]; exact spineAt_union_left hSp
  have hBaseHd : base.reg (Arena.head 0) = Arena.front ts.all_ .nil := by
    change s1.reg 23 = _; simpa [s1, PointerMachine.Store.put] using hHead
  have hBaseNil : base.reg (Arena.null 0) = .nil := rfl
  obtain ⟨tSub, runSub, htSubHeap, _, _, _⟩ :=
    Arena.sweepFrom_runs (R := 0) (F := 10) 5 base ts.all_ hNd hBaseSp hBaseHd hBaseNil
  have runSweep := RegisterMap.runs (Arena.sweepFrom 0 10 5) sweepTicketEmbed s1.reg runSub
  rw [RegisterMap.store_gather] at runSweep
  let s2 := RegisterMap.store sweepTicketEmbed s1.reg tSub
  have hs2Heap : s2.heap = frame := by
    change tSub.heap = frame
    rw [htSubHeap]; change Arena.clearedRows s.heap ts.all_ = frame
    rw [hheap]; exact clearedRows_union_disjoint hdis hKeys
  let t := (((s2.put 0 .nil).put 16 .nil).put 17 .nil).put 23 .nil
  have ev3 : (ops [.assignment (.clear 0), .assignment (.clear 16),
      .assignment (.clear 17), .assignment (.clear 23)] : Script TicketRegs 12).exec s2 = some t := rfl
  have step3 := ((ops [.assignment (.clear 0), .assignment (.clear 16),
      .assignment (.clear 17), .assignment (.clear 23)] : Script TicketRegs 12).sound 25 ev3).1
  have hFull : ticketClear12.Runs s t _ _ := Routine.seq_runs 25 step1 (Routine.seq_runs 25 runSweep step3)
  have hLen : ts.all_.length = tickets.keys.card := by
    rw [← hKeys, List.toFinset_card_of_nodup hNd]
  have hCost1 : (assign (.clear 22) : Script TicketRegs 12).cost ≤ 2 := by simp [assign, Script.cost]
  have hCost3 : (ops [.assignment (.clear 0), .assignment (.clear 16),
      .assignment (.clear 17), .assignment (.clear 23)] : Script TicketRegs 12).cost ≤ 8 := by
    simp [ops, Script.cost]
  have hBaseSz : base.size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size := by
    change s2.heap.keys.card ≤ s.heap.keys.card
    rw [hs2Heap, hheap, rows_union_card hdis]; omega
  refine ⟨t, _, hFull.mono le_rfl (by rw [hBaseSz]; omega), by omega, hs2Heap, ?_⟩
  have h0 : t.reg 0 = .nil := by simp [t, PointerMachine.Store.put]
  have h16 : t.reg 16 = .nil := by simp [t, PointerMachine.Store.put]
  have h17 : t.reg 17 = .nil := by simp [t, PointerMachine.Store.put]
  have h23 : t.reg 23 = .nil := by simp [t, PointerMachine.Store.put]
  rw [h0, h16, h17, h23]; exact ticketRep12_empty

end TicketClear

end DCH.Unified.Bootstrap.PrimaryTicket
