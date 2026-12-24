module

public import DCH.Unified.Bootstrap.PolyPage
public import DCH.Parametric.RecordExtent
import Mathlib.Tactic

/-! 12-field routing page representation (`PageTree`, `PageAt12`, `SeekStack`)
and read / in-place update routines (`side12`, `sharedPage12`, `seekPage12`,
`closeInPlace12`) over `PageRegs`.

Each routing page node stores `DirectoryMachine.Stored` directly in fields `0..3`,
owns disjoint `KeyOwned12` rows in fields `4..7`, and chains all page nodes and
owned keys via field `10` so `Arena.sweepFrom` reclaims 100% of any replaced page.
`closeInPlace12` updates the sought tip and ancestor forks in place while
hardware-releasing every temporary stack cell allocated by `seekPage12`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyPageOps
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.Physical
open IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine
open IntervalTree.BTree.Addressed.DirectoryMachine
open DCH.Unified.Bootstrap.PolyPage
open scoped Classical

/-! ### 1. `PageTree`, `PageAt12`, and Pure Combinatorics -/

def pageDirUnits {α : Type*} : RecordKeys.Page α → ℕ
  | .tip _ => 4
  | .fork _ _ _ _ l r => 6 + pageDirUnits l + pageDirUnits r

def pageItems {α : Type*} : RecordKeys.Page α → List (RecordKeys.Item α)
  | .tip e => [e]
  | .fork _ _ _ _ l r => pageItems l ++ pageItems r

def pageValidKeys {α : Type*} (tag : Point → ℕ) : RecordKeys.Page α → Prop
  | .tip e => (∀ r ∈ e.lo.origin, r.Valid tag) ∧ (∀ r ∈ e.hi.origin, r.Valid tag)
  | .fork lo hi a b l r =>
      (∀ r ∈ lo.origin, r.Valid tag) ∧ (∀ r ∈ hi.origin, r.Valid tag) ∧
      (∀ r ∈ a.origin, r.Valid tag) ∧ (∀ r ∈ b.origin, r.Valid tag) ∧
      pageValidKeys tag l ∧ pageValidKeys tag r

theorem pageValidKeys_named {α β : Type*} (tag : Point → ℕ) (f : α → β)
    (p : IntervalTree.Sentinels.Symbolic.Page α) :
    pageValidKeys tag (RecordKeys.Page.named tag f p) := by
  induction p with
  | tip e => exact ⟨RecordKeys.Key.named_valid tag e.lo, RecordKeys.Key.named_valid tag e.hi⟩
  | fork lo hi a b l r il ir =>
    exact ⟨RecordKeys.Key.named_valid tag lo, RecordKeys.Key.named_valid tag hi,
      RecordKeys.Key.named_valid tag a, RecordKeys.Key.named_valid tag b, il, ir⟩

theorem pageDirUnits_named {α β : Type*} (tag : Point → ℕ) (f : α → β)
    (p : IntervalTree.Sentinels.Symbolic.Page α) :
    pageDirUnits (RecordKeys.Page.named tag f p) = p.dirUnits := by
  induction p with
  | tip _ => rfl
  | fork _ _ _ _ l r il ir =>
    simp [pageDirUnits, RecordKeys.Page.named,
      IntervalTree.Sentinels.Symbolic.Page.dirUnits, il, ir]

theorem pageItems_named {α β : Type*} (tag : Point → ℕ) (f : α → β)
    (p : IntervalTree.Sentinels.Symbolic.Page α) :
    pageItems (RecordKeys.Page.named tag f p) = p.items.map (RecordKeys.Item.named tag f) := by
  induction p with
  | tip _ => rfl
  | fork _ _ _ _ l r il ir =>
    simp [pageItems, RecordKeys.Page.named,
      IntervalTree.Sentinels.Symbolic.Page.items, il, ir]

theorem pageItems_eq_collect {α : Type*} (p : RecordKeys.Page α) (acc : List (RecordKeys.Item α)) :
    (RecordKeys.Page.collect p acc).ret = pageItems p ++ acc := by
  induction p generalizing acc with
  | tip _ => rfl
  | fork _ _ _ _ l r il ir =>
    simp [RecordKeys.Page.collect, pageItems, ir, il, List.append_assoc]

theorem pageItems_nonempty {α : Type*} (p : RecordKeys.Page α) : pageItems p ≠ [] := by
  induction p with
  | tip _ => simp [pageItems]
  | fork _ _ _ _ l _ il _ => simp [pageItems, il]

theorem pageDirUnits_ge_items {α : Type*} (p : RecordKeys.Page α) :
    4 * (pageItems p).length ≤ pageDirUnits p := by
  induction p with
  | tip _ => simp [pageItems, pageDirUnits]
  | fork _ _ _ _ l r il ir => simp [pageItems, pageDirUnits]; omega

/-- Inductive 12-field page tree owning exact disjoint address set `S ⊆ pg.keys`.
Fields `0..3` directly encode `DirectoryMachine.Stored`, fields `4..7` point to
disjoint owned `KeyOwned12` rows, and field `10` is free for the page arena chain. -/
inductive PageTree {α : Type*} (childAddr : α → ℕ) (tickets pg : Rows 12) :
    RecordKeys.Page α → ℕ → Finset ℕ → Prop
  | tip {e nd loA hiA} (ndRow : Fin 12 → Word)
      (hlk : pg.lookup nd = some ndRow)
      (h0 : ndRow 0 = .nil) (h1 : ndRow 1 = .nil)
      (h2 : ndRow 2 = .ptr (childAddr e.data)) (h3 : ndRow 3 = .nil)
      (h4 : ndRow 4 = .ptr loA) (h5 : ndRow 5 = .ptr hiA)
      (h6 : ndRow 6 = .nil) (h7 : ndRow 7 = .nil)
      (h8 : ndRow 8 = .nil) (h9 : ndRow 9 = .nil) (h11 : ndRow 11 = .nil)
      (hlo : KeyOwned12 tickets pg loA e.lo) (hhi : KeyOwned12 tickets pg hiA e.hi)
      (hneLH : loA ≠ hiA) (hneNL : nd ≠ loA) (hneNH : nd ≠ hiA) :
      PageTree childAddr tickets pg (.tip e) nd {nd, loA, hiA}
  | fork {lo hi a b l r nd lNd rNd loA hiA aA bA lSet rSet} (ndRow : Fin 12 → Word)
      (hlk : pg.lookup nd = some ndRow)
      (h0 : ndRow 0 = .scalar (QueryPageMachine.separator a b).num)
      (h1 : ndRow 1 = .scalar (QueryPageMachine.separator a b).den)
      (h2 : ndRow 2 = .ptr lNd) (h3 : ndRow 3 = .ptr rNd)
      (h4 : ndRow 4 = .ptr loA) (h5 : ndRow 5 = .ptr hiA)
      (h6 : ndRow 6 = .ptr aA) (h7 : ndRow 7 = .ptr bA)
      (h8 : ndRow 8 = .nil) (h9 : ndRow 9 = .nil) (h11 : ndRow 11 = .nil)
      (hlo : KeyOwned12 tickets pg loA lo) (hhi : KeyOwned12 tickets pg hiA hi)
      (ha : KeyOwned12 tickets pg aA a) (hb : KeyOwned12 tickets pg bA b)
      (hl : PageTree childAddr tickets pg l lNd lSet)
      (hr : PageTree childAddr tickets pg r rNd rSet)
      (hdisLR : Disjoint lSet rSet)
      (hcard5 : ({nd, loA, hiA, aA, bA} : Finset ℕ).card = 5)
      (hdisTop : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) (lSet ∪ rSet)) :
      PageTree childAddr tickets pg (.fork lo hi a b l r) nd ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet))

theorem PageTree.root_mem {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) : root ∈ S := by
  cases ht <;> simp

theorem PageTree.sub_keys {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) : S ⊆ pg.keys := by
  induction ht with
  | tip _ hlk _ _ _ _ _ _ _ _ _ _ _ hlo hhi _ _ _ =>
    obtain ⟨_, rlo, _⟩ := hlo; obtain ⟨_, rhi, _⟩ := hhi
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finmap.mem_of_lookup_eq_some hlk
    · exact Finmap.mem_of_lookup_eq_some rlo
    · exact Finmap.mem_of_lookup_eq_some rhi
  | fork _ hlk _ _ _ _ _ _ _ _ _ _ _ hlo hhi ha hb _ _ _ _ _ il ir =>
    obtain ⟨_, rlo, _⟩ := hlo; obtain ⟨_, rhi, _⟩ := hhi
    obtain ⟨_, ra, _⟩ := ha; obtain ⟨_, rb, _⟩ := hb
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | hxL | hxR
    · exact Finmap.mem_of_lookup_eq_some hlk
    · exact Finmap.mem_of_lookup_eq_some rlo
    · exact Finmap.mem_of_lookup_eq_some rhi
    · exact Finmap.mem_of_lookup_eq_some ra
    · exact Finmap.mem_of_lookup_eq_some rb
    · exact il hxL
    · exact ir hxR

theorem PageTree.extrema {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) :
    ∃ row loA hiA, pg.lookup root = some row ∧
      row 4 = .ptr loA ∧ row 5 = .ptr hiA ∧
      loA ∈ S ∧ hiA ∈ S ∧
      KeyOwned12 tickets pg loA p.low ∧ KeyOwned12 tickets pg hiA p.high := by
  cases ht with
  | tip ndRow hlk _ _ _ _ h4 h5 _ _ _ _ _ hlo hhi _ _ _ =>
    exact ⟨ndRow, _, _, hlk, h4, h5, by simp, by simp, hlo, hhi⟩
  | fork ndRow hlk _ _ _ _ h4 h5 _ _ _ _ _ hlo hhi _ _ _ _ _ _ _ =>
    exact ⟨ndRow, _, _, hlk, h4, h5, by simp, by simp, hlo, hhi⟩

theorem PageTree.mono {α} {childAddr : α → ℕ} {tickets pg pg' p root S}
    (ht : PageTree childAddr tickets pg p root S)
    (heq : ∀ x ∈ S, pg'.lookup x = pg.lookup x) :
    PageTree childAddr tickets pg' p root S := by
  induction ht with
  | tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi h1' h2' h3' =>
    exact .tip ndRow ((heq _ (by simp)).trans hlk) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono (heq _ (by simp))) (hhi.mono (heq _ (by simp))) h1' h2' h3'
  | fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb _ _ hdisLR hc5 hdisTop il ir =>
    exact .fork ndRow ((heq _ (by simp)).trans hlk) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono (heq _ (by simp))) (hhi.mono (heq _ (by simp)))
      (ha.mono (heq _ (by simp))) (hb.mono (heq _ (by simp)))
      (il (fun x hx => heq x (by simp [hx])))
      (ir (fun x hx => heq x (by simp [hx])))
      hdisLR hc5 hdisTop

theorem PageTree.mono_tickets {α} {childAddr : α → ℕ} {tickets tickets' pg p root S}
    (ht : PageTree childAddr tickets pg p root S)
    (htk : ∀ i r, tickets.lookup i = some r → tickets'.lookup i = some r) :
    PageTree childAddr tickets' pg p root S := by
  induction ht with
  | tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi h1' h2' h3' =>
    exact .tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono_tickets htk) (hhi.mono_tickets htk) h1' h2' h3'
  | fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb _ _ hdisLR hc5 hdisTop il ir =>
    exact .fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono_tickets htk) (hhi.mono_tickets htk)
      (ha.mono_tickets htk) (hb.mono_tickets htk)
      il ir hdisLR hc5 hdisTop

theorem PageTree.card_le {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) : S.card ≤ pageDirUnits p := by
  induction ht with
  | @tip _ nd loA hiA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hcard : ({nd, loA, hiA} : Finset ℕ).card ≤ 3 :=
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
    simp only [pageDirUnits]; omega
  | fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdisLR hc5 hdisTop il ir =>
    rw [Finset.card_union_of_disjoint hdisTop, Finset.card_union_of_disjoint hdisLR, hc5]
    simp only [pageDirUnits]; omega

/-- Helper: keys of a `Finmap.insert`. -/
private theorem finmap_keys_insert {α : Type*} {β : α → Type*} [DecidableEq α]
    (m : Finmap β) (a : α) (b : β a) : (m.insert a b).keys = insert a m.keys := by
  ext x; simp [Finmap.mem_keys]

/-- Fields `0..3` of `PageTree` directly realize `DirectoryMachine.Stored`. -/
theorem PageTree.toStored {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) :
    Stored (fun c => childAddr c.data)
      (Barrier.projectN 8 pg) (QueryPageMachine.directory p) root := by
  induction ht with
  | tip ndRow hlk h0 h1 h2 h3 _ _ _ _ _ _ _ _ _ _ _ _ =>
    refine .tip ?_
    rw [Barrier.projectN_lookup, hlk, Option.map_some]
    congr 1; funext j; fin_cases j <;> simp [Barrier.projectRow, IntervalTree.BTree.Addressed.DirectoryMachine.row, h0, h1, h2, h3]
  | @fork lo hi a b l r nd lNd rNd _ _ _ _ _ _ ndRow hlk h0 h1 h2 h3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    refine .fork (QueryPageMachine.separator a b) (QueryPageMachine.separator_value a b) ?_ il ir
    rw [Barrier.projectN_lookup, hlk, Option.map_some]
    congr 1; funext j; fin_cases j <;> simp [Barrier.projectRow, IntervalTree.BTree.Addressed.DirectoryMachine.row, h0, h1, h2, h3]

/-- Pure 4-field pointer closure of any `DirectoryMachine.Stored` routing tree
(used for `ChartIndex.Closed` without touching fields `4..7`). -/
theorem stored_closed {α : Type*} {handle : IntervalTree.BTree.Child α → ℕ}
    {h : Rows 4} {d : IntervalTree.BTree.Directory α} {root : ℕ}
    (st : Stored handle h d root) :
    ∃ P : Finset ℕ, P ⊆ h.keys ∧ root ∈ P ∧
      ∀ i ∈ P, ∀ row, h.lookup i = some row →
        ∀ j : Fin 4, ∀ a, row j = .ptr a →
          a ∈ P ∨ ∃ e ∈ d.page.entries, a = handle e := by
  induction st with
  | @tip v a cell =>
    refine ⟨{a}, by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finmap.mem_of_lookup_eq_some cell,
      Finset.mem_singleton_self a, ?_⟩
    intro i hi row rd j addr eq
    have rflI : i = a := Finset.mem_singleton.mp hi
    subst rflI
    have rflR : row = IntervalTree.BTree.Addressed.DirectoryMachine.row .nil .nil (.ptr (handle v)) .nil :=
      Option.some.inj (rd.symm.trans cell)
    subst rflR
    fin_cases j
    · cases eq
    · cases eq
    · right; refine ⟨v, by simp [IntervalTree.BTree.Directory.page, IntervalTree.BTree.Page.entries], ?_⟩
      cases eq; rfl
    · cases eq
  | @fork lo hi k l r a b c cut _ cell _ _ il ir =>
    obtain ⟨PL, hPLsub, hbPL, hPLcl⟩ := il
    obtain ⟨PR, hPRsub, hcPR, hPRcl⟩ := ir
    refine ⟨insert a (PL ∪ PR), ?_, Finset.mem_insert_self a _, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hU
      · exact Finmap.mem_of_lookup_eq_some cell
      · rcases Finset.mem_union.mp hU with hL | hR
        · exact hPLsub hL
        · exact hPRsub hR
    · intro i hi row rd j addr eq
      rcases Finset.mem_insert.mp hi with rfl | hU
      · have rflR : row = IntervalTree.BTree.Addressed.DirectoryMachine.row (.scalar cut.num) (.scalar cut.den) (.ptr b) (.ptr c) :=
          Option.some.inj (rd.symm.trans cell)
        subst rflR
        fin_cases j
        · cases eq
        · cases eq
        · left; cases eq; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hbPL)
        · left; cases eq; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hcPR)
      · rcases Finset.mem_union.mp hU with hL | hR
        · rcases hPLcl i hL row rd j addr eq with hIn | ⟨e, he, rfl⟩
          · exact .inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hIn))
          · exact .inr ⟨e, by simp [IntervalTree.BTree.Directory.page, IntervalTree.BTree.Page.entries, he], rfl⟩
        · rcases hPRcl i hR row rd j addr eq with hIn | ⟨e, he, rfl⟩
          · exact .inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ hIn))
          · exact .inr ⟨e, by simp [IntervalTree.BTree.Directory.page, IntervalTree.BTree.Page.entries, he], rfl⟩

/-- Every pointer in fields `0..9` of any row in `S` points into `S`, `tickets.keys`,
or to `childAddr e.data` for some `e ∈ pageItems p`. -/
theorem PageTree.closed09 {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) :
    ∀ i ∈ S, ∀ row, pg.lookup i = some row →
      ∀ f : Fin 10, ∀ a, row (Fin.castAdd 2 f) = .ptr a →
        a ∈ S ∨ a ∈ tickets.keys ∨ ∃ e ∈ pageItems p, a = childAddr e.data := by
  induction ht with
  | @tip e nd loA hiA ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 _ hlo hhi _ _ _ =>
    intro i hiS row rd f a eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
    rcases hiS with rfl | rfl | rfl
    · have : row = ndRow := Option.some.inj (rd.symm.trans hlk); subst row
      fin_cases f
      · have h' : ndRow 0 = .ptr a := eq; rw [h0] at h'; cases h'
      · have h' : ndRow 1 = .ptr a := eq; rw [h1] at h'; cases h'
      · right; right; refine ⟨e, by simp [pageItems], ?_⟩
        have eq' : ndRow 2 = .ptr a := eq; rw [h2] at eq'; cases eq'; rfl
      · have h' : ndRow 3 = .ptr a := eq; rw [h3] at h'; cases h'
      · left; have eq' : ndRow 4 = .ptr a := eq; rw [h4] at eq'; cases eq'; simp
      · left; have eq' : ndRow 5 = .ptr a := eq; rw [h5] at eq'; cases eq'; simp
      · have h' : ndRow 6 = .ptr a := eq; rw [h6] at h'; cases h'
      · have h' : ndRow 7 = .ptr a := eq; rw [h7] at h'; cases h'
      · have h' : ndRow 8 = .ptr a := eq; rw [h8] at h'; cases h'
      · have h' : ndRow 9 = .ptr a := eq; rw [h9] at h'; cases h'
    · exact .inr (.inl (hlo.ptrs row rd f a eq))
    · exact .inr (.inl (hhi.ptrs row rd f a eq))
  | @fork lo hi ka kb l r nd lNd rNd loA hiA aA bA lSet rSet ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 _
      hlo hhi ha hb hl hr _ _ _ il ir =>
    intro i hiS row rd f a eq
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hiS
    rcases hiS with (rfl | rfl | rfl | rfl | rfl) | hiL | hiR
    · have : row = ndRow := Option.some.inj (rd.symm.trans hlk); subst row
      fin_cases f
      · have h' : ndRow 0 = .ptr a := eq; rw [h0] at h'; cases h'
      · have h' : ndRow 1 = .ptr a := eq; rw [h1] at h'; cases h'
      · left; have eq' : ndRow 2 = .ptr a := eq; rw [h2] at eq'; cases eq'
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hl.root_mem)
      · left; have eq' : ndRow 3 = .ptr a := eq; rw [h3] at eq'; cases eq'
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hr.root_mem)
      · left; have eq' : ndRow 4 = .ptr a := eq; rw [h4] at eq'; cases eq'; simp
      · left; have eq' : ndRow 5 = .ptr a := eq; rw [h5] at eq'; cases eq'; simp
      · left; have eq' : ndRow 6 = .ptr a := eq; rw [h6] at eq'; cases eq'; simp
      · left; have eq' : ndRow 7 = .ptr a := eq; rw [h7] at eq'; cases eq'; simp
      · have h' : ndRow 8 = .ptr a := eq; rw [h8] at h'; cases h'
      · have h' : ndRow 9 = .ptr a := eq; rw [h9] at h'; cases h'
    · exact .inr (.inl (hlo.ptrs row rd f a eq))
    · exact .inr (.inl (hhi.ptrs row rd f a eq))
    · exact .inr (.inl (ha.ptrs row rd f a eq))
    · exact .inr (.inl (hb.ptrs row rd f a eq))
    · rcases il i hiL row rd f a eq with hS | hT | ⟨e, he, rfl⟩
      · exact .inl (Finset.mem_union_right _ (Finset.mem_union_left _ hS))
      · exact .inr (.inl hT)
      · exact .inr (.inr ⟨e, by simp [pageItems, he], rfl⟩)
    · rcases ir i hiR row rd f a eq with hS | hT | ⟨e, he, rfl⟩
      · exact .inl (Finset.mem_union_right _ (Finset.mem_union_right _ hS))
      · exact .inr (.inl hT)
      · exact .inr (.inr ⟨e, by simp [pageItems, he], rfl⟩)

/-- Complete owned 12-field routing page anchored at `root` with arena chain `arenaW`
(`field 10`) listing every single row of `pg`. -/
structure PageAt12 {α : Type*} (childAddr : α → ℕ) (tickets pg : Rows 12)
    (p : RecordKeys.Page α) (root : ℕ) (arenaW : Word) (arenaList : List ℕ) : Prop where
  tree : PageTree childAddr tickets pg p root arenaList.toFinset
  keys : pg.keys = arenaList.toFinset
  nodup : arenaList.Nodup
  spine : Arena.SpineAt (F := 10) 10 pg arenaList
  head : arenaW = Arena.front arenaList .nil

theorem PageAt12.card_le {α} {childAddr : α → ℕ} {tickets pg p root arenaW arenaList}
    (hp : PageAt12 childAddr tickets pg p root arenaW arenaList) :
    pg.keys.card ≤ pageDirUnits p := by
  rw [hp.keys]; exact hp.tree.card_le

/-! ### 2. Comparator Wrappers on `PageRegs` and `side12` / `sharedPage12` -/

/-- Run `cmpKS` on `(pReg rK, pReg rA, pReg rB, pReg 18)` and place the encoded
ordering (`-1, 0, 1`) in `pReg 15`. Preserves heap and all `pReg`s except `15`. -/
def runCmpKS (rK rA rB : Fin 20) : Routine PageRegs 12 :=
  let prep : Script PageRegs 12 := ops [
    .assignment (.copy (pReg rK) (embCmp (Entry.src 0))),
    .assignment (.copy (pReg rK) (embCmp (Entry.src 1))),
    .assignment (.copy (pReg rA) (embCmp (Entry.src 2))),
    .assignment (.copy (pReg rB) (embCmp (Entry.src 3))),
    .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))]
  let out : Script PageRegs 12 := assign (.copy (embCmp (Entry.work 5 1)) (pReg 15))
  .seq (pReg 17) (prep.code (pReg 17))
    (.seq (pReg 17) (RegisterMap.program cmpKS embCmp) (out.code (pReg 17)))

/-- Run `cmpSK` on `(pReg rA, pReg rB, pReg rK, pReg 18)` and place the encoded
ordering (`-1, 0, 1`) in `pReg 15`. Preserves heap and all `pReg`s except `15`. -/
def runCmpSK (rA rB rK : Fin 20) : Routine PageRegs 12 :=
  let prep : Script PageRegs 12 := ops [
    .assignment (.copy (pReg rA) (embCmp (Entry.src 0))),
    .assignment (.copy (pReg rB) (embCmp (Entry.src 1))),
    .assignment (.copy (pReg rK) (embCmp (Entry.src 2))),
    .assignment (.copy (pReg rK) (embCmp (Entry.src 3))),
    .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))]
  let out : Script PageRegs 12 := assign (.copy (embCmp (Entry.work 5 1)) (pReg 15))
  .seq (pReg 17) (prep.code (pReg 17))
    (.seq (pReg 17) (RegisterMap.program cmpSK embCmp) (out.code (pReg 17)))

/-- Run `cmpKK` on `(pReg r1, pReg r2, pReg 18)` and place the encoded ordering
(`-1, 0, 1`) in `pReg 15`. Preserves heap and all `pReg`s except `15`. -/
def runCmpKK (r1 r2 : Fin 20) : Routine PageRegs 12 :=
  let prep : Script PageRegs 12 := ops [
    .assignment (.copy (pReg r1) (embCmp (Entry.src 0))),
    .assignment (.copy (pReg r1) (embCmp (Entry.src 1))),
    .assignment (.copy (pReg r2) (embCmp (Entry.src 2))),
    .assignment (.copy (pReg r2) (embCmp (Entry.src 3))),
    .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))]
  let out : Script PageRegs 12 := assign (.copy (embCmp (Entry.work 5 1)) (pReg 15))
  .seq (pReg 17) (prep.code (pReg 17))
    (.seq (pReg 17) (RegisterMap.program cmpKK embCmp) (out.code (pReg 17)))

private theorem embCmp_src_ne {i j : Fin 5} (hne : i ≠ j) :
    embCmp (Entry.src i) ≠ embCmp (Entry.src j) := by
  intro eq
  have h1 := embCmp.injective eq
  have h2 := congrArg Fin.val h1
  simp [Entry.src] at h2
  exact hne (Fin.ext h2)

theorem runCmpKS_runs (rK rA rB : Fin 20) (s : Store PageRegs 12)
    (k a b : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (vk : ∀ r ∈ k.origin, r.Valid tag)
    (va : ∀ r ∈ a.origin, r.Valid tag) (vb : ∀ r ∈ b.origin, r.Valid tag)
    {uK uA uB uFb : ℕ}
    (hk : KeyAt12 s.heap uK k) (ha : KeyAt12 s.heap uA a) (hb : KeyAt12 s.heap uB b)
    (hfb : PointAt12 s.heap uFb fb)
    (hregK : s.reg (pReg rK) = .ptr uK) (hregA : s.reg (pReg rA) = .ptr uA)
    (hregB : s.reg (pReg rB) = .ptr uB) (hregFb : s.reg (pReg 18) = .ptr uFb) :
    ∃ t, (runCmpKS rK rA rB).Runs s t (cmpClock12 + 15) s.size ∧ t.heap = s.heap ∧
      t.reg (pReg 15) = .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key k) (.separator a b)).ret) ∧
      ∀ j : Fin 20, j ≠ 15 → t.reg (pReg j) = s.reg (pReg j) := by
  let s1 := ((((s.put (embCmp (Entry.src 0)) (.ptr uK)).put (embCmp (Entry.src 1)) (.ptr uK)).put
    (embCmp (Entry.src 2)) (.ptr uA)).put (embCmp (Entry.src 3)) (.ptr uB)).put (embCmp (Entry.src 4)) (.ptr uFb)
  have hev1 : (ops [
      .assignment (.copy (pReg rK) (embCmp (Entry.src 0))),
      .assignment (.copy (pReg rK) (embCmp (Entry.src 1))),
      .assignment (.copy (pReg rA) (embCmp (Entry.src 2))),
      .assignment (.copy (pReg rB) (embCmp (Entry.src 3))),
      .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hregK, hregA, hregB, hregFb,
      Function.update_of_ne (pReg_ne_embCmp _ _), s1]
  have step1 := ((ops _).sound (pReg 17) hev1).1
  have h1s : s1.size = s.size := rfl
  have h1h : (RegisterMap.gather embCmp s1).heap = s.heap := rfl
  obtain ⟨tC, runC, htCh, htCout⟩ := cmpKS_runs (RegisterMap.gather embCmp s1) k a b fb tag hfbV vk va vb
    (h1h.symm ▸ hk) (h1h.symm ▸ ha) (h1h.symm ▸ hb) (h1h.symm ▸ hfb)
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 3)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 2)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 1))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 3)),
      Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 2))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (2 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (2 : Fin 5) ≠ 3))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (3 : Fin 5) ≠ 4))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put])
  have runCL := RegisterMap.runs cmpKS embCmp s1.reg runC
  rw [RegisterMap.store_gather] at runCL
  let s2 := RegisterMap.store embCmp s1.reg tC
  have hs2Out : s2.reg (embCmp (Entry.work 5 1)) =
      .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key k) (.separator a b)).ret) := by
    change RegisterMap.words embCmp s1.reg tC.reg (embCmp (Entry.work 5 1)) = _
    rw [RegisterMap.inside]; exact htCout
  let t := s2.put (pReg 15) (s2.reg (embCmp (Entry.work 5 1)))
  have hev3 : (assign (.copy (embCmp (Entry.work 5 1)) (pReg 15)) : Script PageRegs 12).exec s2 = some t := rfl
  have step3 := ((assign (.copy (embCmp (Entry.work 5 1)) (pReg 15))).sound (pReg 17) hev3).1
  have whole := Routine.seq_runs (pReg 17) step1 (Routine.seq_runs (pReg 17) runCL step3)
  have hc1 : (ops [
      .assignment (.copy (pReg rK) (embCmp (Entry.src 0))),
      .assignment (.copy (pReg rK) (embCmp (Entry.src 1))),
      .assignment (.copy (pReg rA) (embCmp (Entry.src 2))),
      .assignment (.copy (pReg rB) (embCmp (Entry.src 3))),
      .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))] : Script PageRegs 12).cost = 10 := by simp [ops, Script.cost]
  have hc3 : (assign (.copy (embCmp (Entry.work 5 1)) (pReg 15)) : Script PageRegs 12).cost = 1 := rfl
  have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) htCh
  refine ⟨t, whole.mono (by rw [hc1, hc3]; omega) (by rw [hs2Sz]; change max s.size (max s1.size s.size) ≤ s.size; rw [h1s]; simp),
    htCh, by simp [t, Store.put, hs2Out], ?_⟩
  intro j hj
  have h1' : t.reg (pReg j) = s2.reg (pReg j) := Function.update_of_ne (pReg_ne hj) ..
  have h2' : s2.reg (pReg j) = s1.reg (pReg j) :=
    RegisterMap.outside embCmp s1.reg tC.reg (fun i => (pReg_ne_embCmp j i).symm)
  rw [h1', h2']
  simp [s1, Store.put, Function.update_of_ne (pReg_ne_embCmp _ _)]

theorem runCmpSK_runs (rA rB rK : Fin 20) (s : Store PageRegs 12)
    (a b k : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (va : ∀ r ∈ a.origin, r.Valid tag)
    (vb : ∀ r ∈ b.origin, r.Valid tag) (vk : ∀ r ∈ k.origin, r.Valid tag)
    {uA uB uK uFb : ℕ}
    (ha : KeyAt12 s.heap uA a) (hb : KeyAt12 s.heap uB b) (hk : KeyAt12 s.heap uK k)
    (hfb : PointAt12 s.heap uFb fb)
    (hregA : s.reg (pReg rA) = .ptr uA) (hregB : s.reg (pReg rB) = .ptr uB)
    (hregK : s.reg (pReg rK) = .ptr uK) (hregFb : s.reg (pReg 18) = .ptr uFb) :
    ∃ t, (runCmpSK rA rB rK).Runs s t (cmpClock12 + 15) s.size ∧ t.heap = s.heap ∧
      t.reg (pReg 15) = .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.separator a b) (.key k)).ret) ∧
      ∀ j : Fin 20, j ≠ 15 → t.reg (pReg j) = s.reg (pReg j) := by
  let s1 := ((((s.put (embCmp (Entry.src 0)) (.ptr uA)).put (embCmp (Entry.src 1)) (.ptr uB)).put
    (embCmp (Entry.src 2)) (.ptr uK)).put (embCmp (Entry.src 3)) (.ptr uK)).put (embCmp (Entry.src 4)) (.ptr uFb)
  have hev1 : (ops [
      .assignment (.copy (pReg rA) (embCmp (Entry.src 0))),
      .assignment (.copy (pReg rB) (embCmp (Entry.src 1))),
      .assignment (.copy (pReg rK) (embCmp (Entry.src 2))),
      .assignment (.copy (pReg rK) (embCmp (Entry.src 3))),
      .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hregA, hregB, hregK, hregFb,
      Function.update_of_ne (pReg_ne_embCmp _ _), s1]
  have step1 := ((ops _).sound (pReg 17) hev1).1
  have h1s : s1.size = s.size := rfl
  have h1h : (RegisterMap.gather embCmp s1).heap = s.heap := rfl
  obtain ⟨tC, runC, htCh, htCout⟩ := cmpSK_runs (RegisterMap.gather embCmp s1) a b k fb tag hfbV va vb vk
    (h1h.symm ▸ ha) (h1h.symm ▸ hb) (h1h.symm ▸ hk) (h1h.symm ▸ hfb)
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 3)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 2)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 1))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 3)),
      Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 2))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (2 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (2 : Fin 5) ≠ 3))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (3 : Fin 5) ≠ 4))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put])
  have runCL := RegisterMap.runs cmpSK embCmp s1.reg runC
  rw [RegisterMap.store_gather] at runCL
  let s2 := RegisterMap.store embCmp s1.reg tC
  have hs2Out : s2.reg (embCmp (Entry.work 5 1)) =
      .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.separator a b) (.key k)).ret) := by
    change RegisterMap.words embCmp s1.reg tC.reg (embCmp (Entry.work 5 1)) = _
    rw [RegisterMap.inside]; exact htCout
  let t := s2.put (pReg 15) (s2.reg (embCmp (Entry.work 5 1)))
  have hev3 : (assign (.copy (embCmp (Entry.work 5 1)) (pReg 15)) : Script PageRegs 12).exec s2 = some t := rfl
  have step3 := ((assign (.copy (embCmp (Entry.work 5 1)) (pReg 15))).sound (pReg 17) hev3).1
  have whole := Routine.seq_runs (pReg 17) step1 (Routine.seq_runs (pReg 17) runCL step3)
  have hc1 : (ops [
      .assignment (.copy (pReg rA) (embCmp (Entry.src 0))),
      .assignment (.copy (pReg rB) (embCmp (Entry.src 1))),
      .assignment (.copy (pReg rK) (embCmp (Entry.src 2))),
      .assignment (.copy (pReg rK) (embCmp (Entry.src 3))),
      .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))] : Script PageRegs 12).cost = 10 := by simp [ops, Script.cost]
  have hc3 : (assign (.copy (embCmp (Entry.work 5 1)) (pReg 15)) : Script PageRegs 12).cost = 1 := rfl
  have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) htCh
  refine ⟨t, whole.mono (by rw [hc1, hc3]; omega) (by rw [hs2Sz]; change max s.size (max s1.size s.size) ≤ s.size; rw [h1s]; simp),
    htCh, by simp [t, Store.put, hs2Out], ?_⟩
  intro j hj
  have h1' : t.reg (pReg j) = s2.reg (pReg j) := Function.update_of_ne (pReg_ne hj) ..
  have h2' : s2.reg (pReg j) = s1.reg (pReg j) :=
    RegisterMap.outside embCmp s1.reg tC.reg (fun i => (pReg_ne_embCmp j i).symm)
  rw [h1', h2']
  simp [s1, Store.put, Function.update_of_ne (pReg_ne_embCmp _ _)]

theorem runCmpKK_runs (r1 r2 : Fin 20) (s : Store PageRegs 12)
    (k1 k2 : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (v1 : ∀ r ∈ k1.origin, r.Valid tag) (v2 : ∀ r ∈ k2.origin, r.Valid tag)
    {u1 u2 uFb : ℕ}
    (hk1 : KeyAt12 s.heap u1 k1) (hk2 : KeyAt12 s.heap u2 k2) (hfb : PointAt12 s.heap uFb fb)
    (hreg1 : s.reg (pReg r1) = .ptr u1) (hreg2 : s.reg (pReg r2) = .ptr u2)
    (hregFb : s.reg (pReg 18) = .ptr uFb) :
    ∃ t, (runCmpKK r1 r2).Runs s t (cmpClock12 + 15) s.size ∧ t.heap = s.heap ∧
      t.reg (pReg 15) = .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key k1) (.key k2)).ret) ∧
      ∀ j : Fin 20, j ≠ 15 → t.reg (pReg j) = s.reg (pReg j) := by
  let s1 := ((((s.put (embCmp (Entry.src 0)) (.ptr u1)).put (embCmp (Entry.src 1)) (.ptr u1)).put
    (embCmp (Entry.src 2)) (.ptr u2)).put (embCmp (Entry.src 3)) (.ptr u2)).put (embCmp (Entry.src 4)) (.ptr uFb)
  have hev1 : (ops [
      .assignment (.copy (pReg r1) (embCmp (Entry.src 0))),
      .assignment (.copy (pReg r1) (embCmp (Entry.src 1))),
      .assignment (.copy (pReg r2) (embCmp (Entry.src 2))),
      .assignment (.copy (pReg r2) (embCmp (Entry.src 3))),
      .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hreg1, hreg2, hregFb,
      Function.update_of_ne (pReg_ne_embCmp _ _), s1]
  have step1 := ((ops _).sound (pReg 17) hev1).1
  have h1s : s1.size = s.size := rfl
  have h1h : (RegisterMap.gather embCmp s1).heap = s.heap := rfl
  obtain ⟨tC, runC, htCh, htCout⟩ := cmpKK_runs (RegisterMap.gather embCmp s1) k1 k2 fb tag hfbV v1 v2
    (h1h.symm ▸ hk1) (h1h.symm ▸ hk2) (h1h.symm ▸ hfb)
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 3)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 2)),
      Function.update_of_ne (embCmp_src_ne (by decide : (0 : Fin 5) ≠ 1))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 3)),
      Function.update_of_ne (embCmp_src_ne (by decide : (1 : Fin 5) ≠ 2))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (2 : Fin 5) ≠ 4)),
      Function.update_of_ne (embCmp_src_ne (by decide : (2 : Fin 5) ≠ 3))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put, Function.update_of_ne (embCmp_src_ne (by decide : (3 : Fin 5) ≠ 4))])
    (by rw [embCmp_src_eq]; simp [s1, Store.put])
  have runCL := RegisterMap.runs cmpKK embCmp s1.reg runC
  rw [RegisterMap.store_gather] at runCL
  let s2 := RegisterMap.store embCmp s1.reg tC
  have hs2Out : s2.reg (embCmp (Entry.work 5 1)) =
      .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key k1) (.key k2)).ret) := by
    change RegisterMap.words embCmp s1.reg tC.reg (embCmp (Entry.work 5 1)) = _
    rw [RegisterMap.inside]; exact htCout
  let t := s2.put (pReg 15) (s2.reg (embCmp (Entry.work 5 1)))
  have hev3 : (assign (.copy (embCmp (Entry.work 5 1)) (pReg 15)) : Script PageRegs 12).exec s2 = some t := rfl
  have step3 := ((assign (.copy (embCmp (Entry.work 5 1)) (pReg 15))).sound (pReg 17) hev3).1
  have whole := Routine.seq_runs (pReg 17) step1 (Routine.seq_runs (pReg 17) runCL step3)
  have hc1 : (ops [
      .assignment (.copy (pReg r1) (embCmp (Entry.src 0))),
      .assignment (.copy (pReg r1) (embCmp (Entry.src 1))),
      .assignment (.copy (pReg r2) (embCmp (Entry.src 2))),
      .assignment (.copy (pReg r2) (embCmp (Entry.src 3))),
      .assignment (.copy (pReg 18) (embCmp (Entry.src 4)))] : Script PageRegs 12).cost = 10 := by simp [ops, Script.cost]
  have hc3 : (assign (.copy (embCmp (Entry.work 5 1)) (pReg 15)) : Script PageRegs 12).cost = 1 := rfl
  have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) htCh
  refine ⟨t, whole.mono (by rw [hc1, hc3]; omega) (by rw [hs2Sz]; change max s.size (max s1.size s.size) ≤ s.size; rw [h1s]; simp),
    htCh, by simp [t, Store.put, hs2Out], ?_⟩
  intro j hj
  have h1' : t.reg (pReg j) = s2.reg (pReg j) := Function.update_of_ne (pReg_ne hj) ..
  have h2' : s2.reg (pReg j) = s1.reg (pReg j) :=
    RegisterMap.outside embCmp s1.reg tC.reg (fun i => (pReg_ne_embCmp j i).symm)
  rw [h1', h2']
  simp [s1, Store.put, Function.update_of_ne (pReg_ne_embCmp _ _)]

private theorem encode_lt_zero (o : Ordering) :
    (Perturb.Sparse.Physical.encode o < (0 : ℝ)) ↔ o = .lt := by
  cases o <;> simp [Perturb.Sparse.Physical.encode]

/-! #### `side12`: Exact 12-Field `RecordKeys.side` -/

def sideWord : IntervalTree.Sentinels.Symbolic.Side → Word
  | .left => .scalar 0
  | .right => .scalar 1
  | .middle => .scalar 2

def sideOnRight : Routine PageRegs 12 :=
  .seq (pReg 17) (runCmpSK 3 4 1)
    (.branch (.less (pReg 15) (pReg 16))
      ((assign (.constant 1 (pReg 0)) : Script PageRegs 12).code (pReg 17))
      ((assign (.constant 2 (pReg 0)) : Script PageRegs 12).code (pReg 17)))

/-- Inputs: `pReg 1 = lo`, `pReg 2 = hi`, `pReg 3 = a`, `pReg 4 = b`, `pReg 18 = fb`.
Output: `pReg 0 = sideWord (RecordKeys.side lo hi a b).ret.1`. Heap unchanged. -/
def side12 : Routine PageRegs 12 :=
  let zero16 : Script PageRegs 12 := assign (.constant 0 (pReg 16))
  let onLeft : Script PageRegs 12 := assign (.constant 0 (pReg 0))
  .seq (pReg 17) (zero16.code (pReg 17))
    (.seq (pReg 17) (runCmpKS 2 3 4)
      (.branch (.less (pReg 15) (pReg 16)) (onLeft.code (pReg 17)) sideOnRight))

theorem side12_runs (s : Store PageRegs 12)
    (lo hi a b : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag)
    (vlo : ∀ r ∈ lo.origin, r.Valid tag) (vhi : ∀ r ∈ hi.origin, r.Valid tag)
    (va : ∀ r ∈ a.origin, r.Valid tag) (vb : ∀ r ∈ b.origin, r.Valid tag)
    {uLo uHi uA uB uFb : ℕ}
    (hlo : KeyAt12 s.heap uLo lo) (hhi : KeyAt12 s.heap uHi hi)
    (ha : KeyAt12 s.heap uA a) (hb : KeyAt12 s.heap uB b) (hfb : PointAt12 s.heap uFb fb)
    (r1 : s.reg (pReg 1) = .ptr uLo) (r2 : s.reg (pReg 2) = .ptr uHi)
    (r3 : s.reg (pReg 3) = .ptr uA) (r4 : s.reg (pReg 4) = .ptr uB)
    (r18 : s.reg (pReg 18) = .ptr uFb) :
    ∃ t, side12.Runs s t ((2 * cmpClock12 + 40) * (RecordKeys.side lo hi a b).ret.2) s.size ∧
      t.heap = s.heap ∧
      t.reg (pReg 0) = sideWord (RecordKeys.side lo hi a b).ret.1 ∧
      ∀ j : Fin 20, j ≠ 0 → j ≠ 15 → j ≠ 16 → t.reg (pReg j) = s.reg (pReg j) := by
  let s1 := s.put (pReg 16) (.scalar 0)
  have step1 := ((assign (.constant 0 (pReg 16)) : Script PageRegs 12).sound (pReg 17) (s := s) (t := s1) rfl).1
  obtain ⟨s2, run2, hs2h, hs2_15, hs2keep⟩ := runCmpKS_runs 2 3 4 s1 hi a b fb tag hfbV vhi va vb
    hhi ha hb hfb
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 16)), r2])
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (3 : Fin 20) ≠ 16)), r3])
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 16)), r4])
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 16)), r18])
  have hs2_16 : s2.reg (pReg 16) = .scalar 0 :=
    (hs2keep 16 (by decide)).trans (Function.update_self ..)
  have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs2h
  by_cases hlt1 : (RecordKeys.test (.key hi) (.separator a b)).ret = .lt
  · have hbr1 : (Comparison.less (pReg 15) (pReg 16)).target s2 = some true := by
      simp [Comparison.target, hs2_15, hs2_16, (encode_lt_zero _).mpr hlt1]
    let t := s2.put (pReg 0) (.scalar 0)
    have step3 := ((assign (.constant 0 (pReg 0)) : Script PageRegs 12).sound (pReg 17) (s := s2) (t := t) rfl).1
    have whole : side12.Runs s t _ _ := Routine.seq_runs (pReg 17) step1
      (Routine.seq_runs (pReg 17) run2 (Routine.branch_runs (Q := sideOnRight) hbr1 step3))
    have hside : (RecordKeys.side lo hi a b).ret = (.left, 1) := by simp [RecordKeys.side, hlt1]
    have hs1Sz : s1.size = s.size := rfl
    refine ⟨t, whole.mono (by simp only [assign, Script.cost, hside]; omega)
      (by simp only [hs1Sz, hs2Sz, max_self, le_refl]),
      hs2h, by rw [hside]; exact Function.update_self .., ?_⟩
    intro j hj0 hj15 hj16
    exact (Function.update_of_ne (pReg_ne hj0) ..).trans ((hs2keep j hj15).trans (Function.update_of_ne (pReg_ne hj16) ..))
  · have hbr1 : (Comparison.less (pReg 15) (pReg 16)).target s2 = some false := by
      simp [Comparison.target, hs2_15, hs2_16, mt (encode_lt_zero _).mp hlt1]
    obtain ⟨s3, run3, hs3h, hs3_15, hs3keep⟩ := runCmpSK_runs 3 4 1 s2 a b lo fb tag hfbV va vb vlo
      (hs2h.symm ▸ ha) (hs2h.symm ▸ hb) (hs2h.symm ▸ hlo) (hs2h.symm ▸ hfb)
      ((hs2keep 3 (by decide)).trans (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (3 : Fin 20) ≠ 16)), r3]))
      ((hs2keep 4 (by decide)).trans (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 16)), r4]))
      ((hs2keep 1 (by decide)).trans (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 16)), r1]))
      ((hs2keep 18 (by decide)).trans (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 16)), r18]))
    have hs3_16 : s3.reg (pReg 16) = .scalar 0 := (hs3keep 16 (by decide)).trans hs2_16
    have hs3Sz : s3.size = s.size := (congrArg (fun h : Rows 12 => h.keys.card) hs3h).trans hs2Sz
    have hs1Sz : s1.size = s.size := rfl
    have hside2 : (RecordKeys.side lo hi a b).ret.2 = 2 := by simp [RecordKeys.side, hlt1]
    by_cases hlt2 : (RecordKeys.test (.separator a b) (.key lo)).ret = .lt
    · have hbr2 : (Comparison.less (pReg 15) (pReg 16)).target s3 = some true := by
        simp [Comparison.target, hs3_15, hs3_16, (encode_lt_zero _).mpr hlt2]
      let t := s3.put (pReg 0) (.scalar 1)
      have step4 := ((assign (.constant 1 (pReg 0)) : Script PageRegs 12).sound (pReg 17) (s := s3) (t := t) rfl).1
      have br2 : sideOnRight.Runs s2 t _ _ := Routine.seq_runs (pReg 17) run3
        (Routine.branch_runs (Q := (assign (.constant 2 (pReg 0)) : Script PageRegs 12).code (pReg 17)) hbr2 step4)
      have whole : side12.Runs s t _ _ := Routine.seq_runs (pReg 17) step1
        (Routine.seq_runs (pReg 17) run2 (Routine.branch_runs (P := (assign (.constant 0 (pReg 0)) : Script PageRegs 12).code (pReg 17)) hbr1 br2))
      have hside1 : (RecordKeys.side lo hi a b).ret.1 = .right := by simp [RecordKeys.side, hlt1, hlt2]
      refine ⟨t, whole.mono (by simp only [assign, Script.cost, hside2]; omega)
        (by simp only [hs1Sz, hs2Sz, hs3Sz, max_self, le_refl]),
        hs3h.trans hs2h, by rw [hside1]; exact Function.update_self .., ?_⟩
      intro j hj0 hj15 hj16
      exact (Function.update_of_ne (pReg_ne hj0) ..).trans
        ((hs3keep j hj15).trans ((hs2keep j hj15).trans (Function.update_of_ne (pReg_ne hj16) ..)))
    · have hbr2 : (Comparison.less (pReg 15) (pReg 16)).target s3 = some false := by
        simp [Comparison.target, hs3_15, hs3_16, mt (encode_lt_zero _).mp hlt2]
      let t := s3.put (pReg 0) (.scalar 2)
      have step4 := ((assign (.constant 2 (pReg 0)) : Script PageRegs 12).sound (pReg 17) (s := s3) (t := t) rfl).1
      have br2 : sideOnRight.Runs s2 t _ _ := Routine.seq_runs (pReg 17) run3
        (Routine.branch_runs (P := (assign (.constant 1 (pReg 0)) : Script PageRegs 12).code (pReg 17)) hbr2 step4)
      have whole : side12.Runs s t _ _ := Routine.seq_runs (pReg 17) step1
        (Routine.seq_runs (pReg 17) run2 (Routine.branch_runs (P := (assign (.constant 0 (pReg 0)) : Script PageRegs 12).code (pReg 17)) hbr1 br2))
      have hside1 : (RecordKeys.side lo hi a b).ret.1 = .middle := by simp [RecordKeys.side, hlt1, hlt2]
      refine ⟨t, whole.mono (by simp only [assign, Script.cost, hside2]; omega)
        (by simp only [hs1Sz, hs2Sz, hs3Sz, max_self, le_refl]),
        hs3h.trans hs2h, by rw [hside1]; exact Function.update_self .., ?_⟩
      intro j hj0 hj15 hj16
      exact (Function.update_of_ne (pReg_ne hj0) ..).trans
        ((hs3keep j hj15).trans ((hs2keep j hj15).trans (Function.update_of_ne (pReg_ne hj16) ..)))

/-! #### `sharedPage12`: Exact 12-Field `RecordKeys.Page.shared` -/

/-- `pReg 5` = current node pointer (`nd`), `pReg 1` = `loKey`, `pReg 2` = `hiKey`,
`pReg 18` = `fb`, `pReg 19` = `.nil`. Loop flag in `pReg 14` (`.nil` while running,
`.scalar 1` when stopped). Result returned in `pReg 0` (`.ptr child` or `.nil`). -/
def sharedInit : Script PageRegs 12 := ops [
  .assignment (.copy (pReg 0) (pReg 5)),
  .assignment (.clear (pReg 14))]

def sharedBody : Routine PageRegs 12 :=
  let readTag : Script PageRegs 12 := .atom (.read (pReg 5) 6 (pReg 3))
  let onTip : Script PageRegs 12 := ops [
    .read (pReg 5) 2 (pReg 0),
    .assignment (.constant 1 (pReg 14))]
  let readB : Script PageRegs 12 := .atom (.read (pReg 5) 7 (pReg 4))
  let dispatch : Script PageRegs 12 := ops [
    .assignment (.constant 0 (pReg 16))]
  let stepChild : Script PageRegs 12 :=
    .seq dispatch
      (.branch (.equal (pReg 0) (pReg 16))
        (.atom (.read (pReg 5) 2 (pReg 5)))
        (.seq (assign (.constant 1 (pReg 16)))
          (.branch (.equal (pReg 0) (pReg 16))
            (.atom (.read (pReg 5) 3 (pReg 5)))
            (ops [.assignment (.clear (pReg 0)), .assignment (.constant 1 (pReg 14))]))))
  let onFork : Routine PageRegs 12 :=
    .seq (pReg 17) (readB.code (pReg 17))
      (.seq (pReg 17) side12 (stepChild.code (pReg 17)))
  .seq (pReg 17) (readTag.code (pReg 17))
    (.branch (.equal (pReg 3) (pReg 19)) (onTip.code (pReg 17)) onFork)

def sharedPage12 : Routine PageRegs 12 :=
  .seq (pReg 17) (sharedInit.code (pReg 17))
    (.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) sharedBody)

private theorem sharedLoop_runs {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    (p : RecordKeys.Page α) (nd : ℕ) (S : Finset ℕ) (lo hi : RecordKeys.Key)
    (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag)
    (vlo : ∀ r ∈ lo.origin, r.Valid tag) (vhi : ∀ r ∈ hi.origin, r.Valid tag)
    (vp : pageValidKeys tag p)
    (s : Store PageRegs 12) (hheap : s.heap = pg ∪ frame)
    (htk : ∀ i r, tickets.lookup i = some r → s.heap.lookup i = some r)
    (ht : PageTree childAddr tickets pg p nd S)
    {uLo uHi uFb : ℕ}
    (hlo : KeyAt12 s.heap uLo lo) (hhi : KeyAt12 s.heap uHi hi) (hfb : PointAt12 s.heap uFb fb)
    (r5 : s.reg (pReg 5) = .ptr nd)
    (r1 : s.reg (pReg 1) = .ptr uLo) (r2 : s.reg (pReg 2) = .ptr uHi)
    (r14 : s.reg (pReg 14) = .nil) (r18 : s.reg (pReg 18) = .ptr uFb)
    (r19 : s.reg (pReg 19) = .nil) :
    let z := RecordKeys.Page.shared lo hi p
    ∃ t, (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) sharedBody).Runs s t
        ((2 * cmpClock12 + 65) * z.ret.2 + 1) s.size ∧
      t.heap = s.heap ∧
      t.reg (pReg 0) = (match z.ret.1 with | none => .nil | some e => .ptr (childAddr e.data)) ∧
      ∀ j : Fin 20, j ≠ 0 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 14 → j ≠ 15 → j ≠ 16 →
        t.reg (pReg j) = s.reg (pReg j) := by
  induction ht generalizing s with
  | @tip e nd loA hiA ndRow hlk _ _ h2 _ _ _ h6 _ _ _ _ _ _ _ _ _ =>
    have hlkS : s.heap.lookup nd = some ndRow := by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlk)), hlk]
    have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
      simp [Comparison.target, r14, r19]
    let s1 := s.put (pReg 3) .nil
    have hev1 : (Script.atom (.read (pReg 5) 6 (pReg 3)) : Script PageRegs 12).exec s = some s1 := by
      simp [Script.exec, Atom.exec, r5, hlkS, h6, s1]
    have step1 := ((Script.atom (.read (pReg 5) 6 (pReg 3))).sound (pReg 17) hev1).1
    have hbrT : (Comparison.equal (pReg 3) (pReg 19)).target s1 = some true := by
      simp [Comparison.target, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 3)), r19]
    let s2 := (s1.put (pReg 0) (.ptr (childAddr e.data))).put (pReg 14) (.scalar 1)
    have hev2 : (ops [.read (pReg 5) 2 (pReg 0), .assignment (.constant 1 (pReg 14))] : Script PageRegs 12).exec s1 = some s2 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s1,
        Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 3)), r5, hlkS, h2, s2]
    have step2 := ((ops [.read (pReg 5) 2 (pReg 0), .assignment (.constant 1 (pReg 14))]).sound (pReg 17) hev2).1
    have bodyRun : sharedBody.Runs s s2 _ _ := Routine.seq_runs (pReg 17) step1 (Routine.branch_runs hbrT step2)
    have hstop : (Comparison.equal (pReg 14) (pReg 19)).target s2 = some false := by
      have h14s2 : s2.reg (pReg 14) = .scalar 1 := Function.update_self ..
      have h19s2 : s2.reg (pReg 19) = .nil := by
        simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 14)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 0)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 3)), r19]
      simp [Comparison.target, h14s2, h19s2]
    have loopRun := Routine.while_step hgo bodyRun (Routine.while_done (reg := pReg 17) hstop)
    have hs1Sz : s1.size = s.size := rfl
    have hs2Sz : s2.size = s.size := rfl
    refine ⟨s2, loopRun.mono (by
        simp only [ops, Script.cost, RecordKeys.Page.shared]
        omega)
      (by simp only [hs1Sz, hs2Sz, max_self, le_refl]),
      rfl, by simp [RecordKeys.Page.shared, s2, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 14))], ?_⟩
    intro j hj0 hj3 _ _ hj14 _ _
    simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne hj14),
      Function.update_of_ne (pReg_ne hj0), Function.update_of_ne (pReg_ne hj3)]
  | @fork loP hiP ka kb l r nd lNd rNd loA hiA aA bA lSet rSet ndRow hlk _ _ h2 h3 _ _ h6 h7 _ _ _
      _ _ ha hb hl hr _ _ _ il ir =>
    obtain ⟨_, _, va, vb, vpl, vpr⟩ := vp
    have hlkS : s.heap.lookup nd = some ndRow := by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlk)), hlk]
    have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
      simp [Comparison.target, r14, r19]
    let s1 := s.put (pReg 3) (.ptr aA)
    have hev1 : (Script.atom (.read (pReg 5) 6 (pReg 3)) : Script PageRegs 12).exec s = some s1 := by
      simp [Script.exec, Atom.exec, r5, hlkS, h6, s1]
    have step1 := ((Script.atom (.read (pReg 5) 6 (pReg 3))).sound (pReg 17) hev1).1
    have hbrF : (Comparison.equal (pReg 3) (pReg 19)).target s1 = some false := by
      simp [Comparison.target, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 3)), r19]
    let s2 := s1.put (pReg 4) (.ptr bA)
    have hev2 : (Script.atom (.read (pReg 5) 7 (pReg 4)) : Script PageRegs 12).exec s1 = some s2 := by
      simp [Script.exec, Atom.exec, s1, Store.put,
        Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 3)), r5, hlkS, h7, s2]
    have step2 := ((Script.atom (.read (pReg 5) 7 (pReg 4))).sound (pReg 17) hev2).1
    have hpgInS : ∀ i row, pg.lookup i = some row → s.heap.lookup i = some row := fun i row rd => by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd]
    have hkaS : KeyAt12 s.heap aA ka := ha.toKeyAt12 hpgInS htk
    have hkbS : KeyAt12 s.heap bA kb := hb.toKeyAt12 hpgInS htk
    obtain ⟨s3, runSide, hs3h, hs3_0, hs3keep⟩ := side12_runs s2 lo hi ka kb fb tag hfbV vlo vhi va vb
      hlo hhi hkaS hkbS hfb
      (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 4)),
        Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 3)), r1])
      (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 4)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 3)), r2])
      (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (3 : Fin 20) ≠ 4))])
      (by simp [s2, Store.put])
      (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 4)),
        Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 3)), r18])
    have hs3_5 : s3.reg (pReg 5) = .ptr nd :=
      (hs3keep 5 (by decide) (by decide) (by decide)).trans
        (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 3)), r5])
    have hs3lk : s3.heap.lookup nd = some ndRow := hs3h ▸ hlkS
    have hs3Sz : s3.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs3h
    have hs3_14 : s3.reg (pReg 14) = .nil :=
      (hs3keep 14 (by decide) (by decide) (by decide)).trans
        (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (14 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (14 : Fin 20) ≠ 3)), r14])
    have hs3_19 : s3.reg (pReg 19) = .nil :=
      (hs3keep 19 (by decide) (by decide) (by decide)).trans
        (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 3)), r19])
    have hstepCost : (Script.seq (ops [.assignment (.constant 0 (pReg 16))])
        (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 2 (pReg 5)))
          (.seq (assign (.constant 1 (pReg 16)))
            (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 3 (pReg 5)))
              (ops [.assignment (.clear (pReg 0)), .assignment (.constant 1 (pReg 14))])))) : Script PageRegs 12).cost ≤ 12 := by
      simp [ops, assign, Script.cost]
    have hsdPos : 1 ≤ (RecordKeys.side lo hi ka kb).ret.2 := by
      simp [RecordKeys.side]; split <;> simp
    cases hsd : (RecordKeys.side lo hi ka kb).ret.1 with
    | left =>
      let s4 := (s3.put (pReg 16) (.scalar 0)).put (pReg 5) (.ptr lNd)
      have hev4 : (Script.seq (ops [.assignment (.constant 0 (pReg 16))])
          (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 2 (pReg 5)))
            (.seq (assign (.constant 1 (pReg 16)))
              (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 3 (pReg 5)))
                (ops [.assignment (.clear (pReg 0)), .assignment (.constant 1 (pReg 14))])))) : Script PageRegs 12).exec s3 = some s4 := by
        simp [ops, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, Store.put,
          Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 16)),
          Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 16)),
          hs3_0, hsd, sideWord, hs3_5, hs3lk, h2, s4]
      have step4 := ((Script.seq _ _).sound (pReg 17) hev4).1
      have onForkRun := Routine.seq_runs (pReg 17) step2 (Routine.seq_runs (pReg 17) runSide step4)
      have bodyRun : sharedBody.Runs s s4 _ _ := Routine.seq_runs (pReg 17) step1 (Routine.branch_runs hbrF onForkRun)
      have hs4h : s4.heap = s.heap := hs3h
      obtain ⟨t, runRest, hth, ht0, htkeep⟩ := il vpl s4 (hs4h.trans hheap) (hs4h ▸ htk)
        (hs4h ▸ hlo) (hs4h ▸ hhi) (hs4h ▸ hfb) (Function.update_self ..)
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 16)),
          hs3keep 1 (by decide) (by decide) (by decide), s2, s1,
          Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 3)), r1])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 16)),
          hs3keep 2 (by decide) (by decide) (by decide), s2, s1,
          Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 3)), r2])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (14 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (14 : Fin 20) ≠ 16)), hs3_14])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 16)),
          hs3keep 18 (by decide) (by decide) (by decide), s2, s1,
          Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 3)), r18])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 16)), hs3_19])
      have loopRun := Routine.while_step hgo bodyRun runRest
      have hs1Sz : s1.size = s.size := rfl
      have hs2Sz : s2.size = s.size := rfl
      have hs4Sz : s4.size = s.size := hs3Sz
      refine ⟨t, loopRun.mono (by
          simp only [RecordKeys.Page.shared, hsd, Nat.mul_add, ops, assign, Script.cost]
          have h1s : (2 * cmpClock12 + 40) * (RecordKeys.side lo hi ka kb).ret.2 + 25 ≤
              (2 * cmpClock12 + 65) * (RecordKeys.side lo hi ka kb).ret.2 := by nlinarith
          omega)
        (by simp only [hs1Sz, hs2Sz, hs3Sz, hs4Sz, max_self, le_refl]),
        hth.trans hs4h, by simpa [RecordKeys.Page.shared, hsd] using ht0, ?_⟩
      intro j hj0 hj3 hj4 hj5 hj14 hj15 hj16
      refine (htkeep j hj0 hj3 hj4 hj5 hj14 hj15 hj16).trans ?_
      simp [s4, Store.put, Function.update_of_ne (pReg_ne hj5), Function.update_of_ne (pReg_ne hj16),
        hs3keep j hj0 hj15 hj16, s2, s1, Function.update_of_ne (pReg_ne hj4), Function.update_of_ne (pReg_ne hj3)]
    | right =>
      let s4 := ((s3.put (pReg 16) (.scalar 0)).put (pReg 16) (.scalar 1)).put (pReg 5) (.ptr rNd)
      have hev4 : (Script.seq (ops [.assignment (.constant 0 (pReg 16))])
          (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 2 (pReg 5)))
            (.seq (assign (.constant 1 (pReg 16)))
              (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 3 (pReg 5)))
                (ops [.assignment (.clear (pReg 0)), .assignment (.constant 1 (pReg 14))])))) : Script PageRegs 12).exec s3 = some s4 := by
        simp [ops, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, Store.put,
          Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 16)),
          Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 16)),
          hs3_0, hsd, sideWord, hs3_5, hs3lk, h3, s4]
      have step4 := ((Script.seq _ _).sound (pReg 17) hev4).1
      have onForkRun := Routine.seq_runs (pReg 17) step2 (Routine.seq_runs (pReg 17) runSide step4)
      have bodyRun : sharedBody.Runs s s4 _ _ := Routine.seq_runs (pReg 17) step1 (Routine.branch_runs hbrF onForkRun)
      have hs4h : s4.heap = s.heap := hs3h
      obtain ⟨t, runRest, hth, ht0, htkeep⟩ := ir vpr s4 (hs4h.trans hheap) (hs4h ▸ htk)
        (hs4h ▸ hlo) (hs4h ▸ hhi) (hs4h ▸ hfb) (Function.update_self ..)
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 16)),
          hs3keep 1 (by decide) (by decide) (by decide), s2, s1,
          Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 3)), r1])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 16)),
          hs3keep 2 (by decide) (by decide) (by decide), s2, s1,
          Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 3)), r2])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (14 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (14 : Fin 20) ≠ 16)), hs3_14])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 16)),
          hs3keep 18 (by decide) (by decide) (by decide), s2, s1,
          Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 4)),
          Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 3)), r18])
        (by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 5)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 16)), hs3_19])
      have loopRun := Routine.while_step hgo bodyRun runRest
      have hs1Sz : s1.size = s.size := rfl
      have hs2Sz : s2.size = s.size := rfl
      have hs4Sz : s4.size = s.size := hs3Sz
      refine ⟨t, loopRun.mono (by
          simp only [RecordKeys.Page.shared, hsd, Nat.mul_add, ops, assign, Script.cost]
          have h1s : (2 * cmpClock12 + 40) * (RecordKeys.side lo hi ka kb).ret.2 + 25 ≤
              (2 * cmpClock12 + 65) * (RecordKeys.side lo hi ka kb).ret.2 := by nlinarith
          omega)
        (by simp only [hs1Sz, hs2Sz, hs3Sz, hs4Sz, max_self, le_refl]),
        hth.trans hs4h, by simpa [RecordKeys.Page.shared, hsd] using ht0, ?_⟩
      intro j hj0 hj3 hj4 hj5 hj14 hj15 hj16
      refine (htkeep j hj0 hj3 hj4 hj5 hj14 hj15 hj16).trans ?_
      simp [s4, Store.put, Function.update_of_ne (pReg_ne hj5), Function.update_of_ne (pReg_ne hj16),
        hs3keep j hj0 hj15 hj16, s2, s1, Function.update_of_ne (pReg_ne hj4), Function.update_of_ne (pReg_ne hj3)]
    | middle =>
      let s4 := (((s3.put (pReg 16) (.scalar 0)).put (pReg 16) (.scalar 1)).put (pReg 0) .nil).put (pReg 14) (.scalar 1)
      have hev4 : (Script.seq (ops [.assignment (.constant 0 (pReg 16))])
          (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 2 (pReg 5)))
            (.seq (assign (.constant 1 (pReg 16)))
              (.branch (.equal (pReg 0) (pReg 16)) (.atom (.read (pReg 5) 3 (pReg 5)))
                (ops [.assignment (.clear (pReg 0)), .assignment (.constant 1 (pReg 14))])))) : Script PageRegs 12).exec s3 = some s4 := by
        simp [ops, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, Store.put,
          Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 16)),
          hs3_0, hsd, sideWord, s4]
      have step4 := ((Script.seq _ _).sound (pReg 17) hev4).1
      have onForkRun := Routine.seq_runs (pReg 17) step2 (Routine.seq_runs (pReg 17) runSide step4)
      have bodyRun : sharedBody.Runs s s4 _ _ := Routine.seq_runs (pReg 17) step1 (Routine.branch_runs hbrF onForkRun)
      have hstop : (Comparison.equal (pReg 14) (pReg 19)).target s4 = some false := by
        have h14s4 : s4.reg (pReg 14) = .scalar 1 := Function.update_self ..
        have h19 : s4.reg (pReg 19) = .nil := by
          simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 14)),
            Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 0)),
            Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 16)), hs3_19]
        simp [Comparison.target, h14s4, h19]
      have loopRun := Routine.while_step hgo bodyRun (Routine.while_done (reg := pReg 17) hstop)
      have hs1Sz : s1.size = s.size := rfl
      have hs2Sz : s2.size = s.size := rfl
      have hs4Sz : s4.size = s.size := hs3Sz
      refine ⟨s4, loopRun.mono (by
          simp only [RecordKeys.Page.shared, hsd, Nat.zero_add, ops, assign, Script.cost]
          have h1s : (2 * cmpClock12 + 40) * (RecordKeys.side lo hi ka kb).ret.2 + 25 ≤
              (2 * cmpClock12 + 65) * (RecordKeys.side lo hi ka kb).ret.2 := by nlinarith
          omega)
        (by simp only [hs1Sz, hs2Sz, hs3Sz, hs4Sz, max_self, le_refl]),
        hs3h, by simp [RecordKeys.Page.shared, hsd, s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 14))], ?_⟩
      intro j hj0 hj3 hj4 _ hj14 hj15 hj16
      simp [s4, Store.put, Function.update_of_ne (pReg_ne hj14), Function.update_of_ne (pReg_ne hj0),
        Function.update_of_ne (pReg_ne hj16), hs3keep j hj0 hj15 hj16, s2, s1,
        Function.update_of_ne (pReg_ne hj4), Function.update_of_ne (pReg_ne hj3)]

theorem sharedPage12_runs {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    (p : RecordKeys.Page α) (root : ℕ) (S : Finset ℕ) (lo hi : RecordKeys.Key)
    (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag)
    (vlo : ∀ r ∈ lo.origin, r.Valid tag) (vhi : ∀ r ∈ hi.origin, r.Valid tag)
    (vp : pageValidKeys tag p)
    (s : Store PageRegs 12) (hheap : s.heap = pg ∪ frame)
    (htk : ∀ i r, tickets.lookup i = some r → s.heap.lookup i = some r)
    (ht : PageTree childAddr tickets pg p root S)
    {uLo uHi uFb : ℕ}
    (hlo : KeyAt12 s.heap uLo lo) (hhi : KeyAt12 s.heap uHi hi) (hfb : PointAt12 s.heap uFb fb)
    (r0 : s.reg (pReg 0) = .ptr root)
    (r1 : s.reg (pReg 1) = .ptr uLo) (r2 : s.reg (pReg 2) = .ptr uHi)
    (r18 : s.reg (pReg 18) = .ptr uFb) (r19 : s.reg (pReg 19) = .nil) :
    let z := RecordKeys.Page.shared lo hi p
    ∃ t, sharedPage12.Runs s t ((2 * cmpClock12 + 75) * z.ret.2) s.size ∧
      t.heap = s.heap ∧
      t.reg (pReg 0) = (match z.ret.1 with | none => .nil | some e => .ptr (childAddr e.data)) ∧
      ∀ j : Fin 20, j ≠ 0 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 14 → j ≠ 15 → j ≠ 16 →
        t.reg (pReg j) = s.reg (pReg j) := by
  let s1 := (s.put (pReg 5) (.ptr root)).put (pReg 14) .nil
  have hev1 : sharedInit.exec s = some s1 := by
    simp [sharedInit, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r0, s1]
  have step1 := (sharedInit.sound (pReg 17) hev1).1
  obtain ⟨t, runL, hth, ht0, htkeep⟩ := sharedLoop_runs p root S lo hi fb tag hfbV vlo vhi vp s1 hheap htk ht
    hlo hhi hfb
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 14))])
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 14)),
      Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 5)), r1])
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 14)),
      Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 5)), r2])
    (Function.update_self ..)
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 14)),
      Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 5)), r18])
    (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 14)),
      Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 5)), r19])
  have whole := Routine.seq_runs (pReg 17) step1 runL
  have hpos : 1 ≤ (RecordKeys.Page.shared lo hi p).ret.2 := by
    cases p with
    | tip _ => simp [RecordKeys.Page.shared]
    | fork _ _ a b _ _ =>
      simp only [RecordKeys.Page.shared]
      have : 1 ≤ (RecordKeys.side lo hi a b).ret.2 := by simp [RecordKeys.side]; split <;> simp
      omega
  have hc1 : sharedInit.cost = 4 := by simp [sharedInit, ops, Script.cost]
  refine ⟨t, whole.mono (by rw [hc1]; nlinarith) (by simp [s1, Store.size, Store.put]), hth, ht0, ?_⟩
  intro j hj0 hj3 hj4 hj5 hj14 hj15 hj16
  refine (htkeep j hj0 hj3 hj4 hj5 hj14 hj15 hj16).trans ?_
  simp [s1, Store.put, Function.update_of_ne (pReg_ne hj14), Function.update_of_ne (pReg_ne hj5)]

/-! ### 3. `SeekStack`, `seekPage12`, and `closeInPlace12` -/

/-- Physical ancestor stack connecting a focused subtree `(curNd, curSet, curP)`
up to the page root `(topNd, topSet)`, stored in `stkRows` (linked via field `1`). -/
inductive SeekStack {α : Type*} (childAddr : α → ℕ) (tickets pg stkRows : Rows 12) :
    ℕ → Finset ℕ → RecordKeys.Page α → Word → List ℕ → List (RecordKeys.Page.Frame α) → ℕ → Finset ℕ → Prop
  | nil {nd S p} :
      SeekStack childAddr tickets pg stkRows nd S p .nil [] [] nd S
  | cons_left {lNd lSet l rNd rSet r nd lo hi a b loA hiA aA bA cell tailW tailAddrs frames topNd topSet}
      (ndRow cellRow : Fin 12 → Word)
      (hcell : stkRows.lookup cell = some cellRow)
      (hc0 : cellRow 0 = .ptr nd) (hc1 : cellRow 1 = tailW)
      (hcNot : cell ∉ tailAddrs)
      (hlk : pg.lookup nd = some ndRow)
      (h0 : ndRow 0 = .scalar (QueryPageMachine.separator a b).num)
      (h1 : ndRow 1 = .scalar (QueryPageMachine.separator a b).den)
      (h2 : ndRow 2 = .ptr lNd) (h3 : ndRow 3 = .ptr rNd)
      (h4 : ndRow 4 = .ptr loA) (h5 : ndRow 5 = .ptr hiA)
      (h6 : ndRow 6 = .ptr aA) (h7 : ndRow 7 = .ptr bA)
      (h8 : ndRow 8 = .nil) (h9 : ndRow 9 = .nil) (h11 : ndRow 11 = .nil)
      (hlo : KeyOwned12 tickets pg loA lo) (hhi : KeyOwned12 tickets pg hiA hi)
      (ha : KeyOwned12 tickets pg aA a) (hb : KeyOwned12 tickets pg bA b)
      (hr : PageTree childAddr tickets pg r rNd rSet)
      (hdisLR : Disjoint lSet rSet)
      (hcard5 : ({nd, loA, hiA, aA, bA} : Finset ℕ).card = 5)
      (hdisTop : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) (lSet ∪ rSet))
      (htail : SeekStack childAddr tickets pg stkRows nd ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet))
        (.fork lo hi a b l r) tailW tailAddrs frames topNd topSet) :
      SeekStack childAddr tickets pg stkRows lNd lSet l (.ptr cell) (cell :: tailAddrs) (.left r :: frames) topNd topSet
  | cons_right {lNd lSet l rNd rSet r nd lo hi a b loA hiA aA bA cell tailW tailAddrs frames topNd topSet}
      (ndRow cellRow : Fin 12 → Word)
      (hcell : stkRows.lookup cell = some cellRow)
      (hc0 : cellRow 0 = .ptr nd) (hc1 : cellRow 1 = tailW)
      (hcNot : cell ∉ tailAddrs)
      (hlk : pg.lookup nd = some ndRow)
      (h0 : ndRow 0 = .scalar (QueryPageMachine.separator a b).num)
      (h1 : ndRow 1 = .scalar (QueryPageMachine.separator a b).den)
      (h2 : ndRow 2 = .ptr lNd) (h3 : ndRow 3 = .ptr rNd)
      (h4 : ndRow 4 = .ptr loA) (h5 : ndRow 5 = .ptr hiA)
      (h6 : ndRow 6 = .ptr aA) (h7 : ndRow 7 = .ptr bA)
      (h8 : ndRow 8 = .nil) (h9 : ndRow 9 = .nil) (h11 : ndRow 11 = .nil)
      (hlo : KeyOwned12 tickets pg loA lo) (hhi : KeyOwned12 tickets pg hiA hi)
      (ha : KeyOwned12 tickets pg aA a) (hb : KeyOwned12 tickets pg bA b)
      (hl : PageTree childAddr tickets pg l lNd lSet)
      (hdisLR : Disjoint lSet rSet)
      (hcard5 : ({nd, loA, hiA, aA, bA} : Finset ℕ).card = 5)
      (hdisTop : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) (lSet ∪ rSet))
      (htail : SeekStack childAddr tickets pg stkRows nd ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet))
        (.fork lo hi a b l r) tailW tailAddrs frames topNd topSet) :
      SeekStack childAddr tickets pg stkRows rNd rSet r (.ptr cell) (cell :: tailAddrs) (.right l :: frames) topNd topSet

theorem SeekStack.meta_ {α} {childAddr : α → ℕ} {tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet}
    (hs : SeekStack childAddr tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet) :
    stkAddrs.Nodup ∧ stkAddrs.length = frames.length ∧
    stkW = Arena.front stkAddrs .nil ∧ Arena.SpineAt (F := 10) 1 stkRows stkAddrs ∧
    curSet ⊆ topSet := by
  induction hs with
  | nil => exact ⟨List.nodup_nil, rfl, rfl, trivial, Finset.Subset.rfl⟩
  | cons_left _ cellRow hcell _ hc1 hcNot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨nd, len, front, sp, sub⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨hcNot, nd⟩, by simp [len], rfl, ?_, ?_⟩
    · dsimp only [Arena.SpineAt]; exact ⟨⟨cellRow, hcell, hc1.trans front⟩, sp⟩
    · exact (Finset.subset_union_left.trans Finset.subset_union_right).trans sub
  | cons_right _ cellRow hcell _ hc1 hcNot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨nd, len, front, sp, sub⟩ := ih
    refine ⟨List.nodup_cons.mpr ⟨hcNot, nd⟩, by simp [len], rfl, ?_, ?_⟩
    · dsimp only [Arena.SpineAt]; exact ⟨⟨cellRow, hcell, hc1.trans front⟩, sp⟩
    · exact (Finset.subset_union_right.trans Finset.subset_union_right).trans sub

theorem SeekStack.mono_stk {α} {childAddr : α → ℕ} {tickets pg stkRows stkRows' curNd curSet curP stkW stkAddrs frames topNd topSet}
    (hs : SeekStack childAddr tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet)
    (heq : ∀ c ∈ stkAddrs, stkRows'.lookup c = stkRows.lookup c) :
    SeekStack childAddr tickets pg stkRows' curNd curSet curP stkW stkAddrs frames topNd topSet := by
  induction hs with
  | nil => exact .nil
  | cons_left ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hr hdisLR hc5 hdisTop _ ih =>
    exact .cons_left ndRow cellRow ((heq _ (.head _)).trans hcell) hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      hlo hhi ha hb hr hdisLR hc5 hdisTop (ih (fun c hc => heq c (.tail _ hc)))
  | cons_right ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hdisLR hc5 hdisTop _ ih =>
    exact .cons_right ndRow cellRow ((heq _ (.head _)).trans hcell) hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      hlo hhi ha hb hl hdisLR hc5 hdisTop (ih (fun c hc => heq c (.tail _ hc)))

/-- Modifying `pg` ONLY inside `curSet` preserves the entire enclosing `SeekStack`! -/
theorem SeekStack.mono_pg_outside {α} {childAddr : α → ℕ} {tickets pg pg' stkRows curNd curSet curP stkW stkAddrs frames topNd topSet}
    (hs : SeekStack childAddr tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet)
    (hout : ∀ x, x ∉ curSet → pg'.lookup x = pg.lookup x) :
    SeekStack childAddr tickets pg' stkRows curNd curSet curP stkW stkAddrs frames topNd topSet := by
  induction hs with
  | nil => exact .nil
  | @cons_left lNd lSet l rNd rSet r nd lo hi a b loA hiA aA bA cell tailW tailAddrs frames topNd topSet
      ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hr hdisLR hc5 hdisTop _ ih =>
    have hnotL : ∀ x ∈ ({nd, loA, hiA, aA, bA} : Finset ℕ), x ∉ lSet := fun x hx hl =>
      Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_left _ hl)
    have hnotLR : ∀ x ∈ rSet, x ∉ lSet := fun x hx hl => Finset.disjoint_left.mp hdisLR hl hx
    exact .cons_left ndRow cellRow hcell hc0 hc1 hcNot
      ((hout nd (hnotL nd (by simp))).trans hlk) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono (hout loA (hnotL loA (by simp))))
      (hhi.mono (hout hiA (hnotL hiA (by simp))))
      (ha.mono (hout aA (hnotL aA (by simp))))
      (hb.mono (hout bA (hnotL bA (by simp))))
      (hr.mono (fun x hx => hout x (hnotLR x hx)))
      hdisLR hc5 hdisTop
      (ih (fun x hx => hout x (fun hl => hx (Finset.mem_union_right _ (Finset.mem_union_left _ hl)))))
  | @cons_right lNd lSet l rNd rSet r nd lo hi a b loA hiA aA bA cell tailW tailAddrs frames topNd topSet
      ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hdisLR hc5 hdisTop _ ih =>
    have hnotR : ∀ x ∈ ({nd, loA, hiA, aA, bA} : Finset ℕ), x ∉ rSet := fun x hx hr =>
      Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_right _ hr)
    have hnotRL : ∀ x ∈ lSet, x ∉ rSet := fun x hx hr => Finset.disjoint_left.mp hdisLR hx hr
    exact .cons_right ndRow cellRow hcell hc0 hc1 hcNot
      ((hout nd (hnotR nd (by simp))).trans hlk) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono (hout loA (hnotR loA (by simp))))
      (hhi.mono (hout hiA (hnotR hiA (by simp))))
      (ha.mono (hout aA (hnotR aA (by simp))))
      (hb.mono (hout bA (hnotR bA (by simp))))
      (hl.mono (fun x hx => hout x (hnotRL x hx)))
      hdisLR hc5 hdisTop
      (ih (fun x hx => hout x (fun hr => hx (Finset.mem_union_right _ (Finset.mem_union_right _ hr)))))

/-- Replace the focused subtree key-set `curSet` with `newSet` (and `curP` with `newP`)
when `newSet` is disjoint from `topSet \ curSet` and `pg'` agrees with `pg` outside `curSet`. -/
theorem SeekStack.replace_cur {α} {childAddr : α → ℕ} {tickets pg pg' stkRows curNd curSet newSet curP newP stkW stkAddrs frames topNd topSet}
    (hs : SeekStack childAddr tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet)
    (hdis : Disjoint newSet (topSet \ curSet))
    (hout : ∀ x ∈ topSet, x ∉ curSet → pg'.lookup x = pg.lookup x) :
    SeekStack childAddr tickets pg' stkRows curNd newSet newP stkW stkAddrs frames topNd ((topSet \ curSet) ∪ newSet) := by
  induction hs generalizing newSet newP with
  | nil =>
    rw [Finset.sdiff_self, Finset.empty_union]
    exact .nil
  | @cons_left lNd lSet l rNd rSet r nd lo hi a b loA hiA aA bA cell tailW tailAddrs frames topNd topSet
      ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hr hdisLR hc5 hdisTop htail ih =>
    have hPsub : ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet)) ⊆ topSet := htail.meta_.2.2.2.2
    have hnotL : ∀ x ∈ ({nd, loA, hiA, aA, bA} : Finset ℕ), x ∉ lSet := fun x hx hl =>
      Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_left _ hl)
    have hnotLR : ∀ x ∈ rSet, x ∉ lSet := fun x hx hl => Finset.disjoint_left.mp hdisLR hl hx
    have hdisNR : Disjoint newSet rSet := Finset.disjoint_left.mpr fun x hx hr_ =>
      Finset.disjoint_left.mp hdis hx (Finset.mem_sdiff.mpr
        ⟨hPsub (Finset.mem_union_right _ (Finset.mem_union_right _ hr_)), hnotLR x hr_⟩)
    have hdisTop' : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) (newSet ∪ rSet) :=
      Finset.disjoint_left.mpr fun x hx hnr => by
        rcases Finset.mem_union.mp hnr with hn | hr_
        · exact Finset.disjoint_left.mp hdis hn (Finset.mem_sdiff.mpr
            ⟨hPsub (Finset.mem_union_left _ hx), hnotL x hx⟩)
        · exact Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_right _ hr_)
    let PSet := ({nd, loA, hiA, aA, bA} : Finset ℕ) ∪ (lSet ∪ rSet)
    let newPSet := ({nd, loA, hiA, aA, bA} : Finset ℕ) ∪ (newSet ∪ rSet)
    have hdisNewP : Disjoint newPSet (topSet \ PSet) :=
      Finset.disjoint_left.mpr fun x hx hs_ => by
        obtain ⟨htop, hnotP⟩ := Finset.mem_sdiff.mp hs_
        rcases Finset.mem_union.mp hx with h5 | hnr
        · exact hnotP (Finset.mem_union_left _ h5)
        · rcases Finset.mem_union.mp hnr with hn | hr_
          · exact Finset.disjoint_left.mp hdis hn (Finset.mem_sdiff.mpr
              ⟨htop, fun hl => hnotP (Finset.mem_union_right _ (Finset.mem_union_left _ hl))⟩)
          · exact hnotP (Finset.mem_union_right _ (Finset.mem_union_right _ hr_))
    have hunionEq : (topSet \ PSet) ∪ newPSet = (topSet \ lSet) ∪ newSet := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, newPSet, PSet]
      constructor
      · rintro (⟨ht, hnp⟩ | (h5 | (hn | hr_)))
        · exact .inl ⟨ht, fun hl => hnp (.inr (.inl hl))⟩
        · exact .inl ⟨hPsub (Finset.mem_union_left _ h5), hnotL x h5⟩
        · exact .inr hn
        · exact .inl ⟨hPsub (Finset.mem_union_right _ (Finset.mem_union_right _ hr_)), hnotLR x hr_⟩
      · rintro (⟨ht, hnl⟩ | hn)
        · by_cases h5 : x ∈ ({nd, loA, hiA, aA, bA} : Finset ℕ)
          · exact .inr (.inl h5)
          · by_cases hr_ : x ∈ rSet
            · exact .inr (.inr (.inr hr_))
            · exact .inl ⟨ht, by simp [h5, hnl, hr_]⟩
        · exact .inr (.inr (.inl hn))
    have htail' := ih (newSet := newPSet) (newP := .fork lo hi a b newP r) hdisNewP
      (fun x htop hx => hout x htop (fun hl => hx (Finset.mem_union_right _ (Finset.mem_union_left _ hl))))
    rw [hunionEq] at htail'
    exact .cons_left ndRow cellRow hcell hc0 hc1 hcNot
      ((hout nd (hPsub (Finset.mem_union_left _ (by simp))) (hnotL nd (by simp))).trans hlk)
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono (hout loA (hPsub (Finset.mem_union_left _ (by simp))) (hnotL loA (by simp))))
      (hhi.mono (hout hiA (hPsub (Finset.mem_union_left _ (by simp))) (hnotL hiA (by simp))))
      (ha.mono (hout aA (hPsub (Finset.mem_union_left _ (by simp))) (hnotL aA (by simp))))
      (hb.mono (hout bA (hPsub (Finset.mem_union_left _ (by simp))) (hnotL bA (by simp))))
      (hr.mono (fun x hx => hout x (hPsub (Finset.mem_union_right _ (Finset.mem_union_right _ hx))) (hnotLR x hx)))
      hdisNR hc5 hdisTop' htail'
  | @cons_right lNd lSet l rNd rSet r nd lo hi a b loA hiA aA bA cell tailW tailAddrs frames topNd topSet
      ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hdisLR hc5 hdisTop htail ih =>
    have hPsub : ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet)) ⊆ topSet := htail.meta_.2.2.2.2
    have hnotR : ∀ x ∈ ({nd, loA, hiA, aA, bA} : Finset ℕ), x ∉ rSet := fun x hx hr_ =>
      Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_right _ hr_)
    have hnotRL : ∀ x ∈ lSet, x ∉ rSet := fun x hx hr_ => Finset.disjoint_left.mp hdisLR hx hr_
    have hdisLN : Disjoint lSet newSet := Finset.disjoint_left.mpr fun x hl_ hx =>
      Finset.disjoint_left.mp hdis hx (Finset.mem_sdiff.mpr
        ⟨hPsub (Finset.mem_union_right _ (Finset.mem_union_left _ hl_)), hnotRL x hl_⟩)
    have hdisTop' : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) (lSet ∪ newSet) :=
      Finset.disjoint_left.mpr fun x hx hln => by
        rcases Finset.mem_union.mp hln with hl_ | hn
        · exact Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_left _ hl_)
        · exact Finset.disjoint_left.mp hdis hn (Finset.mem_sdiff.mpr
            ⟨hPsub (Finset.mem_union_left _ hx), hnotR x hx⟩)
    let PSet := ({nd, loA, hiA, aA, bA} : Finset ℕ) ∪ (lSet ∪ rSet)
    let newPSet := ({nd, loA, hiA, aA, bA} : Finset ℕ) ∪ (lSet ∪ newSet)
    have hdisNewP : Disjoint newPSet (topSet \ PSet) :=
      Finset.disjoint_left.mpr fun x hx hs_ => by
        obtain ⟨htop, hnotP⟩ := Finset.mem_sdiff.mp hs_
        rcases Finset.mem_union.mp hx with h5 | hln
        · exact hnotP (Finset.mem_union_left _ h5)
        · rcases Finset.mem_union.mp hln with hl_ | hn
          · exact hnotP (Finset.mem_union_right _ (Finset.mem_union_left _ hl_))
          · exact Finset.disjoint_left.mp hdis hn (Finset.mem_sdiff.mpr
              ⟨htop, fun hr_ => hnotP (Finset.mem_union_right _ (Finset.mem_union_right _ hr_))⟩)
    have hunionEq : (topSet \ PSet) ∪ newPSet = (topSet \ rSet) ∪ newSet := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, newPSet, PSet]
      constructor
      · rintro (⟨ht, hnp⟩ | (h5 | (hl_ | hn)))
        · exact .inl ⟨ht, fun hr_ => hnp (.inr (.inr hr_))⟩
        · exact .inl ⟨hPsub (Finset.mem_union_left _ h5), hnotR x h5⟩
        · exact .inl ⟨hPsub (Finset.mem_union_right _ (Finset.mem_union_left _ hl_)), hnotRL x hl_⟩
        · exact .inr hn
      · rintro (⟨ht, hnr⟩ | hn)
        · by_cases h5 : x ∈ ({nd, loA, hiA, aA, bA} : Finset ℕ)
          · exact .inr (.inl h5)
          · by_cases hl_ : x ∈ lSet
            · exact .inr (.inr (.inl hl_))
            · exact .inl ⟨ht, by simp [h5, hl_, hnr]⟩
        · exact .inr (.inr (.inr hn))
    have htail' := ih (newSet := newPSet) (newP := .fork lo hi a b l newP) hdisNewP
      (fun x htop hx => hout x htop (fun hr_ => hx (Finset.mem_union_right _ (Finset.mem_union_right _ hr_))))
    rw [hunionEq] at htail'
    exact .cons_right ndRow cellRow hcell hc0 hc1 hcNot
      ((hout nd (hPsub (Finset.mem_union_left _ (by simp))) (hnotR nd (by simp))).trans hlk)
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
      (hlo.mono (hout loA (hPsub (Finset.mem_union_left _ (by simp))) (hnotR loA (by simp))))
      (hhi.mono (hout hiA (hPsub (Finset.mem_union_left _ (by simp))) (hnotR hiA (by simp))))
      (ha.mono (hout aA (hPsub (Finset.mem_union_left _ (by simp))) (hnotR aA (by simp))))
      (hb.mono (hout bA (hPsub (Finset.mem_union_left _ (by simp))) (hnotR bA (by simp))))
      (hl.mono (fun x hx => hout x (hPsub (Finset.mem_union_right _ (Finset.mem_union_left _ hx))) (hnotRL x hx)))
      hdisLN hc5 hdisTop' htail'

/-- Replace the focused subtree in `Page.close frames cur` gives exact in-order leaf replacement. -/
theorem pageItems_close {α : Type*} (frames : List (RecordKeys.Page.Frame α)) (p1 p2 : RecordKeys.Page α) :
    ∃ pre post,
      pageItems (RecordKeys.Page.close frames p1).ret = pre ++ pageItems p1 ++ post ∧
      pageItems (RecordKeys.Page.close frames p2).ret = pre ++ pageItems p2 ++ post := by
  induction frames generalizing p1 p2 with
  | nil => exact ⟨[], [], by simp [RecordKeys.Page.close], by simp [RecordKeys.Page.close]⟩
  | cons f fs ih =>
    cases f with
    | left r =>
      obtain ⟨pre, post, h1, h2⟩ := ih (RecordKeys.Page.link p1 r) (RecordKeys.Page.link p2 r)
      refine ⟨pre, pageItems r ++ post, ?_, ?_⟩
      · simpa [RecordKeys.Page.close, RecordKeys.Page.Frame.enclose, RecordKeys.Page.link,
          pageItems, List.append_assoc] using h1
      · simpa [RecordKeys.Page.close, RecordKeys.Page.Frame.enclose, RecordKeys.Page.link,
          pageItems, List.append_assoc] using h2
    | right l =>
      obtain ⟨pre, post, h1, h2⟩ := ih (RecordKeys.Page.link l p1) (RecordKeys.Page.link l p2)
      refine ⟨pre ++ pageItems l, post, ?_, ?_⟩
      · simpa [RecordKeys.Page.close, RecordKeys.Page.Frame.enclose, RecordKeys.Page.link,
          pageItems, List.append_assoc] using h1
      · simpa [RecordKeys.Page.close, RecordKeys.Page.Frame.enclose, RecordKeys.Page.link,
          pageItems, List.append_assoc] using h2

/-! #### `seekPage12`: Exact 12-Field `RecordKeys.Page.seek` -/

/-- Inputs: `pReg 0 = .ptr root`, `pReg 1 = .ptr xKey`, `pReg 18 = .ptr fb`, `pReg 19 = .nil`.
Outputs: `pReg 0 = .ptr tipNd`, `pReg 2 = stkHead`, `pReg 3 = .ptr childAddr`. -/
def seekInit : Script PageRegs 12 :=
  .seq (ops [.assignment (.clear (pReg 2)), .read (pReg 0) 6 (pReg 6)])
    (.branch (.equal (pReg 6) (pReg 19))
      (assign (.constant 1 (pReg 14)))
      (assign (.clear (pReg 14))))

def seekBody : Routine PageRegs 12 :=
  let pushCell : Routine PageRegs 12 :=
    .seq (pReg 17) (Barrier.allocReg (pReg 7))
      ((ops [.write (pReg 7) 0 (pReg 0), .write (pReg 7) 1 (pReg 2),
        .assignment (.copy (pReg 7) (pReg 2)),
        .read (pReg 0) 6 (pReg 6), .read (pReg 0) 7 (pReg 7),
        .assignment (.constant 0 (pReg 16))]).code (pReg 17))
  let stepNext : Script PageRegs 12 :=
    .seq (.branch (.less (pReg 15) (pReg 16))
        (.atom (.read (pReg 0) 2 (pReg 0)))
        (.atom (.read (pReg 0) 3 (pReg 0))))
      (.seq (.atom (.read (pReg 0) 6 (pReg 6)))
        (.branch (.equal (pReg 6) (pReg 19))
          (assign (.constant 1 (pReg 14)))
          (assign (.clear (pReg 14)))))
  .seq (pReg 17) pushCell
    (.seq (pReg 17) (runCmpKS 1 6 7) (stepNext.code (pReg 17)))

def seekPage12 : Routine PageRegs 12 :=
  .seq (pReg 17) (seekInit.code (pReg 17))
    (.seq (pReg 17) (.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) seekBody)
      ((.atom (.read (pReg 0) 2 (pReg 3)) : Script PageRegs 12).code (pReg 17)))

private def pageFlag {α : Type*} : RecordKeys.Page α → Word
  | .tip _ => .scalar 1
  | .fork .. => .nil

private theorem seekBody_step {α : Type*} {childAddr : α → ℕ} {tickets pg stkRows frame : Rows 12}
    (x : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (vx : ∀ r ∈ x.origin, r.Valid tag)
    {ka kb : RecordKeys.Key} {l r : RecordKeys.Page α}
    {nd lNd rNd aA bA : ℕ} {lSet rSet : Finset ℕ}
    {ndRow : Fin 12 → Word} {stkW : Word} {stkAddrs : List ℕ}
    (va : ∀ r ∈ ka.origin, r.Valid tag) (vb : ∀ r ∈ kb.origin, r.Valid tag)
    (s : Store PageRegs 12) (hheap : s.heap = stkRows ∪ (pg ∪ frame))
    (hdisSP : stkRows.Disjoint pg) (hdisSF : stkRows.Disjoint frame)
    (hstkKeys : stkRows.keys = stkAddrs.toFinset)
    (htk : ∀ i r, tickets.lookup i = some r → (pg ∪ frame).lookup i = some r)
    (hlk : pg.lookup nd = some ndRow)
    (h2 : ndRow 2 = .ptr lNd) (h3 : ndRow 3 = .ptr rNd)
    (h6 : ndRow 6 = .ptr aA) (h7 : ndRow 7 = .ptr bA)
    (ha : KeyOwned12 tickets pg aA ka) (hb : KeyOwned12 tickets pg bA kb)
    (hl : PageTree childAddr tickets pg l lNd lSet)
    (hr : PageTree childAddr tickets pg r rNd rSet)
    {uX uFb : ℕ}
    (hx : KeyAt12 (pg ∪ frame) uX x) (hfb : PointAt12 (pg ∪ frame) uFb fb)
    (r0 : s.reg (pReg 0) = .ptr nd) (r1 : s.reg (pReg 1) = .ptr uX)
    (r2 : s.reg (pReg 2) = stkW) (r18 : s.reg (pReg 18) = .ptr uFb) (r19 : s.reg (pReg 19) = .nil) :
    let lt := ((RecordKeys.test (.key x) (.separator ka kb)).ret = .lt)
    let nextP := if lt then l else r
    let nextNd := if lt then lNd else rNd
    ∃ t c cRow stkRows1,
      seekBody.Runs s t (cmpClock12 + 43) (s.size + 1) ∧
      t.heap = stkRows1 ∪ (pg ∪ frame) ∧
      stkRows1 = stkRows.insert c cRow ∧
      cRow 0 = .ptr nd ∧ cRow 1 = stkW ∧
      c ∉ stkAddrs ∧
      stkRows1.Disjoint pg ∧ stkRows1.Disjoint frame ∧
      stkRows1.keys = (c :: stkAddrs).toFinset ∧
      t.reg (pReg 0) = .ptr nextNd ∧
      t.reg (pReg 2) = .ptr c ∧
      t.reg (pReg 14) = pageFlag nextP ∧
      ∀ j : Fin 20, j ≠ 0 → j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 14 → j ≠ 15 → j ≠ 16 →
        t.reg (pReg j) = s.reg (pReg j) := by
  dsimp only
  let c := s.heap.keys.sup Nat.succ
  have hcFresh : c ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have hcNotStk : c ∉ stkRows := fun m => hcFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr m))
  have hcNotAddrs : c ∉ stkAddrs := fun m => hcNotStk (Finmap.mem_keys.mp (hstkKeys ▸ List.mem_toFinset.mpr m))
  have hcNotPg : c ∉ pg := fun m => hcFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finmap.mem_keys.mpr m)))
  have hcNotFr : c ∉ frame := fun m => hcFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finmap.mem_keys.mpr m)))
  have hndNotStk : nd ∉ stkRows := fun m => hdisSP nd m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlk))
  have hndNeC : nd ≠ c := fun eq => hcNotPg (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlk))
  let s1 : Store PageRegs 12 := ⟨Function.update s.reg (pReg 7) (.ptr c), s.heap.insert c (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s (pReg 7)
  let cRow : Fin 12 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr nd)) 1 stkW
  let stkRows1 := stkRows.insert c cRow
  have hs1h_eq : s1.heap.insert c cRow = stkRows1 ∪ (pg ∪ frame) := by
    apply Finmap.ext_lookup; intro i
    by_cases hi : i = c
    · subst hi
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hi]; change (s.heap.insert c _).lookup i = _
      rw [Finmap.lookup_insert_of_ne _ hi, hheap]
      by_cases hm : i ∈ stkRows
      · rw [Finmap.lookup_union_left hm, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hm)),
          Finmap.lookup_insert_of_ne _ hi]
      · have hn1 : i ∉ stkRows1 := fun m => by
          rcases Finmap.mem_insert.mp m with rfl | h'
          · exact hi rfl
          · exact hm h'
        rw [Finmap.lookup_union_right hm, Finmap.lookup_union_right hn1]
  let s2 : Store PageRegs 12 :=
    ⟨((((s1.put (pReg 2) (.ptr c)).put (pReg 6) (.ptr aA)).put (pReg 7) (.ptr bA)).put (pReg 16) (.scalar 0)).reg,
      stkRows1 ∪ (pg ∪ frame)⟩
  have hs1LkNd : s1.heap.lookup nd = some ndRow := by
    change (s.heap.insert c _).lookup nd = some ndRow
    rw [Finmap.lookup_insert_of_ne _ hndNeC, hheap, Finmap.lookup_union_right hndNotStk,
      Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlk)), hlk]
  have hs1LkC : s1.heap.lookup c = some (fun _ => .nil) := Finmap.lookup_insert _
  have hev2 : (ops [.write (pReg 7) 0 (pReg 0), .write (pReg 7) 1 (pReg 2),
      .assignment (.copy (pReg 7) (pReg 2)),
      .read (pReg 0) 6 (pReg 6), .read (pReg 0) 7 (pReg 7),
      .assignment (.constant 0 (pReg 16))] : Script PageRegs 12).exec s1 = some s2 := by
    have hs1_0 : s1.reg (pReg 0) = .ptr nd := (Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 7)) ..).trans r0
    have hs1_2 : s1.reg (pReg 2) = stkW := (Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 7)) ..).trans r2
    have hs1_7 : s1.reg (pReg 7) = .ptr c := Function.update_self ..
    have hinsNd : (stkRows1 ∪ (pg ∪ frame)).lookup nd = some ndRow := by
      rw [← hs1h_eq]; exact (Finmap.lookup_insert_of_ne _ hndNeC).trans hs1LkNd
    have hw1 : (Script.atom (.write (pReg 7) 0 (pReg 0)) : Script PageRegs 12).exec s1 =
        some ⟨s1.reg, s1.heap.insert c (Function.update (fun _ => .nil) 0 (.ptr nd))⟩ := by
      simp [Script.exec, Atom.exec, hs1_7, hs1_0, hs1LkC]
    have hw2 : (Script.atom (.write (pReg 7) 1 (pReg 2)) : Script PageRegs 12).exec
        ⟨s1.reg, s1.heap.insert c (Function.update (fun _ => .nil) 0 (.ptr nd))⟩ =
        some ⟨s1.reg, stkRows1 ∪ (pg ∪ frame)⟩ := by
      have hlk1 : (s1.heap.insert c (Function.update (fun _ => .nil) 0 (.ptr nd))).lookup c =
          some (Function.update (fun _ => .nil) 0 (.ptr nd)) := Finmap.lookup_insert _
      have hinsEq : (s1.heap.insert c (Function.update (fun _ => .nil) 0 (.ptr nd))).insert c cRow =
          stkRows1 ∪ (pg ∪ frame) := by
        rw [← hs1h_eq]; apply Finmap.ext_lookup; intro i; by_cases hi : i = c
        · subst hi; simp
        · simp [Finmap.lookup_insert_of_ne _ hi]
      simp [Script.exec, Atom.exec, hs1_7, hs1_2, hlk1]
      simpa [cRow] using hinsEq
    have hwRest : (ops [.assignment (.copy (pReg 7) (pReg 2)),
        .read (pReg 0) 6 (pReg 6), .read (pReg 0) 7 (pReg 7),
        .assignment (.constant 0 (pReg 16))] : Script PageRegs 12).exec
        ⟨s1.reg, stkRows1 ∪ (pg ∪ frame)⟩ = some s2 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1_7, hs1_0, hinsNd, h6, h7,
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)), s2]
    exact exec_seq hw1 (exec_seq hw2 hwRest)
  have step2 := ((ops _).sound (pReg 17) hev2).1
  have hdisSP1 : stkRows1.Disjoint pg := fun i hi1 hi2 => by
    rcases Finmap.mem_insert.mp hi1 with rfl | h1'
    · exact hcNotPg hi2
    · exact hdisSP i h1' hi2
  have hdisSF1 : stkRows1.Disjoint frame := fun i hi1 hi2 => by
    rcases Finmap.mem_insert.mp hi1 with rfl | h1'
    · exact hcNotFr hi2
    · exact hdisSF i h1' hi2
  have hstkKeys1 : stkRows1.keys = (c :: stkAddrs).toFinset := by
    rw [finmap_keys_insert, hstkKeys, List.toFinset_cons]
  have hsubPF : ∀ i row, (pg ∪ frame).lookup i = some row → s2.heap.lookup i = some row := fun i row rd => by
    have hnotS : i ∉ stkRows1 := fun m => by
      have hm := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)
      rw [Finmap.mem_union] at hm
      rcases hm with hp | hf
      · exact hdisSP1 i m hp
      · exact hdisSF1 i m hf
    change (stkRows1 ∪ (pg ∪ frame)).lookup i = some row
    rw [Finmap.lookup_union_right hnotS, rd]
  have hpgInS2 : ∀ i row, pg.lookup i = some row → s2.heap.lookup i = some row := fun i row rd =>
    hsubPF i row (by rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd])
  have htkS2 : ∀ i row, tickets.lookup i = some row → s2.heap.lookup i = some row := fun i row rd =>
    hsubPF i row (htk i row rd)
  obtain ⟨s3, runCmp, hs3h, hs3_15, hs3keep⟩ := runCmpKS_runs 1 6 7 s2 x ka kb fb tag hfbV vx va vb
    (hx.mono hsubPF) (ha.toKeyAt12 hpgInS2 htkS2) (hb.toKeyAt12 hpgInS2 htkS2)
    (hfb.mono (by obtain ⟨r0', rd0', _⟩ := hfb; rw [rd0', hsubPF _ r0' rd0']))
    (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 16)),
      Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 7)),
      Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 6)),
      Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 2)), r1])
    (by simp [s2, Store.put, Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 16)),
      Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 7))])
    (by simp [s2, Store.put, Function.update_of_ne (pReg_ne (by decide : (7 : Fin 20) ≠ 16))])
    (by simp [s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 16)),
      Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 7)),
      Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 6)),
      Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 2)), r18])
  have hs3_0 : s3.reg (pReg 0) = .ptr nd :=
    (hs3keep 0 (by decide)).trans (by simp [s2, s1, Store.put,
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 16)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 7)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)), r0])
  have hs3_2 : s3.reg (pReg 2) = .ptr c :=
    (hs3keep 2 (by decide)).trans (by simp [s2, Store.put,
      Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 16)),
      Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 7)),
      Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 6))])
  have hs3_16 : s3.reg (pReg 16) = .scalar 0 := (hs3keep 16 (by decide)).trans (Function.update_self ..)
  have hs3_19 : s3.reg (pReg 19) = .nil :=
    (hs3keep 19 (by decide)).trans (by simp [s2, s1, Store.put,
      Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 16)),
      Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 7)),
      Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
      Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 2)), r19])
  have hs3LkNd : s3.heap.lookup nd = some ndRow := hs3h ▸ hpgInS2 nd ndRow hlk
  have hstkSz1 : s1.size = s.size + 1 := by
    change (s.heap.insert c (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    rw [finmap_keys_insert, Finset.card_insert_of_notMem hcFresh]
  have hs2Sz : s2.size = s.size + 1 := by
    change (stkRows1 ∪ (pg ∪ frame)).keys.card = s.heap.keys.card + 1
    rw [← hs1h_eq]; change (s1.heap.insert c cRow).keys.card = _
    have hk : (s1.heap.insert c cRow).keys = insert c s.heap.keys := by
      ext x; by_cases hx : x = c <;> simp [s1, Finmap.mem_keys, hx]
    rw [hk, Finset.card_insert_of_notMem hcFresh]
  have hs3Sz : s3.size = s.size + 1 := (congrArg (fun h : Rows 12 => h.keys.card) hs3h).trans hs2Sz
  have hcPush : (ops [.write (pReg 7) 0 (pReg 0), .write (pReg 7) 1 (pReg 2),
      .assignment (.copy (pReg 7) (pReg 2)), .read (pReg 0) 6 (pReg 6), .read (pReg 0) 7 (pReg 7),
      .assignment (.constant 0 (pReg 16))] : Script PageRegs 12).cost = 12 := by simp [ops, Script.cost]
  have hcStep : (Script.seq (.branch (.less (pReg 15) (pReg 16))
      (.atom (.read (pReg 0) 2 (pReg 0))) (.atom (.read (pReg 0) 3 (pReg 0))))
    (.seq (.atom (.read (pReg 0) 6 (pReg 6)))
      (.branch (.equal (pReg 6) (pReg 19)) (assign (.constant 1 (pReg 14))) (assign (.clear (pReg 14))))) : Script PageRegs 12).cost ≤ 12 := by
    simp [assign, Script.cost]
  have hchild6 : ∀ {cP : RecordKeys.Page α} {cNd cS}, PageTree childAddr tickets pg cP cNd cS →
      ∃ cRow', s3.heap.lookup cNd = some cRow' ∧
        (cRow' 6 = .nil ↔ match cP with | .tip _ => True | .fork .. => False) := by
    intro cP cNd cS hct
    cases hct with
    | tip cr clk _ _ _ _ _ _ c6 _ _ _ _ _ _ _ _ _ => exact ⟨cr, hs3h ▸ hpgInS2 _ cr clk, by simp [c6]⟩
    | fork cr clk _ _ _ _ _ _ c6 _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨cr, hs3h ▸ hpgInS2 _ cr clk, by simp [c6]⟩
  by_cases hlt : (RecordKeys.test (.key x) (.separator ka kb)).ret = .lt
  · obtain ⟨lRow, hlLk3, hl6⟩ := hchild6 hl
    let flagL : Word := match l with | .tip _ => .scalar 1 | .fork .. => .nil
    let s4 := ((s3.put (pReg 0) (.ptr lNd)).put (pReg 6) (lRow 6)).put (pReg 14) flagL
    have hev4 : (Script.seq (.branch (.less (pReg 15) (pReg 16))
          (.atom (.read (pReg 0) 2 (pReg 0))) (.atom (.read (pReg 0) 3 (pReg 0))))
        (.seq (.atom (.read (pReg 0) 6 (pReg 6)))
          (.branch (.equal (pReg 6) (pReg 19)) (assign (.constant 1 (pReg 14))) (assign (.clear (pReg 14))))) : Script PageRegs 12).exec s3 = some s4 := by
      have h1' : (Script.branch (.less (pReg 15) (pReg 16))
          (.atom (.read (pReg 0) 2 (pReg 0))) (.atom (.read (pReg 0) 3 (pReg 0)))).exec s3 =
          some (s3.put (pReg 0) (.ptr lNd)) := by
        simp [Script.exec, Comparison.target, hs3_15, hs3_16, (encode_lt_zero _).mpr hlt, Atom.exec, hs3_0, hs3LkNd, h2]
      have h2' : (Script.atom (.read (pReg 0) 6 (pReg 6)) : Script PageRegs 12).exec (s3.put (pReg 0) (.ptr lNd)) =
          some ((s3.put (pReg 0) (.ptr lNd)).put (pReg 6) (lRow 6)) := by
        simp [Script.exec, Atom.exec, Store.put, hlLk3]
      refine exec_seq h1' (exec_seq h2' ?_)
      cases l with
      | tip _ =>
        have h6n : lRow 6 = .nil := hl6.mpr trivial
        simp [Script.exec, Comparison.target, Store.put, h6n,
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 0)), hs3_19, assign, Atom.exec, Assignment.eval, s4, flagL]
      | fork _ _ _ _ _ _ =>
        have h6ne : lRow 6 ≠ .nil := fun e => hl6.mp e
        simp [Script.exec, Comparison.target, Store.put, h6ne,
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 0)), hs3_19, assign, Atom.exec, Assignment.eval, s4, flagL]
    have step4 := ((Script.seq _ _).sound (pReg 17) hev4).1
    have bodyRun : seekBody.Runs s s4 _ _ := Routine.seq_runs (pReg 17) (Routine.seq_runs (pReg 17) step1 step2)
      (Routine.seq_runs (pReg 17) runCmp step4)
    refine ⟨s4, c, cRow, stkRows1,
      bodyRun.mono (by rw [hcPush]; omega) (by rw [hstkSz1, hs2Sz, hs3Sz]; omega),
      hs3h, rfl, by simp [cRow], by simp [cRow], hcNotAddrs, hdisSP1, hdisSF1, hstkKeys1,
      by simp [hlt, s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6))],
      by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 0)), hs3_2],
      by cases l <;> simp [hlt, s4, Store.put, flagL, pageFlag], ?_⟩
    intro j hj0 hj2 hj6 hj7 hj14 hj15 hj16
    simp [s4, Store.put, Function.update_of_ne (pReg_ne hj14), Function.update_of_ne (pReg_ne hj6),
      Function.update_of_ne (pReg_ne hj0), hs3keep j hj15, s2, s1,
      Function.update_of_ne (pReg_ne hj16), Function.update_of_ne (pReg_ne hj7), Function.update_of_ne (pReg_ne hj2)]
  · obtain ⟨rRow, hrLk3, hr6⟩ := hchild6 hr
    let flagR : Word := match r with | .tip _ => .scalar 1 | .fork .. => .nil
    let s4 := ((s3.put (pReg 0) (.ptr rNd)).put (pReg 6) (rRow 6)).put (pReg 14) flagR
    have hev4 : (Script.seq (.branch (.less (pReg 15) (pReg 16))
          (.atom (.read (pReg 0) 2 (pReg 0))) (.atom (.read (pReg 0) 3 (pReg 0))))
        (.seq (.atom (.read (pReg 0) 6 (pReg 6)))
          (.branch (.equal (pReg 6) (pReg 19)) (assign (.constant 1 (pReg 14))) (assign (.clear (pReg 14))))) : Script PageRegs 12).exec s3 = some s4 := by
      have h1' : (Script.branch (.less (pReg 15) (pReg 16))
          (.atom (.read (pReg 0) 2 (pReg 0))) (.atom (.read (pReg 0) 3 (pReg 0)))).exec s3 =
          some (s3.put (pReg 0) (.ptr rNd)) := by
        simp [Script.exec, Comparison.target, hs3_15, hs3_16, mt (encode_lt_zero _).mp hlt, Atom.exec, hs3_0, hs3LkNd, h3]
      have h2' : (Script.atom (.read (pReg 0) 6 (pReg 6)) : Script PageRegs 12).exec (s3.put (pReg 0) (.ptr rNd)) =
          some ((s3.put (pReg 0) (.ptr rNd)).put (pReg 6) (rRow 6)) := by
        simp [Script.exec, Atom.exec, Store.put, hrLk3]
      refine exec_seq h1' (exec_seq h2' ?_)
      cases r with
      | tip _ =>
        have h6n : rRow 6 = .nil := hr6.mpr trivial
        simp [Script.exec, Comparison.target, Store.put, h6n,
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 0)), hs3_19, assign, Atom.exec, Assignment.eval, s4, flagR]
      | fork _ _ _ _ _ _ =>
        have h6ne : rRow 6 ≠ .nil := fun e => hr6.mp e
        simp [Script.exec, Comparison.target, Store.put, h6ne,
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
          Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 0)), hs3_19, assign, Atom.exec, Assignment.eval, s4, flagR]
    have step4 := ((Script.seq _ _).sound (pReg 17) hev4).1
    have bodyRun : seekBody.Runs s s4 _ _ := Routine.seq_runs (pReg 17) (Routine.seq_runs (pReg 17) step1 step2)
      (Routine.seq_runs (pReg 17) runCmp step4)
    refine ⟨s4, c, cRow, stkRows1,
      bodyRun.mono (by rw [hcPush]; omega) (by rw [hstkSz1, hs2Sz, hs3Sz]; omega),
      hs3h, rfl, by simp [cRow], by simp [cRow], hcNotAddrs, hdisSP1, hdisSF1, hstkKeys1,
      by simp [hlt, s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6))],
      by simp [s4, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 0)), hs3_2],
      by cases r <;> simp [hlt, s4, Store.put, flagR, pageFlag], ?_⟩
    intro j hj0 hj2 hj6 hj7 hj14 hj15 hj16
    simp [s4, Store.put, Function.update_of_ne (pReg_ne hj14), Function.update_of_ne (pReg_ne hj6),
      Function.update_of_ne (pReg_ne hj0), hs3keep j hj15, s2, s1,
      Function.update_of_ne (pReg_ne hj16), Function.update_of_ne (pReg_ne hj7), Function.update_of_ne (pReg_ne hj2)]

private theorem seek_path_mono {α : Type*} (x : RecordKeys.Key) (q : RecordKeys.Page α)
    (fs : List (RecordKeys.Page.Frame α)) :
    fs.length ≤ (RecordKeys.Page.seek x q fs).ret.1.path.length := by
  induction q generalizing fs with
  | tip _ => simp [RecordKeys.Page.seek]
  | fork _ _ a b pl pr ipl ipr =>
    simp only [RecordKeys.Page.seek]
    split
    · exact Nat.le_trans (Nat.le_succ _) (by simpa using ipl (.left pr :: fs))
    · exact Nat.le_trans (Nat.le_succ _) (by simpa using ipr (.right pl :: fs))

private theorem repeatWhile_step_abstract {test : Comparison PageRegs} {reg : Fin PageRegs}
    {body : Routine PageRegs 12} {s t u : Store PageRegs 12}
    {kt pt ku pu : ℕ} (go : test.target s = some true) (first : body.Runs s t kt pt)
    (rest : (Routine.repeatWhile test reg body).Runs t u ku pu) :
    (Routine.repeatWhile test reg body).Runs s u (kt + 2 + ku)
      (max (max s.size pt) (max t.size pu)) := by
  exact Routine.while_step go first rest

private structure SeekLoopClaim {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    {topNd : ℕ} {topSet : Finset ℕ}
    (x : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (body : Routine PageRegs 12) (curP : RecordKeys.Page α) : Type where
  run : ∀ (curNd : ℕ) (curSet : Finset ℕ)
      (stkRows : Rows 12) (stkW : Word) (stkAddrs : List ℕ) (frames : List (RecordKeys.Page.Frame α))
      (_vp : pageValidKeys tag curP)
      (s : Store PageRegs 12),
      s.heap = stkRows ∪ (pg ∪ frame) →
      stkRows.Disjoint pg → stkRows.Disjoint frame → pg.Disjoint frame →
      stkRows.keys = stkAddrs.toFinset →
      (∀ i r, tickets.lookup i = some r → (pg ∪ frame).lookup i = some r) →
      PageTree childAddr tickets pg curP curNd curSet →
      SeekStack childAddr tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet →
      ∀ {uX uFb : ℕ},
      KeyAt12 (pg ∪ frame) uX x → PointAt12 (pg ∪ frame) uFb fb →
      s.reg (pReg 0) = .ptr curNd → s.reg (pReg 1) = .ptr uX →
      s.reg (pReg 2) = stkW →
      s.reg (pReg 14) = pageFlag curP →
      s.reg (pReg 18) = .ptr uFb → s.reg (pReg 19) = .nil →
      let z := RecordKeys.Page.seek x curP frames
      ∃ t stkRows' stkAddrs' tipNd tipSet,
        (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) body).Runs s t
          ((cmpClock12 + 45) * z.ret.2) (s.size + (z.ret.1.path.length - frames.length)) ∧
        t.heap = stkRows' ∪ (pg ∪ frame) ∧
        stkRows'.Disjoint pg ∧ stkRows'.Disjoint frame ∧
        stkRows'.keys = stkAddrs'.toFinset ∧
        t.reg (pReg 0) = .ptr tipNd ∧
        t.reg (pReg 2) = Arena.front stkAddrs' .nil ∧
        PageTree childAddr tickets pg (.tip z.ret.1.entry) tipNd tipSet ∧
        SeekStack childAddr tickets pg stkRows' tipNd tipSet (.tip z.ret.1.entry)
          (t.reg (pReg 2)) stkAddrs' z.ret.1.path topNd topSet ∧
        ∀ j : Fin 20, j ≠ 0 → j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 14 → j ≠ 15 → j ≠ 16 →
          t.reg (pReg j) = s.reg (pReg j)

private noncomputable def seekLoop_fork {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    {topNd : ℕ} {topSet : Finset ℕ}
    (x : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (body : Routine PageRegs 12) (hbody : body = seekBody)
    {loP hiP ka kb : RecordKeys.Key} {l r : RecordKeys.Page α}
    (il : SeekLoopClaim (childAddr := childAddr) (tickets := tickets) (pg := pg) (frame := frame)
      (topNd := topNd) (topSet := topSet) x fb tag body l)
    (ir : SeekLoopClaim (childAddr := childAddr) (tickets := tickets) (pg := pg) (frame := frame)
      (topNd := topNd) (topSet := topSet) x fb tag body r) :
    SeekLoopClaim (childAddr := childAddr) (tickets := tickets) (pg := pg) (frame := frame)
      (topNd := topNd) (topSet := topSet) x fb tag body (.fork loP hiP ka kb l r) := by
      refine ⟨?_⟩
      intro curNd curSet stkRows stkW stkAddrs frames vp s hheap hdisSP hdisSF hdisPF hstkKeys htk ht hstk uX uFb hx hfb r0 r1 r2 r14 r18 r19
      cases ht with
      | @fork _ _ _ _ _ _ _ lNd rNd loA hiA aA bA lSet rSet ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
          hlo hhi ha hb hl hr hdisLR hc5 hdisTop =>
        obtain ⟨_, _, va, vb, vpl, vpr⟩ := vp
        have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
          simp [Comparison.target, r14, pageFlag, r19]
        obtain ⟨s4, c, cRow, stkRows1, seekBodyRun, hs4h, hstk1Eq, hc0, hc1, hcNotAddrs, hdisSP1, hdisSF1,
            hstkKeys1, hs4_0, hs4_2, hs4_14, hs4keep⟩ :=
          seekBody_step x fb tag hfbV vx va vb s hheap hdisSP hdisSF hstkKeys htk hlk h2 h3 h6 h7 ha hb hl hr
            hx hfb r0 r1 r2 r18 r19
        have bodyRun : body.Runs s s4 (cmpClock12 + 43) (s.size + 1) := by
          simpa only [hbody] using seekBodyRun
        have hstkMono : SeekStack childAddr tickets pg stkRows1 curNd ({curNd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet))
            (.fork loP hiP ka kb l r) stkW stkAddrs frames topNd topSet :=
          hstk.mono_stk (fun a ha' => by rw [hstk1Eq]; exact Finmap.lookup_insert_of_ne _ (fun eq => hcNotAddrs (eq ▸ ha')))
        have hcellLk : stkRows1.lookup c = some cRow := by rw [hstk1Eq]; exact Finmap.lookup_insert _
        have hs4Sz : s4.size ≤ s.size + 1 := bodyRun.output_size
        have hr1' : s4.reg (pReg 1) = .ptr uX :=
          (hs4keep 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r1
        have hr18' : s4.reg (pReg 18) = .ptr uFb :=
          (hs4keep 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r18
        have hr19' : s4.reg (pReg 19) = .nil :=
          (hs4keep 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r19
        by_cases hlt : (RecordKeys.test (.key x) (.separator ka kb)).ret = .lt
        ·
          simp only [hlt, ↓reduceIte] at hs4_0 hs4_14
          have hstkL : SeekStack childAddr tickets pg stkRows1 lNd lSet l (.ptr c) (c :: stkAddrs) (.left r :: frames) topNd topSet :=
            .cons_left ndRow cRow hcellLk hc0 hc1 hcNotAddrs
              hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hr hdisLR hc5 hdisTop hstkMono
          obtain ⟨t, stkRows', stkAddrs', tipNd, tipSet, runRest, hth, hd1, hd2, hks', ht0, ht2, htt, hsts, htkeep⟩ :=
            il.run lNd lSet stkRows1 (.ptr c) (c :: stkAddrs) (.left r :: frames) vpl s4 hs4h hdisSP1 hdisSF1 hdisPF hstkKeys1 htk hl hstkL
              hx hfb hs4_0 hr1' hs4_2 hs4_14 hr18' hr19'
          have hlenL := seek_path_mono x l (.left r :: frames)
          have hseek1 : (RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.1 =
              (RecordKeys.Page.seek x l (.left r :: frames)).ret.1 := by simp [RecordKeys.Page.seek, hlt]
          have hseek2 : (RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.2 =
              (RecordKeys.Page.seek x l (.left r :: frames)).ret.2 + 2 := by simp [RecordKeys.Page.seek, hlt]
          have hclk : (cmpClock12 + 43) + 2 + (cmpClock12 + 45) * (RecordKeys.Page.seek x l (.left r :: frames)).ret.2 ≤
              (cmpClock12 + 45) * (RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.2 := by
            rw [hseek2, Nat.mul_add]; omega
          have hpk : max (max s.size (s.size + 1))
              (max s4.size (s4.size + ((RecordKeys.Page.seek x l (.left r :: frames)).ret.1.path.length - (.left r :: frames).length))) ≤
              s.size + ((RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.1.path.length - frames.length) := by
            rw [hseek1]; simp only [List.length_cons] at hlenL ⊢; clear * - hs4Sz hlenL; omega
          refine ⟨t, stkRows', stkAddrs', tipNd, tipSet,
            (repeatWhile_step_abstract hgo bodyRun runRest).mono hclk hpk,
            hth, hd1, hd2, hks', ht0, ht2, (by simpa only [hseek1] using htt),
            (by simpa only [hseek1] using hsts),
            fun j hj0 hj2 hj6 hj7 hj14 hj15 hj16 =>
              (htkeep j hj0 hj2 hj6 hj7 hj14 hj15 hj16).trans (hs4keep j hj0 hj2 hj6 hj7 hj14 hj15 hj16)⟩
        ·
          simp only [hlt, ↓reduceIte] at hs4_0 hs4_14
          have hstkR : SeekStack childAddr tickets pg stkRows1 rNd rSet r (.ptr c) (c :: stkAddrs) (.right l :: frames) topNd topSet :=
            .cons_right ndRow cRow hcellLk hc0 hc1 hcNotAddrs
              hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hdisLR hc5 hdisTop hstkMono
          obtain ⟨t, stkRows', stkAddrs', tipNd, tipSet, runRest, hth, hd1, hd2, hks', ht0, ht2, htt, hsts, htkeep⟩ :=
            ir.run rNd rSet stkRows1 (.ptr c) (c :: stkAddrs) (.right l :: frames) vpr s4 hs4h hdisSP1 hdisSF1 hdisPF hstkKeys1 htk hr hstkR
              hx hfb hs4_0 hr1' hs4_2 hs4_14 hr18' hr19'
          have hlenR := seek_path_mono x r (.right l :: frames)
          have hseek1 : (RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.1 =
              (RecordKeys.Page.seek x r (.right l :: frames)).ret.1 := by simp [RecordKeys.Page.seek, hlt]
          have hseek2 : (RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.2 =
              (RecordKeys.Page.seek x r (.right l :: frames)).ret.2 + 2 := by simp [RecordKeys.Page.seek, hlt]
          have hclk : (cmpClock12 + 43) + 2 + (cmpClock12 + 45) * (RecordKeys.Page.seek x r (.right l :: frames)).ret.2 ≤
              (cmpClock12 + 45) * (RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.2 := by
            rw [hseek2, Nat.mul_add]; omega
          have hpk : max (max s.size (s.size + 1))
              (max s4.size (s4.size + ((RecordKeys.Page.seek x r (.right l :: frames)).ret.1.path.length - (.right l :: frames).length))) ≤
              s.size + ((RecordKeys.Page.seek x (.fork loP hiP ka kb l r) frames).ret.1.path.length - frames.length) := by
            rw [hseek1]; simp only [List.length_cons] at hlenR ⊢; clear * - hs4Sz hlenR; omega
          refine ⟨t, stkRows', stkAddrs', tipNd, tipSet,
            (repeatWhile_step_abstract hgo bodyRun runRest).mono hclk hpk,
            hth, hd1, hd2, hks', ht0, ht2, (by simpa only [hseek1] using htt),
            (by simpa only [hseek1] using hsts),
            fun j hj0 hj2 hj6 hj7 hj14 hj15 hj16 =>
              (htkeep j hj0 hj2 hj6 hj7 hj14 hj15 hj16).trans (hs4keep j hj0 hj2 hj6 hj7 hj14 hj15 hj16)⟩

private noncomputable def seekLoop_tip {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    {topNd : ℕ} {topSet : Finset ℕ}
    (x : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (body : Routine PageRegs 12) (e : RecordKeys.Item α) :
    SeekLoopClaim (childAddr := childAddr) (tickets := tickets) (pg := pg) (frame := frame)
      (topNd := topNd) (topSet := topSet) x fb tag body (.tip e) := by
  refine ⟨?_⟩
  intro curNd curSet stkRows stkW stkAddrs frames _vp s hheap hdisSP hdisSF _ hstkKeys _ ht hstk _ _ _ _ r0 _ r2 r14 _ r19
  have hstop : (Comparison.equal (pReg 14) (pReg 19)).target s = some false := by
    simp [Comparison.target, r14, pageFlag, r19]
  have hmeta := hstk.meta_
  have hclkTip : 1 ≤ (cmpClock12 + 45) * (RecordKeys.Page.seek x (.tip e) frames).ret.2 := by
    have h1 : (RecordKeys.Page.seek x (.tip e) frames).ret.2 = 1 := rfl
    rw [h1, Nat.mul_one]
    omega
  refine ⟨s, stkRows, stkAddrs, curNd, curSet,
    (Routine.while_done (reg := pReg 17) hstop).mono hclkTip (Nat.le_add_right ..),
    hheap, hdisSP, hdisSF, hstkKeys, r0, r2.trans hmeta.2.2.1, ht, r2.symm ▸ hstk,
    fun _ _ _ _ _ _ _ _ => rfl⟩

private noncomputable def seekLoop_runs {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    (x : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (body : Routine PageRegs 12) (hbody : body = seekBody)
    {topNd : ℕ} {topSet : Finset ℕ}
    (curP : RecordKeys.Page α) :
    SeekLoopClaim (childAddr := childAddr) (tickets := tickets) (pg := pg) (frame := frame)
      (topNd := topNd) (topSet := topSet) x fb tag body curP := by
  induction curP with
  | tip e =>
    exact seekLoop_tip x fb tag body e
  | fork loP hiP ka kb l r il ir =>
    exact seekLoop_fork x fb tag hfbV vx body hbody il ir

theorem seekPage12_runs {α : Type*} {childAddr : α → ℕ} {tickets pg frame : Rows 12}
    (x : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (p : RecordKeys.Page α) (root : ℕ) (S : Finset ℕ) (vp : pageValidKeys tag p)
    (s : Store PageRegs 12) (hheap : s.heap = pg ∪ frame) (hdisPF : pg.Disjoint frame)
    (htk : ∀ i r, tickets.lookup i = some r → (pg ∪ frame).lookup i = some r)
    (ht : PageTree childAddr tickets pg p root S)
    {uX uFb : ℕ}
    (hx : KeyAt12 (pg ∪ frame) uX x) (hfb : PointAt12 (pg ∪ frame) uFb fb)
    (r0 : s.reg (pReg 0) = .ptr root) (r1 : s.reg (pReg 1) = .ptr uX)
    (r18 : s.reg (pReg 18) = .ptr uFb) (r19 : s.reg (pReg 19) = .nil) :
    let z := RecordKeys.Page.seek x p []
    ∃ t stkRows stkAddrs tipNd tipSet,
      seekPage12.Runs s t ((cmpClock12 + 60) * z.ret.2) (s.size + z.ret.1.path.length) ∧
      t.heap = stkRows ∪ (pg ∪ frame) ∧
      stkRows.Disjoint pg ∧ stkRows.Disjoint frame ∧
      stkRows.keys = stkAddrs.toFinset ∧
      t.reg (pReg 0) = .ptr tipNd ∧
      t.reg (pReg 2) = Arena.front stkAddrs .nil ∧
      t.reg (pReg 3) = .ptr (childAddr z.ret.1.entry.data) ∧
      PageTree childAddr tickets pg (.tip z.ret.1.entry) tipNd tipSet ∧
      SeekStack childAddr tickets pg stkRows tipNd tipSet (.tip z.ret.1.entry)
        (t.reg (pReg 2)) stkAddrs z.ret.1.path root S ∧
      ∀ j : Fin 20, j ≠ 0 → j ≠ 2 → j ≠ 3 → j ≠ 6 → j ≠ 7 → j ≠ 14 → j ≠ 15 → j ≠ 16 →
        t.reg (pReg j) = s.reg (pReg j) := by
  have hrootRow : ∃ rRow, s.heap.lookup root = some rRow ∧
      (rRow 6 = .nil ↔ match p with | .tip _ => True | .fork .. => False) := by
    cases ht with
    | tip rRow rlk _ _ _ _ _ _ r6 _ _ _ _ _ _ _ _ _ =>
      exact ⟨rRow, by rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rlk)), rlk], by simp [r6]⟩
    | fork rRow rlk _ _ _ _ _ _ r6 _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨rRow, by rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rlk)), rlk], by simp [r6]⟩
  obtain ⟨rRow, hrLk, hr6⟩ := hrootRow
  let flag0 : Word := pageFlag p
  let s1 := ((s.put (pReg 2) .nil).put (pReg 6) (rRow 6)).put (pReg 14) flag0
  have hev1 : seekInit.exec s = some s1 := by
    have hpre : (ops [.assignment (.clear (pReg 2)), .read (pReg 0) 6 (pReg 6)] : Script PageRegs 12).exec s =
        some ((s.put (pReg 2) .nil).put (pReg 6) (rRow 6)) := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)), r0, hrLk]
    refine exec_seq hpre ?_
    cases p with
    | tip _ =>
      have h6n : rRow 6 = .nil := hr6.mpr trivial
      simp [Script.exec, Comparison.target, Store.put, h6n,
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 2)), r19, assign, Atom.exec, Assignment.eval, s1, flag0, pageFlag]
    | fork _ _ _ _ _ _ =>
      have h6ne : rRow 6 ≠ .nil := fun e => hr6.mp e
      simp [Script.exec, Comparison.target, Store.put, h6ne,
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 2)), r19, assign, Atom.exec, Assignment.eval, s1, flag0, pageFlag]
  have step1 := (seekInit.sound (pReg 17) hev1).1
  have hs1h : s1.heap = ∅ ∪ (pg ∪ frame) := by simp [s1, Store.put, hheap]
  obtain ⟨s2, stkRows, stkAddrs, tipNd, tipSet, runL, hs2h, hd1, hd2, hks, hs2_0, hs2_2, htt, hsts, hs2keep⟩ :=
    (seekLoop_runs x fb tag hfbV vx seekBody rfl p).run root S ∅ .nil [] [] vp s1 hs1h
      (by intro a ha; cases ha) (by intro a ha; cases ha) hdisPF (by simp) htk ht .nil hx hfb
      (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)), r0])
      (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (1 : Fin 20) ≠ 2)), r1])
      (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 6))])
      (Function.update_self ..)
      (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (18 : Fin 20) ≠ 2)), r18])
      (by simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 14)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 2)), r19])
  have ⟨tRow, tLk, t2⟩ : ∃ tRow, pg.lookup tipNd = some tRow ∧
      tRow 2 = .ptr (childAddr (RecordKeys.Page.seek x p []).ret.1.entry.data) := by
    cases htt with
    | tip tRow tLk _ _ h2 _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨tRow, tLk, h2⟩
  have hs2LkTip : s2.heap.lookup tipNd = some tRow := by
    have hnotS : tipNd ∉ stkRows := fun m => hd1 tipNd m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some tLk))
    rw [hs2h, Finmap.lookup_union_right hnotS,
      Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some tLk)), tLk]
  let t := s2.put (pReg 3) (.ptr (childAddr (RecordKeys.Page.seek x p []).ret.1.entry.data))
  have hev3 : (Script.atom (.read (pReg 0) 2 (pReg 3)) : Script PageRegs 12).exec s2 = some t := by
    simp [Script.exec, Atom.exec, hs2_0, hs2LkTip, t2, t]
  have step3 := ((Script.atom (.read (pReg 0) 2 (pReg 3))).sound (pReg 17) hev3).1
  have whole := Routine.seq_runs (pReg 17) step1 (Routine.seq_runs (pReg 17) runL step3)
  have hc1 : seekInit.cost ≤ 8 := by simp [seekInit, ops, assign, Script.cost]
  have hpos : 1 ≤ (RecordKeys.Page.seek x p []).ret.2 := by
    cases p with
    | tip _ => simp [RecordKeys.Page.seek]
    | fork _ _ _ _ _ _ => simp [RecordKeys.Page.seek]
  have hs2Sz : s2.size ≤ s.size + (RecordKeys.Page.seek x p []).ret.1.path.length := by
    have := runL.output_size; simpa [s1, Store.size, Store.put] using this
  refine ⟨t, stkRows, stkAddrs, tipNd, tipSet,
    whole.mono (by change seekInit.cost + 1 + ((cmpClock12 + 45) * _ + 1 + 1) ≤ _; nlinarith)
      (by simp only [s1, Store.size, Store.put, List.length_nil, Nat.sub_zero] at hs2Sz ⊢; omega),
    hs2h, hd1, hd2, hks,
    (Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 3)) ..).trans hs2_0,
    (Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 3)) ..).trans hs2_2,
    Function.update_self .., htt,
    (by
      have : t.reg (pReg 2) = s2.reg (pReg 2) := Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 3)) ..
      rw [this]; exact hsts), ?_⟩
  intro j hj0 hj2 hj3 hj6 hj7 hj14 hj15 hj16
  refine (Function.update_of_ne (pReg_ne hj3) ..).trans ((hs2keep j hj0 hj2 hj6 hj7 hj14 hj15 hj16).trans ?_)
  simp [s1, Store.put, Function.update_of_ne (pReg_ne hj14), Function.update_of_ne (pReg_ne hj6),
    Function.update_of_ne (pReg_ne hj2)]

/-! #### `closeInPlace12`: In-Place `RecordKeys.Page.close` with Hardware `.release` -/

/-- Inputs:
- `pReg 0 = .ptr tipNd`
- `pReg 2 = stkW` (`SeekStack` cells in `stkRows`, disjoint from `pg ∪ frame`)
- `pReg 3 = .ptr newChild` (`childAddr e'.data`)
- `pReg 4 = .ptr newLoKey` (`KeyAt12 (pg ∪ frame)`)
- `pReg 5 = .ptr newHiKey` (`KeyAt12 (pg ∪ frame)`)
- `pReg 19 = .nil`
Mutates `tipNd` and every ancestor fork in place, freeing every cell of `stkRows`! -/
def closeTipScript : Script PageRegs 12 :=
  .seq (ops [.write (pReg 0) 2 (pReg 3), .read (pReg 0) 4 (pReg 6), .read (pReg 0) 5 (pReg 7)])
    (.seq (overwriteKey12 (pReg 4) (pReg 6) (pReg 15))
      (.seq (overwriteKey12 (pReg 5) (pReg 7) (pReg 15))
        (.branch (.equal (pReg 2) (pReg 19))
          (assign (.constant 1 (pReg 14)))
          (assign (.clear (pReg 14))))))

def closeForkBody : Routine PageRegs 12 :=
  let pop : Script PageRegs 12 := ops [.read (pReg 2) 0 (pReg 0), .read (pReg 2) 1 (pReg 3)]
  let update : Script PageRegs 12 :=
    .seq (ops [
        .assignment (.copy (pReg 3) (pReg 2)),
        .read (pReg 0) 2 (pReg 4), -- lNd
        .read (pReg 0) 3 (pReg 5), -- rNd
        .read (pReg 4) 4 (pReg 6), -- l.lo
        .read (pReg 0) 4 (pReg 7)]) -- nd.lo
      (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
        (.seq (ops [.read (pReg 5) 5 (pReg 6), .read (pReg 0) 5 (pReg 7)]) -- r.hi → nd.hi
          (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
            (.seq (ops [.read (pReg 4) 5 (pReg 6), .read (pReg 0) 6 (pReg 7)]) -- l.hi → nd.a
              (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
                (.seq (ops [.read (pReg 5) 4 (pReg 6), .read (pReg 0) 7 (pReg 7)]) -- r.lo → nd.b
                  (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
                    (.seq (ops [.read (pReg 0) 6 (pReg 6), .read (pReg 0) 7 (pReg 7)])
                      (.seq (sepCode12 (pReg 6) (pReg 7) (pReg 8) (pReg 9) (pReg 10) (pReg 11) (pReg 12) (pReg 13))
                        (.seq (ops [.write (pReg 0) 0 (pReg 8), .write (pReg 0) 1 (pReg 9)])
                          (.branch (.equal (pReg 2) (pReg 19))
                            (assign (.constant 1 (pReg 14)))
                            (assign (.clear (pReg 14))))))))))))))
  .seq (pReg 17) (pop.code (pReg 17))
    (.seq (pReg 17) (Barrier.freeReg (pReg 2)) (update.code (pReg 17)))

def closeInPlace12 : Routine PageRegs 12 :=
  .seq (pReg 17) (closeTipScript.code (pReg 17))
    (.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) closeForkBody)

/-- Overwriting a `KeyOwned12` row `dst ∈ pg` from any `KeyOwned12` row `src ∈ pg` (`src ≠ dst`). -/
private theorem overwriteKey12_pg {tickets pg frame : Rows 12} {src dst : ℕ} {k : RecordKeys.Key}
    {sRow dRow : Fin 12 → Word}
    (hdis : pg.Disjoint frame)
    (hsrcPg : pg.lookup src = some sRow) (hdstPg : pg.lookup dst = some dRow)
    (hkSrc : KeyOwned12 tickets pg src k)
    (hd3 : dRow 3 = .nil) (hd6 : dRow 6 = .nil) (hd7 : dRow 7 = .nil)
    (hd8 : dRow 8 = .nil) (hd9 : dRow 9 = .nil) (hd11 : dRow 11 = .nil)
    (hne : src ≠ dst)
    {R : ℕ} {rSrc rDst rTmp : Fin R} (hs : rSrc ≠ rTmp) (hd : rDst ≠ rTmp)
    (s : Store R 12) (hheap : s.heap = pg ∪ frame)
    (hregS : s.reg rSrc = .ptr src) (hregD : s.reg rDst = .ptr dst) :
    let pg' := pg.insert dst (copiedKeyRow sRow dRow)
    (overwriteKey12 rSrc rDst rTmp).exec s =
      some ⟨Function.update s.reg rTmp (sRow 5), pg' ∪ frame⟩ ∧
    pg'.keys = pg.keys ∧ pg'.Disjoint frame ∧
    KeyOwned12 tickets pg' dst k ∧
    (∀ i, i ≠ dst → pg'.lookup i = pg.lookup i) ∧
    (∀ i r, pg.lookup i = some r → ∃ r', pg'.lookup i = some r' ∧ r' 10 = r 10) := by
  dsimp only
  have hlkS : s.heap.lookup src = some sRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hsrcPg)), hsrcPg]
  have hlkD : s.heap.lookup dst = some dRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hdstPg)), hdstPg]
  have hev := overwriteKey12_exec hs hd s hregS hregD hlkS hlkD hne
  have hinsU : s.heap.insert dst (copiedKeyRow sRow dRow) = pg.insert dst (copiedKeyRow sRow dRow) ∪ frame := by
    rw [hheap]; apply Finmap.ext_lookup; intro i
    by_cases hi : i = dst
    · subst hi
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hi]
      by_cases hm : i ∈ pg
      · rw [Finmap.lookup_union_left hm, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hm)), Finmap.lookup_insert_of_ne _ hi]
      · rw [Finmap.lookup_union_right hm, Finmap.lookup_union_right (by simp [hi, hm])]
  have hkeys : (pg.insert dst (copiedKeyRow sRow dRow)).keys = pg.keys := by
    rw [finmap_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hdstPg)]
  have hdis' : (pg.insert dst (copiedKeyRow sRow dRow)).Disjoint frame := fun i h1 h2 =>
    hdis i (Finmap.mem_keys.mp (hkeys ▸ Finmap.mem_keys.mpr h1)) h2
  refine ⟨hinsU ▸ hev, hkeys, hdis',
    copiedKeyRow_keyOwned hsrcPg hkSrc hd3 hd6 hd7 hd8 hd9 hd11,
    fun i hi => Finmap.lookup_insert_of_ne _ hi, ?_⟩
  intro i r rd
  by_cases hi : i = dst
  · subst hi
    have : r = dRow := Option.some.inj (rd.symm.trans hdstPg); subst this
    exact ⟨copiedKeyRow sRow r, Finmap.lookup_insert _, copiedKeyRow_10 sRow r⟩
  · exact ⟨r, (Finmap.lookup_insert_of_ne _ hi).trans rd, rfl⟩

private theorem overwriteKey12_ext {tickets pg frame : Rows 12} {src dst : ℕ} {k : RecordKeys.Key}
    {sRow dRow : Fin 12 → Word}
    (hdis : pg.Disjoint frame)
    (hsrcFr : frame.lookup src = some sRow) (hdstPg : pg.lookup dst = some dRow)
    (hkSrc : KeyOwned12 tickets frame src k)
    (hd3 : dRow 3 = .nil) (hd6 : dRow 6 = .nil) (hd7 : dRow 7 = .nil)
    (hd8 : dRow 8 = .nil) (hd9 : dRow 9 = .nil) (hd11 : dRow 11 = .nil)
    {R : ℕ} {rSrc rDst rTmp : Fin R} (hs : rSrc ≠ rTmp) (hd : rDst ≠ rTmp)
    (s : Store R 12) (hheap : s.heap = pg ∪ frame)
    (hregS : s.reg rSrc = .ptr src) (hregD : s.reg rDst = .ptr dst) :
    let pg' := pg.insert dst (copiedKeyRow sRow dRow)
    (overwriteKey12 rSrc rDst rTmp).exec s =
      some ⟨Function.update s.reg rTmp (sRow 5), pg' ∪ frame⟩ ∧
    pg'.keys = pg.keys ∧ pg'.Disjoint frame ∧
    KeyOwned12 tickets pg' dst k ∧
    (∀ i, i ≠ dst → pg'.lookup i = pg.lookup i) ∧
    (∀ i r, pg.lookup i = some r → ∃ r', pg'.lookup i = some r' ∧ r' 10 = r 10) := by
  dsimp only
  have hsrcNotPg : src ∉ pg := fun m => hdis src m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hsrcFr))
  have hne : src ≠ dst := fun eq => hsrcNotPg (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hdstPg))
  have hlkS : s.heap.lookup src = some sRow := by
    rw [hheap, Finmap.lookup_union_right hsrcNotPg, hsrcFr]
  have hlkD : s.heap.lookup dst = some dRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hdstPg)), hdstPg]
  have hev := overwriteKey12_exec hs hd s hregS hregD hlkS hlkD hne
  have hinsU : s.heap.insert dst (copiedKeyRow sRow dRow) = pg.insert dst (copiedKeyRow sRow dRow) ∪ frame := by
    rw [hheap]; apply Finmap.ext_lookup; intro i
    by_cases hi : i = dst
    · subst hi
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hi]
      by_cases hm : i ∈ pg
      · rw [Finmap.lookup_union_left hm, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hm)), Finmap.lookup_insert_of_ne _ hi]
      · rw [Finmap.lookup_union_right hm, Finmap.lookup_union_right (by simp [hi, hm])]
  have hkeys : (pg.insert dst (copiedKeyRow sRow dRow)).keys = pg.keys := by
    rw [finmap_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hdstPg)]
  have hdis' : (pg.insert dst (copiedKeyRow sRow dRow)).Disjoint frame := fun i h1 h2 =>
    hdis i (Finmap.mem_keys.mp (hkeys ▸ Finmap.mem_keys.mpr h1)) h2
  have hko : KeyOwned12 tickets (pg.insert dst (copiedKeyRow sRow dRow)) dst k := by
    obtain ⟨r0, rd0, h0, _, h4, h5, _, _, _, _, _, hrest⟩ := hkSrc
    have : sRow = r0 := Option.some.inj (hsrcFr.symm.trans rd0); subst this
    refine ⟨copiedKeyRow sRow dRow, Finmap.lookup_insert _, by simp [copiedKeyRow, h0],
      by simp [copiedKeyRow, hd3], by simp [copiedKeyRow, h4], by simp [copiedKeyRow, h5],
      by simp [copiedKeyRow, hd6], by simp [copiedKeyRow, hd7], by simp [copiedKeyRow, hd8],
      by simp [copiedKeyRow, hd9], by simp [copiedKeyRow, hd11], ?_⟩
    cases k with
    | zero | bottom | top => simp [copiedKeyRow, hrest.1, hrest.2]
    | crossing x y _ =>
      obtain ⟨pa, pb, r1, r2, hpa, hpb⟩ := hrest
      exact ⟨pa, pb, by simp [copiedKeyRow, r1], by simp [copiedKeyRow, r2], hpa, hpb⟩
  refine ⟨hinsU ▸ hev, hkeys, hdis', hko, fun i hi => Finmap.lookup_insert_of_ne _ hi, ?_⟩
  intro i r rd
  by_cases hi : i = dst
  · subst hi
    have : r = dRow := Option.some.inj (rd.symm.trans hdstPg); subst this
    exact ⟨copiedKeyRow sRow r, Finmap.lookup_insert _, copiedKeyRow_10 sRow r⟩
  · exact ⟨r, (Finmap.lookup_insert_of_ne _ hi).trans rd, rfl⟩

private theorem card5_distinct {a b c d e : ℕ} (h : ({a, b, c, d, e} : Finset ℕ).card = 5) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have hle4 : ∀ x y z w : ℕ, ({x, y, z, w} : Finset ℕ).card ≤ 4 := fun x y z w =>
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
      (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))))
  have hab : a ≠ b := fun eq => by subst eq; have hc : ({a, c, d, e} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp : ({a, c, d, e} : Finset ℕ) = {a, a, c, d, e})).trans h; have := hle4 a c d e; omega
  have hac : a ≠ c := fun eq => by subst eq; have hc : ({a, b, d, e} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp; tauto : ({a, b, d, e} : Finset ℕ) = {a, b, a, d, e})).trans h; have := hle4 a b d e; omega
  have had : a ≠ d := fun eq => by subst eq; have hc : ({a, b, c, e} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp; tauto : ({a, b, c, e} : Finset ℕ) = {a, b, c, a, e})).trans h; have := hle4 a b c e; omega
  have hae : a ≠ e := fun eq => by subst eq; have hc : ({a, b, c, d} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp; tauto : ({a, b, c, d} : Finset ℕ) = {a, b, c, d, a})).trans h; have := hle4 a b c d; omega
  have hbc : b ≠ c := fun eq => by subst eq; have hc : ({a, b, d, e} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp : ({a, b, d, e} : Finset ℕ) = {a, b, b, d, e})).trans h; have := hle4 a b d e; omega
  have hbd : b ≠ d := fun eq => by subst eq; have hc : ({a, b, c, e} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp; tauto : ({a, b, c, e} : Finset ℕ) = {a, b, c, b, e})).trans h; have := hle4 a b c e; omega
  have hbe : b ≠ e := fun eq => by subst eq; have hc : ({a, b, c, d} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp; tauto : ({a, b, c, d} : Finset ℕ) = {a, b, c, d, b})).trans h; have := hle4 a b c d; omega
  have hcd : c ≠ d := fun eq => by subst eq; have hc : ({a, b, c, e} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp : ({a, b, c, e} : Finset ℕ) = {a, b, c, c, e})).trans h; have := hle4 a b c e; omega
  have hce : c ≠ e := fun eq => by subst eq; have hc : ({a, b, c, d} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp; tauto : ({a, b, c, d} : Finset ℕ) = {a, b, c, d, c})).trans h; have := hle4 a b c d; omega
  have hde : d ≠ e := fun eq => by subst eq; have hc : ({a, b, c, d} : Finset ℕ).card = 5 := (congrArg Finset.card (by ext x; simp : ({a, b, c, d} : Finset ℕ) = {a, b, c, d, d})).trans h; have := hle4 a b c d; omega
  exact ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩

private theorem closeForkBody_step {α : Type*} {childAddr : α → ℕ} {tickets pg stkRows frame : Rows 12}
    {lNd rNd nd : ℕ} {lSet rSet : Finset ℕ} {l r : RecordKeys.Page α}
    {lo hi a b : RecordKeys.Key} {loA hiA aA bA cell : ℕ} {tailW : Word} {tailAddrs : List ℕ}
    (ndRow cellRow : Fin 12 → Word)
    (s : Store PageRegs 12) (hheap : s.heap = stkRows ∪ (pg ∪ frame))
    (hdisSP : stkRows.Disjoint pg) (hdisSF : stkRows.Disjoint frame) (hdisPF : pg.Disjoint frame)
    (hstkKeys : stkRows.keys = (cell :: tailAddrs).toFinset)
    (htk : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (hcell : stkRows.lookup cell = some cellRow) (hc0 : cellRow 0 = .ptr nd) (hc1 : cellRow 1 = tailW)
    (hcNot : cell ∉ tailAddrs) (_htailFront : tailW = Arena.front tailAddrs .nil)
    (hlk : pg.lookup nd = some ndRow)
    (h2 : ndRow 2 = .ptr lNd) (h3 : ndRow 3 = .ptr rNd)
    (h4 : ndRow 4 = .ptr loA) (h5 : ndRow 5 = .ptr hiA)
    (h6 : ndRow 6 = .ptr aA) (h7 : ndRow 7 = .ptr bA)
    (h8 : ndRow 8 = .nil) (h9 : ndRow 9 = .nil) (h11 : ndRow 11 = .nil)
    (hlo : KeyOwned12 tickets pg loA lo) (hhi : KeyOwned12 tickets pg hiA hi)
    (ha : KeyOwned12 tickets pg aA a) (hb : KeyOwned12 tickets pg bA b)
    (hl : PageTree childAddr tickets pg l lNd lSet)
    (hr : PageTree childAddr tickets pg r rNd rSet)
    (hdisLR : Disjoint lSet rSet)
    (hcard5 : ({nd, loA, hiA, aA, bA} : Finset ℕ).card = 5)
    (hdisTop : Disjoint ({nd, loA, hiA, aA, bA} : Finset ℕ) (lSet ∪ rSet))
    (r2 : s.reg (pReg 2) = .ptr cell) (r19 : s.reg (pReg 19) = .nil) :
    let topS : Finset ℕ := {nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet)
    ∃ t pg',
      closeForkBody.Runs s t 200 s.size ∧
      t.heap = (stkRows.erase cell) ∪ (pg' ∪ frame) ∧
      (stkRows.erase cell).Disjoint pg' ∧ (stkRows.erase cell).Disjoint frame ∧ pg'.Disjoint frame ∧
      (stkRows.erase cell).keys = tailAddrs.toFinset ∧
      pg'.keys = pg.keys ∧
      (∀ x, x ∉ ({nd, loA, hiA, aA, bA} : Finset ℕ) → pg'.lookup x = pg.lookup x) ∧
      (∀ i row, pg.lookup i = some row → ∃ row', pg'.lookup i = some row' ∧ row' 10 = row 10) ∧
      PageTree childAddr tickets pg' (RecordKeys.Page.link l r) nd topS ∧
      t.reg (pReg 2) = tailW ∧
      t.reg (pReg 14) = (if tailW = .nil then .scalar 1 else .nil) ∧
      t.reg (pReg 19) = .nil := by
  dsimp only
  obtain ⟨hndLo, hndHi, hndA, hndB, hloHi, hloA, hloB, hhiA, hhiB, haB⟩ := card5_distinct hcard5
  have hmemTop : ∀ x ∈ ({nd, loA, hiA, aA, bA} : Finset ℕ), x ∉ lSet ∧ x ∉ rSet := fun x hx =>
    ⟨fun hm => Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_left _ hm),
     fun hm => Finset.disjoint_left.mp hdisTop hx (Finset.mem_union_right _ hm)⟩
  -- Step 1: pop cell
  have hlkCell : s.heap.lookup cell = some cellRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hcell)), hcell]
  let s1 := (s.put (pReg 0) (.ptr nd)).put (pReg 3) tailW
  have hev1 : (ops [.read (pReg 2) 0 (pReg 0), .read (pReg 2) 1 (pReg 3)] : Script PageRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Store.put, r2, hlkCell, hc0, hc1,
      Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 0)), s1]
  have step1 := ((ops [.read (pReg 2) 0 (pReg 0), .read (pReg 2) 1 (pReg 3)]).sound (pReg 17) hev1).1
  -- Step 2: free cell
  let stk1 := stkRows.erase cell
  have hcLive1 : cell ∈ s1.heap := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkCell)
  have hs1_2 : s1.reg (pReg 2) = .ptr cell := by
    simp [s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 3)),
      Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 0)), r2]
  let s2 : Store PageRegs 12 := ⟨s1.reg, s1.heap.erase cell⟩
  have step2 : (Barrier.freeReg (pReg 2)).Runs s1 s2 1 s1.size := Barrier.freeReg_runs s1 (pReg 2) hs1_2 hcLive1
  have hstk1Keys : stk1.keys = tailAddrs.toFinset := by
    rw [Finmap.keys_erase, hstkKeys, List.toFinset_cons, Finset.erase_insert (by simpa [List.mem_toFinset] using hcNot)]
  have hdisS1P : stk1.Disjoint pg := fun i h1 h2 => hdisSP i (Finmap.mem_erase.mp h1).2 h2
  have hdisS1F : stk1.Disjoint frame := fun i h1 h2 => hdisSF i (Finmap.mem_erase.mp h1).2 h2
  have hdisP_S1F : pg.Disjoint (stk1 ∪ frame) := fun i h1 h2 => by
    rw [Finmap.mem_union] at h2
    rcases h2 with hS | hF
    · exact hdisS1P i hS h1
    · exact hdisPF i h1 hF
  have hs2h : s2.heap = pg ∪ (stk1 ∪ frame) := by
    change s.heap.erase cell = _
    rw [hheap]; apply Finmap.ext_lookup; intro i
    by_cases hi : i = cell
    · subst i
      have hncP : cell ∉ pg := fun m => hdisSP cell (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hcell)) m
      have hncS1 : cell ∉ stk1 := fun m => (Finmap.mem_erase.mp m).1 rfl
      have hncF : cell ∉ frame := fun m => hdisSF cell (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hcell)) m
      rw [Finmap.lookup_erase, Finmap.lookup_union_right hncP, Finmap.lookup_union_right hncS1,
        Finmap.lookup_eq_none.mpr hncF]
    · rw [Finmap.lookup_erase_ne hi]
      by_cases hS : i ∈ stkRows
      · have hS1 : i ∈ stk1 := Finmap.mem_erase.mpr ⟨hi, hS⟩
        have hnP : i ∉ pg := fun m => hdisSP i hS m
        rw [Finmap.lookup_union_left hS, Finmap.lookup_union_right hnP, Finmap.lookup_union_left hS1,
          Finmap.lookup_erase_ne hi]
      · have hnS1 : i ∉ stk1 := fun m => hS (Finmap.mem_erase.mp m).2
        rw [Finmap.lookup_union_right hS]
        by_cases hP : i ∈ pg
        · rw [Finmap.lookup_union_left hP, Finmap.lookup_union_left hP]
        · rw [Finmap.lookup_union_right hP, Finmap.lookup_union_right hP, Finmap.lookup_union_right hnS1]
  -- Step 3: overwrite loA, hiA, aA, bA and nd[0..1]
  obtain ⟨lRow, lLoA, lHiA, hlLk, hl4, hl5, hlLoIn, hlHiIn, hlLoK, hlHiK⟩ := hl.extrema
  obtain ⟨rRow, rLoA, rHiA, hrLk, hr4, hr5, hrLoIn, hrHiIn, hrLoK, hrHiK⟩ := hr.extrema
  obtain ⟨rowLo, rdLo, _, dLo3, _, _, dLo6, dLo7, dLo8, dLo9, dLo11, _⟩ := hlo
  obtain ⟨rowHi, rdHi, _, dHi3, _, _, dHi6, dHi7, dHi8, dHi9, dHi11, _⟩ := hhi
  obtain ⟨rowA, rdA, _, dA3, _, _, dA6, dA7, dA8, dA9, dA11, _⟩ := ha
  obtain ⟨rowB, rdB, _, dB3, _, _, dB6, dB7, dB8, dB9, dB11, _⟩ := hb
  have ⟨sLoRow, rdSLo, _⟩ := hlLoK
  have ⟨sHiRow, rdSHi, _⟩ := hrHiK
  have ⟨sARow, rdSA, _⟩ := hlHiK
  have ⟨sBRow, rdSB, _⟩ := hrLoK
  have hlk2Nd : s2.heap.lookup nd = some ndRow := by
    rw [hs2h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlk)), hlk]
  have hlk2L : s2.heap.lookup lNd = some lRow := by
    rw [hs2h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlLk)), hlLk]
  let u1 := ((((s2.put (pReg 2) tailW).put (pReg 4) (.ptr lNd)).put (pReg 5) (.ptr rNd)).put
    (pReg 6) (.ptr lLoA)).put (pReg 7) (.ptr loA)
  have hu1 : (ops [.assignment (.copy (pReg 3) (pReg 2)), .read (pReg 0) 2 (pReg 4),
      .read (pReg 0) 3 (pReg 5), .read (pReg 4) 4 (pReg 6), .read (pReg 0) 4 (pReg 7)] : Script PageRegs 12).exec s2 = some u1 := by
    have hs2_0 : s2.reg (pReg 0) = .ptr nd := (Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 3)) ..).trans (Function.update_self ..)
    have hs2_3 : s2.reg (pReg 3) = tailW := Function.update_self ..
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_3, hs2_0, hlk2Nd, hlk2L, h2, h3, h4, hl4,
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 4)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 5)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)),
      Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 5)), u1]
  -- 3a: overwrite loA ← lLoA
  have hne1 : lLoA ≠ loA := fun eq => (hmemTop loA (by simp)).1 (eq ▸ hlLoIn)
  obtain ⟨hevO1, hk1, hd1, hko1, hout1, h10_1⟩ :=
    overwriteKey12_pg hdisP_S1F rdSLo rdLo hlLoK dLo3 dLo6 dLo7 dLo8 dLo9 dLo11 hne1
      (pReg_ne (by decide : (6 : Fin 20) ≠ 15)) (pReg_ne (by decide : (7 : Fin 20) ≠ 15))
      u1 hs2h (by simp [u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 7))])
      (Function.update_self ..)
  let pg1 := pg.insert loA (copiedKeyRow sLoRow rowLo)
  let u2 : Store PageRegs 12 := ⟨Function.update u1.reg (pReg 15) (sLoRow 5), pg1 ∪ (stk1 ∪ frame)⟩
  -- 3b: read r.hi → nd.hi and overwrite hiA ← rHiA
  have hlkPg1R : pg1.lookup rNd = some rRow := (hout1 rNd (fun eq => (hmemTop loA (by simp)).2 (eq ▸ hr.root_mem))).trans hrLk
  have hlkPg1Nd : pg1.lookup nd = some ndRow := (hout1 nd hndLo).trans hlk
  have hlkPg1Hi : pg1.lookup hiA = some rowHi := (hout1 hiA hloHi.symm).trans rdHi
  have hlkPg1SHi : pg1.lookup rHiA = some sHiRow := (hout1 rHiA (fun eq => (hmemTop loA (by simp)).2 (eq ▸ hrHiIn))).trans rdSHi
  have hrHiK1 : KeyOwned12 tickets pg1 rHiA r.high := hrHiK.mono (hout1 rHiA (fun eq => (hmemTop loA (by simp)).2 (eq ▸ hrHiIn)))
  let u3 := (u2.put (pReg 6) (.ptr rHiA)).put (pReg 7) (.ptr hiA)
  have hu3 : (ops [.read (pReg 5) 5 (pReg 6), .read (pReg 0) 5 (pReg 7)] : Script PageRegs 12).exec u2 = some u3 := by
    have hu2_5 : u2.reg (pReg 5) = .ptr rNd := by
      simp [u2, u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 6))]
    have hu2_0 : u2.reg (pReg 0) = .ptr nd := by
      simp [u2, u1, s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 5)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 4)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 3))]
    have hlkR : u2.heap.lookup rNd = some rRow := by
      change (pg1 ∪ (stk1 ∪ frame)).lookup rNd = some rRow
      rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkPg1R)), hlkPg1R]
    have hlkN : u2.heap.lookup nd = some ndRow := by
      change (pg1 ∪ (stk1 ∪ frame)).lookup nd = some ndRow
      rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkPg1Nd)), hlkPg1Nd]
    simp [ops, Script.exec, Atom.exec, Store.put, hu2_5, hu2_0, hlkR, hlkN, hr5, h5,
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)), u3]
  have hne2 : rHiA ≠ hiA := fun eq => (hmemTop hiA (by simp)).2 (eq ▸ hrHiIn)
  obtain ⟨hevO2, hk2, hd2, hko2, hout2, h10_2⟩ :=
    overwriteKey12_pg hd1 hlkPg1SHi hlkPg1Hi hrHiK1 dHi3 dHi6 dHi7 dHi8 dHi9 dHi11 hne2
      (pReg_ne (by decide : (6 : Fin 20) ≠ 15)) (pReg_ne (by decide : (7 : Fin 20) ≠ 15))
      u3 rfl (by simp [u3, Store.put, Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 7))])
      (Function.update_self ..)
  let pg2 := pg1.insert hiA (copiedKeyRow sHiRow rowHi)
  let u4 : Store PageRegs 12 := ⟨Function.update u3.reg (pReg 15) (sHiRow 5), pg2 ∪ (stk1 ∪ frame)⟩
  -- 3c: read l.hi → nd.a and overwrite aA ← lHiA
  have hout2All : ∀ x, x ≠ loA → x ≠ hiA → pg2.lookup x = pg.lookup x := fun x hx1 hx2 =>
    (hout2 x hx2).trans (hout1 x hx1)
  have hlkPg2L : pg2.lookup lNd = some lRow :=
    (hout2All lNd (fun e => (hmemTop loA (by simp)).1 (e ▸ hl.root_mem))
      (fun e => (hmemTop hiA (by simp)).1 (e ▸ hl.root_mem))).trans hlLk
  have hlkPg2Nd : pg2.lookup nd = some ndRow := (hout2All nd hndLo hndHi).trans hlk
  have hlkPg2A : pg2.lookup aA = some rowA := (hout2All aA hloA.symm hhiA.symm).trans rdA
  have hlkPg2SA : pg2.lookup lHiA = some sARow :=
    (hout2All lHiA (fun e => (hmemTop loA (by simp)).1 (e ▸ hlHiIn))
      (fun e => (hmemTop hiA (by simp)).1 (e ▸ hlHiIn))).trans rdSA
  have hlHiK2 : KeyOwned12 tickets pg2 lHiA l.high :=
    hlHiK.mono (hout2All lHiA (fun e => (hmemTop loA (by simp)).1 (e ▸ hlHiIn))
      (fun e => (hmemTop hiA (by simp)).1 (e ▸ hlHiIn)))
  let u5 := (u4.put (pReg 6) (.ptr lHiA)).put (pReg 7) (.ptr aA)
  have hu5 : (ops [.read (pReg 4) 5 (pReg 6), .read (pReg 0) 6 (pReg 7)] : Script PageRegs 12).exec u4 = some u5 := by
    have hu4_4 : u4.reg (pReg 4) = .ptr lNd := by
      simp [u4, u3, u2, u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 5))]
    have hu4_0 : u4.reg (pReg 0) = .ptr nd := by
      simp [u4, u3, u2, u1, s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 5)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 4)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 3))]
    have hlkL : u4.heap.lookup lNd = some lRow := by
      change (pg2 ∪ (stk1 ∪ frame)).lookup lNd = some lRow
      rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkPg2L)), hlkPg2L]
    have hlkN : u4.heap.lookup nd = some ndRow := by
      change (pg2 ∪ (stk1 ∪ frame)).lookup nd = some ndRow
      rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkPg2Nd)), hlkPg2Nd]
    simp [ops, Script.exec, Atom.exec, Store.put, hu4_4, hu4_0, hlkL, hlkN, hl5, h6,
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)), u5]
  have hne3 : lHiA ≠ aA := fun eq => (hmemTop aA (by simp)).1 (eq ▸ hlHiIn)
  obtain ⟨hevO3, hk3, hd3, hko3, hout3, h10_3⟩ :=
    overwriteKey12_pg hd2 hlkPg2SA hlkPg2A hlHiK2 dA3 dA6 dA7 dA8 dA9 dA11 hne3
      (pReg_ne (by decide : (6 : Fin 20) ≠ 15)) (pReg_ne (by decide : (7 : Fin 20) ≠ 15))
      u5 rfl (by simp [u5, Store.put, Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 7))])
      (Function.update_self ..)
  let pg3 := pg2.insert aA (copiedKeyRow sARow rowA)
  let u6 : Store PageRegs 12 := ⟨Function.update u5.reg (pReg 15) (sARow 5), pg3 ∪ (stk1 ∪ frame)⟩
  -- 3d: read r.lo → nd.b and overwrite bA ← rLoA
  have hout3All : ∀ x, x ≠ loA → x ≠ hiA → x ≠ aA → pg3.lookup x = pg.lookup x := fun x h1' h2' h3' =>
    (hout3 x h3').trans (hout2All x h1' h2')
  have hlkPg3R : pg3.lookup rNd = some rRow :=
    (hout3All rNd (fun e => (hmemTop loA (by simp)).2 (e ▸ hr.root_mem))
      (fun e => (hmemTop hiA (by simp)).2 (e ▸ hr.root_mem))
      (fun e => (hmemTop aA (by simp)).2 (e ▸ hr.root_mem))).trans hrLk
  have hlkPg3Nd : pg3.lookup nd = some ndRow := (hout3All nd hndLo hndHi hndA).trans hlk
  have hlkPg3B : pg3.lookup bA = some rowB := (hout3All bA hloB.symm hhiB.symm haB.symm).trans rdB
  have hlkPg3SB : pg3.lookup rLoA = some sBRow :=
    (hout3All rLoA (fun e => (hmemTop loA (by simp)).2 (e ▸ hrLoIn))
      (fun e => (hmemTop hiA (by simp)).2 (e ▸ hrLoIn))
      (fun e => (hmemTop aA (by simp)).2 (e ▸ hrLoIn))).trans rdSB
  have hrLoK3 : KeyOwned12 tickets pg3 rLoA r.low :=
    hrLoK.mono (hout3All rLoA (fun e => (hmemTop loA (by simp)).2 (e ▸ hrLoIn))
      (fun e => (hmemTop hiA (by simp)).2 (e ▸ hrLoIn))
      (fun e => (hmemTop aA (by simp)).2 (e ▸ hrLoIn)))
  let u7 := (u6.put (pReg 6) (.ptr rLoA)).put (pReg 7) (.ptr bA)
  have hu7 : (ops [.read (pReg 5) 4 (pReg 6), .read (pReg 0) 7 (pReg 7)] : Script PageRegs 12).exec u6 = some u7 := by
    have hu6_5 : u6.reg (pReg 5) = .ptr rNd := by
      simp [u6, u5, u4, u3, u2, u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 6))]
    have hu6_0 : u6.reg (pReg 0) = .ptr nd := by
      simp [u6, u5, u4, u3, u2, u1, s2, s1, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 5)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 4)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 3))]
    have hlkR : u6.heap.lookup rNd = some rRow := by
      change (pg3 ∪ (stk1 ∪ frame)).lookup rNd = some rRow
      rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkPg3R)), hlkPg3R]
    have hlkN : u6.heap.lookup nd = some ndRow := by
      change (pg3 ∪ (stk1 ∪ frame)).lookup nd = some ndRow
      rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkPg3Nd)), hlkPg3Nd]
    simp [ops, Script.exec, Atom.exec, Store.put, hu6_5, hu6_0, hlkR, hlkN, hr4, h7,
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)), u7]
  have hne4 : rLoA ≠ bA := fun eq => (hmemTop bA (by simp)).2 (eq ▸ hrLoIn)
  obtain ⟨hevO4, hk4, hd4, hko4, hout4, h10_4⟩ :=
    overwriteKey12_pg hd3 hlkPg3SB hlkPg3B hrLoK3 dB3 dB6 dB7 dB8 dB9 dB11 hne4
      (pReg_ne (by decide : (6 : Fin 20) ≠ 15)) (pReg_ne (by decide : (7 : Fin 20) ≠ 15))
      u7 rfl (by simp [u7, Store.put, Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 7))])
      (Function.update_self ..)
  let pg4 := pg3.insert bA (copiedKeyRow sBRow rowB)
  let u8 : Store PageRegs 12 := ⟨Function.update u7.reg (pReg 15) (sBRow 5), pg4 ∪ (stk1 ∪ frame)⟩
  -- 3e: read nd.a, nd.b, run sepCode12, write nd[0], nd[1], set loop flag!
  have hout4All : ∀ x, x ≠ loA → x ≠ hiA → x ≠ aA → x ≠ bA → pg4.lookup x = pg.lookup x := fun x h1' h2' h3' h4' =>
    (hout4 x h4').trans (hout3All x h1' h2' h3')
  have hlkPg4Nd : pg4.lookup nd = some ndRow := (hout4All nd hndLo hndHi hndA hndB).trans hlk
  have hko3_4 : KeyOwned12 tickets pg4 aA l.high := hko3.mono (hout4 aA haB)
  let u9 := (u8.put (pReg 6) (.ptr aA)).put (pReg 7) (.ptr bA)
  have hu8_0 : u8.reg (pReg 0) = .ptr nd := by
    simp [u8, u7, u6, u5, u4, u3, u2, u1, s2, s1, Store.put,
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 15)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 7)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 5)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 4)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 2)),
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 3))]
  have hlkU8Nd : u8.heap.lookup nd = some ndRow := by
    change (pg4 ∪ (stk1 ∪ frame)).lookup nd = some ndRow
    rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkPg4Nd)), hlkPg4Nd]
  have hu9 : (ops [.read (pReg 0) 6 (pReg 6), .read (pReg 0) 7 (pReg 7)] : Script PageRegs 12).exec u8 = some u9 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hu8_0, hlkU8Nd, h6, h7,
      Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)), u9]
  have hpg4InU9 : ∀ i r, pg4.lookup i = some r → u9.heap.lookup i = some r := fun i r rd => by
    change (pg4 ∪ (stk1 ∪ frame)).lookup i = some r
    rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd]
  have htkInU9 : ∀ i r, tickets.lookup i = some r → u9.heap.lookup i = some r := fun i r rd => by
    have hfr := htk i r rd
    have hnP : i ∉ pg4 := fun m => hd4 i m (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hfr))))
    have hnS : i ∉ stk1 := fun m => hdisS1F i m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hfr))
    change (pg4 ∪ (stk1 ∪ frame)).lookup i = some r
    rw [Finmap.lookup_union_right hnP, Finmap.lookup_union_right hnS, hfr]
  have hdistSep : ([pReg 6, pReg 7, pReg 8, pReg 9, pReg 10, pReg 11, pReg 12, pReg 13] : List (Fin PageRegs)).Nodup := by
    simp [pReg_ne]
  obtain ⟨u10, hevSep, hu10h, hu10_8, hu10_9, hu10keep⟩ :=
    sepCode12_exec hdistSep u9 (hko3_4.toKeyAt12 hpg4InU9 htkInU9) (hko4.toKeyAt12 hpg4InU9 htkInU9)
      (by simp [u9, Store.put, Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 7))])
      (Function.update_self ..)
  let cut := QueryPageMachine.separator l.high r.low
  let ndRow' := Function.update (Function.update ndRow 0 (.scalar cut.num)) 1 (.scalar cut.den)
  let pg' := pg4.insert nd ndRow'
  have hinsU' : u10.heap.insert nd ndRow' = pg' ∪ (stk1 ∪ frame) := by
    rw [hu10h]; change (pg4 ∪ (stk1 ∪ frame)).insert nd ndRow' = _
    apply Finmap.ext_lookup; intro i
    by_cases hi : i = nd
    · subst hi
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hi]
      by_cases hm : i ∈ pg4
      · rw [Finmap.lookup_union_left hm, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hm)), Finmap.lookup_insert_of_ne _ hi]
      · have hn' : i ∉ pg' := fun m => by
          rcases Finmap.mem_insert.mp m with rfl | h'
          · exact hi rfl
          · exact hm h'
        rw [Finmap.lookup_union_right hm, Finmap.lookup_union_right hn']
  have hu10_0 : u10.reg (pReg 0) = .ptr nd :=
    (hu10keep (pReg 0) (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
      (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))).trans
      (by simp [u9, Store.put, Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)), hu8_0])
  have hu10_2 : u10.reg (pReg 2) = tailW :=
    (hu10keep (pReg 2) (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
      (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))).trans
      (by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, Store.put,
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 5)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 4))])
  have hu10_19 : u10.reg (pReg 19) = .nil :=
    (hu10keep (pReg 19) (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))
      (pReg_ne (by decide)) (pReg_ne (by decide)) (pReg_ne (by decide))).trans
      (by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, s2, s1, Store.put,
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 5)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 4)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 2)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 3)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 0)), r19])
  let u11 : Store PageRegs 12 := ⟨u10.reg, pg' ∪ (stk1 ∪ frame)⟩
  have hu11 : (ops [.write (pReg 0) 0 (pReg 8), .write (pReg 0) 1 (pReg 9)] : Script PageRegs 12).exec u10 = some u11 := by
    have hlk10 : u10.heap.lookup nd = some ndRow := hu10h ▸ hlkU8Nd
    have hins1 : (u10.heap.insert nd (Function.update ndRow 0 (.scalar cut.num))).lookup nd =
        some (Function.update ndRow 0 (.scalar cut.num)) := Finmap.lookup_insert _
    have hins2 : (u10.heap.insert nd (Function.update ndRow 0 (.scalar cut.num))).insert nd ndRow' =
        u10.heap.insert nd ndRow' := by
      apply Finmap.ext_lookup; intro i; by_cases hi : i = nd
      · subst hi; simp
      · simp [Finmap.lookup_insert_of_ne _ hi]
    simp [ops, Script.exec, Atom.exec, hu10_0, hu10_8, hu10_9, hlk10, hins1, hinsU', u11, ndRow', cut]
  let t : Store PageRegs 12 := u11.put (pReg 14) (if tailW = .nil then .scalar 1 else .nil)
  have htFlag : (Script.branch (.equal (pReg 2) (pReg 19)) (assign (.constant 1 (pReg 14)))
      (assign (.clear (pReg 14)))).exec u11 = some t := by
    by_cases hw : tailW = .nil <;>
      simp [Script.exec, Comparison.target, u11, hu10_2, hu10_19, hw, assign, Atom.exec, Assignment.eval, t]
  have hevUpd := exec_seq hu1 (exec_seq hevO1 (exec_seq hu3 (exec_seq hevO2 (exec_seq hu5
    (exec_seq hevO3 (exec_seq hu7 (exec_seq hevO4 (exec_seq hu9 (exec_seq hevSep (exec_seq hu11 htFlag))))))))))
  have step3 := (Script.sound _ (pReg 17) hevUpd).1
  have hupdCost : (Script.seq (ops [
      .assignment (.copy (pReg 3) (pReg 2)), .read (pReg 0) 2 (pReg 4),
      .read (pReg 0) 3 (pReg 5), .read (pReg 4) 4 (pReg 6), .read (pReg 0) 4 (pReg 7)])
    (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
      (.seq (ops [.read (pReg 5) 5 (pReg 6), .read (pReg 0) 5 (pReg 7)])
        (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
          (.seq (ops [.read (pReg 4) 5 (pReg 6), .read (pReg 0) 6 (pReg 7)])
            (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
              (.seq (ops [.read (pReg 5) 4 (pReg 6), .read (pReg 0) 7 (pReg 7)])
                (.seq (overwriteKey12 (pReg 6) (pReg 7) (pReg 15))
                  (.seq (ops [.read (pReg 0) 6 (pReg 6), .read (pReg 0) 7 (pReg 7)])
                    (.seq (sepCode12 (pReg 6) (pReg 7) (pReg 8) (pReg 9) (pReg 10) (pReg 11) (pReg 12) (pReg 13))
                      (.seq (ops [.write (pReg 0) 0 (pReg 8), .write (pReg 0) 1 (pReg 9)])
                        (.branch (.equal (pReg 2) (pReg 19)) (assign (.constant 1 (pReg 14))) (assign (.clear (pReg 14)))))))))))))) : Script PageRegs 12).cost ≤ 180 := by
    have hs := sepCode12_cost (pReg 6) (pReg 7) (pReg 8) (pReg 9) (pReg 10) (pReg 11) (pReg 12) (pReg 13)
    simp only [Script.cost, ops, overwriteKey12, assign] at hs ⊢; omega
  have whole := Routine.seq_runs (pReg 17) step1 (Routine.seq_runs (pReg 17) step2 step3)
  have hkeys' : pg'.keys = pg.keys := by
    rw [finmap_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hlkPg4Nd), hk4, hk3, hk2, hk1]
  have hdisP'S1F : pg'.Disjoint (stk1 ∪ frame) := fun i h1 h2 =>
    hd4 i (Finmap.mem_keys.mp (by rw [hk4, hk3, hk2, hk1, ← hkeys']; exact Finmap.mem_keys.mpr h1)) h2
  have hdisS1P' : stk1.Disjoint pg' := fun i h1 h2 => hdisP'S1F i h2 (Finmap.mem_union.mpr (.inl h1))
  have hdisP'F : pg'.Disjoint frame := fun i h1 h2 => hdisP'S1F i h1 (Finmap.mem_union.mpr (.inr h2))
  have hthEq : t.heap = stk1 ∪ (pg' ∪ frame) := by
    change pg' ∪ (stk1 ∪ frame) = _
    apply Finmap.ext_lookup; intro i
    by_cases hP : i ∈ pg'
    · have hnS : i ∉ stk1 := fun m => hdisS1P' i m hP
      rw [Finmap.lookup_union_left hP, Finmap.lookup_union_right hnS, Finmap.lookup_union_left hP]
    · rw [Finmap.lookup_union_right hP]
      by_cases hS : i ∈ stk1
      · rw [Finmap.lookup_union_left hS, Finmap.lookup_union_left hS]
      · rw [Finmap.lookup_union_right hS, Finmap.lookup_union_right hS, Finmap.lookup_union_right hP]
  have houtFinal : ∀ x, x ∉ ({nd, loA, hiA, aA, bA} : Finset ℕ) → pg'.lookup x = pg.lookup x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hxn, hxl, hxh, hxa, hxb⟩ := hx
    exact (Finmap.lookup_insert_of_ne _ hxn).trans (hout4All x hxl hxh hxa hxb)
  have h10Final : ∀ i row, pg.lookup i = some row → ∃ row', pg'.lookup i = some row' ∧ row' 10 = row 10 := by
    intro i row rd
    obtain ⟨r1, rd1, e1⟩ := h10_1 i row rd
    obtain ⟨r2, rd2, e2⟩ := h10_2 i r1 rd1
    obtain ⟨r3, rd3, e3⟩ := h10_3 i r2 rd2
    obtain ⟨r4, rd4, e4⟩ := h10_4 i r3 rd3
    by_cases hi : i = nd
    · subst hi
      have eqR : r4 = ndRow := Option.some.inj (rd4.symm.trans hlkPg4Nd)
      exact ⟨ndRow', Finmap.lookup_insert _, by simp [ndRow', ← eqR, e4, e3, e2, e1]⟩
    · exact ⟨r4, (Finmap.lookup_insert_of_ne _ hi).trans rd4, by rw [e4, e3, e2, e1]⟩
  have htree' : PageTree childAddr tickets pg' (RecordKeys.Page.link l r) nd ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ rSet)) := by
    refine .fork ndRow' (Finmap.lookup_insert _) (by simp [ndRow', cut]) (by simp [ndRow', cut])
      (by simp [ndRow', h2]) (by simp [ndRow', h3]) (by simp [ndRow', h4]) (by simp [ndRow', h5])
      (by simp [ndRow', h6]) (by simp [ndRow', h7]) (by simp [ndRow', h8]) (by simp [ndRow', h9])
      (by simp [ndRow', h11])
      (hko1.mono ((Finmap.lookup_insert_of_ne _ hndLo.symm).trans ((hout4 loA hloB).trans ((hout3 loA hloA).trans (hout2 loA hloHi)))))
      (hko2.mono ((Finmap.lookup_insert_of_ne _ hndHi.symm).trans ((hout4 hiA hhiB).trans (hout3 hiA hhiA))))
      (hko3_4.mono (Finmap.lookup_insert_of_ne _ hndA.symm))
      (hko4.mono (Finmap.lookup_insert_of_ne _ hndB.symm))
      (hl.mono (fun x hx => houtFinal x (fun hm => Finset.disjoint_left.mp hdisTop hm (Finset.mem_union_left _ hx))))
      (hr.mono (fun x hx => houtFinal x (fun hm => Finset.disjoint_left.mp hdisTop hm (Finset.mem_union_right _ hx))))
      hdisLR hcard5 hdisTop
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size := by
    change (s.heap.erase cell).keys.card ≤ s.heap.keys.card; rw [Finmap.keys_erase]; exact Finset.card_erase_le
  have hcPop : (ops [.read (pReg 2) 0 (pReg 0), .read (pReg 2) 1 (pReg 3)] : Script PageRegs 12).cost = 4 := by
    simp [ops, Script.cost]
  refine ⟨t, pg', whole.mono (by rw [hcPop]; omega) (by rw [hs1Sz]; omega),
    hthEq, hdisS1P', hdisS1F, hdisP'F, hstk1Keys, hkeys', houtFinal, h10Final, htree',
    (Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 14)) ..).trans hu10_2,
    Function.update_self ..,
    (Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 14)) ..).trans hu10_19⟩

theorem closeLoop_runs {α : Type*} {childAddr : α → ℕ} {tickets frame : Rows 12}
    {topNd : ℕ} {topSet : Finset ℕ}
    (htk : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (frames : List (RecordKeys.Page.Frame α)) :
    ∀ {pg stkRows : Rows 12} {curNd : ℕ} {curSet : Finset ℕ} {curP_old curP' : RecordKeys.Page α}
      {stkW : Word} {stkAddrs : List ℕ} (s : Store PageRegs 12),
      s.heap = stkRows ∪ (pg ∪ frame) →
      stkRows.Disjoint pg → stkRows.Disjoint frame → pg.Disjoint frame →
      stkRows.keys = stkAddrs.toFinset →
      PageTree childAddr tickets pg curP' curNd curSet →
      SeekStack childAddr tickets pg stkRows curNd curSet curP_old stkW stkAddrs frames topNd topSet →
      s.reg (pReg 2) = stkW →
      s.reg (pReg 14) = (if stkW = .nil then .scalar 1 else .nil) →
      s.reg (pReg 19) = .nil →
      ∃ t pg',
        (Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) closeForkBody).Runs s t
          (202 * frames.length + 1) s.size ∧
        t.heap = pg' ∪ frame ∧ pg'.Disjoint frame ∧
        pg'.keys = pg.keys ∧
        (∀ i row, pg.lookup i = some row → ∃ row', pg'.lookup i = some row' ∧ row' 10 = row 10) ∧
        PageTree childAddr tickets pg' (RecordKeys.Page.close frames curP').ret topNd topSet ∧
        t.reg (pReg 19) = .nil := by
  induction frames with
  | nil =>
    intro pg stkRows curNd curSet curP_old curP' stkW stkAddrs s hheap _ _ hdisPF hstkKeys hcur hstk r2 r14 r19
    cases hstk with
    | nil =>
      have hstop : (Comparison.equal (pReg 14) (pReg 19)).target s = some false := by
        simp [Comparison.target, r14, r19]
      have hstkEmpty : stkRows = ∅ := by
        apply Finmap.ext_lookup; intro i
        have : i ∉ stkRows.keys := by rw [hstkKeys]; simp
        simp [Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using this)]
      refine ⟨s, pg, (Routine.while_done (reg := pReg 17) hstop).mono (by simp) le_rfl,
        by rw [hheap, hstkEmpty]; simp, hdisPF, rfl, fun _ r rd => ⟨r, rd, rfl⟩, hcur, r19⟩
  | cons f fs ih =>
    intro pg stkRows curNd curSet curP_old curP' stkW stkAddrs s hheap hdisSP hdisSF hdisPF hstkKeys hcur hstk r2 r14 r19
    cases hstk with
    | @cons_left _ _ _ rNd rSet r nd lo hi a b loA hiA aA bA cell tailW tailAddrs _ _ _
        ndRow cellRow hcell hc0 hc1 hcNot hlk _ _ h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hr hdisLR hc5 hdisTop htail =>
      have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
        simp [Comparison.target, r14, r19]
      have hmeta := htail.meta_
      obtain ⟨s1, pg1, step1, hs1h, hdSP1, hdSF1, hdPF1, hstkK1, hpgK1, hout1, h10_1, htree1, hs1_2, hs1_14, hs1_19⟩ :=
        closeForkBody_step ndRow cellRow s hheap hdisSP hdisSF hdisPF hstkKeys htk
          hcell hc0 hc1 hcNot hmeta.2.2.1 hlk h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hcur hr
          hdisLR hc5 hdisTop r2 r19
      have htail1 : SeekStack childAddr tickets pg1 (stkRows.erase cell) nd ({nd, loA, hiA, aA, bA} ∪ (curSet ∪ rSet))
          (.fork lo hi a b curP_old r) tailW tailAddrs fs topNd topSet :=
        (htail.mono_stk (fun c hc => Finmap.lookup_erase_ne (fun (eq : c = cell) => hcNot (eq ▸ hc)))).mono_pg_outside
          (fun x hx => hout1 x (fun hm => hx (Finset.mem_union_left _ hm)))
      obtain ⟨t, pg', runRest, hth, hdPF', hpgK', h10_2, htree', ht19⟩ :=
        ih s1 hs1h hdSP1 hdSF1 hdPF1 hstkK1 htree1 htail1 hs1_2 hs1_14 hs1_19
      have hsz1 : s1.size ≤ s.size := step1.output_size
      refine ⟨t, pg', (Routine.while_step hgo step1 runRest).mono (by simp; omega) (by omega),
        hth, hdPF', hpgK'.trans hpgK1, ?_, htree', ht19⟩
      intro i row rd
      obtain ⟨r1, rd1, e1⟩ := h10_1 i row rd
      obtain ⟨r2, rd2, e2⟩ := h10_2 i r1 rd1
      exact ⟨r2, rd2, e2.trans e1⟩
    | @cons_right lNd lSet l _ _ _ nd lo hi a b loA hiA aA bA cell tailW tailAddrs _ _ _
        ndRow cellRow hcell hc0 hc1 hcNot hlk _ _ h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hdisLR hc5 hdisTop htail =>
      have hgo : (Comparison.equal (pReg 14) (pReg 19)).target s = some true := by
        simp [Comparison.target, r14, r19]
      have hmeta := htail.meta_
      obtain ⟨s1, pg1, step1, hs1h, hdSP1, hdSF1, hdPF1, hstkK1, hpgK1, hout1, h10_1, htree1, hs1_2, hs1_14, hs1_19⟩ :=
        closeForkBody_step ndRow cellRow s hheap hdisSP hdisSF hdisPF hstkKeys htk
          hcell hc0 hc1 hcNot hmeta.2.2.1 hlk h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hcur
          hdisLR hc5 hdisTop r2 r19
      have htail1 : SeekStack childAddr tickets pg1 (stkRows.erase cell) nd ({nd, loA, hiA, aA, bA} ∪ (lSet ∪ curSet))
          (.fork lo hi a b l curP_old) tailW tailAddrs fs topNd topSet :=
        (htail.mono_stk (fun c hc => Finmap.lookup_erase_ne (fun (eq : c = cell) => hcNot (eq ▸ hc)))).mono_pg_outside
          (fun x hx => hout1 x (fun hm => hx (Finset.mem_union_left _ hm)))
      obtain ⟨t, pg', runRest, hth, hdPF', hpgK', h10_2, htree', ht19⟩ :=
        ih s1 hs1h hdSP1 hdSF1 hdPF1 hstkK1 htree1 htail1 hs1_2 hs1_14 hs1_19
      have hsz1 : s1.size ≤ s.size := step1.output_size
      refine ⟨t, pg', (Routine.while_step hgo step1 runRest).mono (by simp; omega) (by omega),
        hth, hdPF', hpgK'.trans hpgK1, ?_, htree', ht19⟩
      intro i row rd
      obtain ⟨r1, rd1, e1⟩ := h10_1 i row rd
      obtain ⟨r2, rd2, e2⟩ := h10_2 i r1 rd1
      exact ⟨r2, rd2, e2.trans e1⟩

theorem spineAt_of_field10 {pg pg' : Rows 12} {xs : List ℕ}
    (hsp : Arena.SpineAt (F := 10) 10 pg xs)
    (h10 : ∀ i row, pg.lookup i = some row → ∃ row', pg'.lookup i = some row' ∧ row' 10 = row 10) :
    Arena.SpineAt (F := 10) 10 pg' xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    obtain ⟨⟨row, rd, hnext⟩, tail⟩ := hsp
    obtain ⟨row', rd', e10⟩ := h10 a row rd
    exact ⟨⟨row', rd', e10.trans hnext⟩, ih tail⟩

/-- Execute `closeInPlace12` on a `SeekStack` returned by `seekPage12`, updating the
tip to `e'` and every ancestor fork in place while freeing 100% of `stkRows`! -/
theorem closeInPlace12_runs {α : Type*} {childAddr : α → ℕ} {tickets pg stkRows frame : Rows 12}
    {tipNd topNd : ℕ} {tipSet : Finset ℕ} {eOld eNew : RecordKeys.Item α}
    {stkW arenaW : Word} {stkAddrs arenaList : List ℕ} {frames : List (RecordKeys.Page.Frame α)}
    (s : Store PageRegs 12) (hheap : s.heap = stkRows ∪ (pg ∪ frame))
    (hdisSP : stkRows.Disjoint pg) (hdisSF : stkRows.Disjoint frame) (hdisPF : pg.Disjoint frame)
    (hstkKeys : stkRows.keys = stkAddrs.toFinset)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList) (hheadAr : arenaW = Arena.front arenaList .nil)
    (htk : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (htip : PageTree childAddr tickets pg (.tip eOld) tipNd tipSet)
    (hstk : SeekStack childAddr tickets pg stkRows tipNd tipSet (.tip eOld) stkW stkAddrs frames topNd arenaList.toFinset)
    {uLo uHi : ℕ}
    (hloNew : KeyOwned12 tickets frame uLo eNew.lo) (hhiNew : KeyOwned12 tickets frame uHi eNew.hi)
    (r0 : s.reg (pReg 0) = .ptr tipNd) (r2 : s.reg (pReg 2) = stkW)
    (r3 : s.reg (pReg 3) = .ptr (childAddr eNew.data))
    (r4 : s.reg (pReg 4) = .ptr uLo) (r5 : s.reg (pReg 5) = .ptr uHi)
    (r19 : s.reg (pReg 19) = .nil) :
    ∃ t pg',
      closeInPlace12.Runs s t (202 * frames.length + 60) s.size ∧
      t.heap = pg' ∪ frame ∧ pg'.Disjoint frame ∧
      pg'.keys = pg.keys ∧
      PageAt12 childAddr tickets pg' (RecordKeys.Page.close frames (.tip eNew)).ret topNd arenaW arenaList := by
  cases htip with
  | @tip _ _ loA hiA tRow tLk t0 t1 _ t3 t4 t5 t6 t7 t8 t9 t11 tLo tHi hneLH hneTL hneTH =>
    obtain ⟨rowLo, rdLo, _, dLo3, _, _, dLo6, dLo7, dLo8, dLo9, dLo11, _⟩ := tLo
    obtain ⟨rowHi, rdHi, _, dHi3, _, _, dHi6, dHi7, dHi8, dHi9, dHi11, _⟩ := tHi
    have ⟨sLoRow, rdSLo, _⟩ := hloNew
    have ⟨sHiRow, rdSHi, _⟩ := hhiNew
    -- Re-associate `s.heap = pg ∪ (stkRows ∪ frame)` for `overwriteKey12_ext`
    have hdisP_SF : pg.Disjoint (stkRows ∪ frame) := fun i h1 h2 => by
      rw [Finmap.mem_union] at h2; rcases h2 with hS | hF
      · exact hdisSP i hS h1
      · exact hdisPF i h1 hF
    have hsHeapP : s.heap = pg ∪ (stkRows ∪ frame) := by
      rw [hheap]; apply Finmap.ext_lookup; intro i
      by_cases hP : i ∈ pg
      · have hnS : i ∉ stkRows := fun m => hdisSP i m hP
        rw [Finmap.lookup_union_right hnS, Finmap.lookup_union_left hP, Finmap.lookup_union_left hP]
      · rw [Finmap.lookup_union_right hP]
        by_cases hS : i ∈ stkRows
        · rw [Finmap.lookup_union_left hS, Finmap.lookup_union_left hS]
        · rw [Finmap.lookup_union_right hS, Finmap.lookup_union_right hS, Finmap.lookup_union_right hP]
    -- Update tipNd[2] := newChild, read loA, hiA
    let tRow' := Function.update tRow 2 (.ptr (childAddr eNew.data))
    let pg0 := pg.insert tipNd tRow'
    have hpg0Keys : pg0.keys = pg.keys := by
      rw [finmap_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some tLk)]
    have hdisP0 : pg0.Disjoint (stkRows ∪ frame) := fun i h1 h2 =>
      hdisP_SF i (Finmap.mem_keys.mp (hpg0Keys ▸ Finmap.mem_keys.mpr h1)) h2
    have hlkSTip : s.heap.lookup tipNd = some tRow := by
      rw [hsHeapP, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some tLk)), tLk]
    have hinsU0 : s.heap.insert tipNd tRow' = pg0 ∪ (stkRows ∪ frame) := by
      rw [hsHeapP]; apply Finmap.ext_lookup; intro i
      by_cases hi : i = tipNd
      · subst hi
        rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hi]
        by_cases hm : i ∈ pg
        · rw [Finmap.lookup_union_left hm, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hm)), Finmap.lookup_insert_of_ne _ hi]
        · have hn0 : i ∉ pg0 := fun m => by
            rcases Finmap.mem_insert.mp m with rfl | h'
            · exact hi rfl
            · exact hm h'
          rw [Finmap.lookup_union_right hm, Finmap.lookup_union_right hn0]
    let u1 : Store PageRegs 12 := ⟨((s.put (pReg 6) (.ptr loA)).put (pReg 7) (.ptr hiA)).reg, pg0 ∪ (stkRows ∪ frame)⟩
    have hu1 : (ops [.write (pReg 0) 2 (pReg 3), .read (pReg 0) 4 (pReg 6), .read (pReg 0) 5 (pReg 7)] : Script PageRegs 12).exec s = some u1 := by
      have hlk0 : (pg0 ∪ (stkRows ∪ frame)).lookup tipNd = some tRow' := by
        rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
      simp [ops, Script.exec, Atom.exec, Store.put, r0, r3, hlkSTip, hinsU0, hlk0, t4, t5,
        Function.update_of_ne (pReg_ne (by decide : (0 : Fin 20) ≠ 6)), u1, tRow']
    -- Overwrite loA ← uLo (uLo ∈ frame ⊆ stkRows ∪ frame)
    have hloNotS : uLo ∉ stkRows := fun m => hdisSF uLo m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdSLo))
    have hhiNotS : uHi ∉ stkRows := fun m => hdisSF uHi m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdSHi))
    have hloSF : KeyOwned12 tickets (stkRows ∪ frame) uLo eNew.lo :=
      hloNew.mono (Finmap.lookup_union_right hloNotS)
    have hhiSF : KeyOwned12 tickets (stkRows ∪ frame) uHi eNew.hi :=
      hhiNew.mono (Finmap.lookup_union_right hhiNotS)
    have hlkPg0Lo : pg0.lookup loA = some rowLo := (Finmap.lookup_insert_of_ne _ hneTL.symm).trans rdLo
    obtain ⟨hevO1, hpg1K, hdisP1, hkoLo, hout1, h10_1⟩ :=
      overwriteKey12_ext hdisP0 ((Finmap.lookup_union_right hloNotS).trans rdSLo) hlkPg0Lo hloSF
        dLo3 dLo6 dLo7 dLo8 dLo9 dLo11
        (pReg_ne (by decide : (4 : Fin 20) ≠ 15)) (pReg_ne (by decide : (6 : Fin 20) ≠ 15))
        u1 rfl
        (by simp [u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 7)),
          Function.update_of_ne (pReg_ne (by decide : (4 : Fin 20) ≠ 6)), r4])
        (by simp [u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (6 : Fin 20) ≠ 7))])
    let pg1 := pg0.insert loA (copiedKeyRow sLoRow rowLo)
    let u2 : Store PageRegs 12 := ⟨Function.update u1.reg (pReg 15) (sLoRow 5), pg1 ∪ (stkRows ∪ frame)⟩
    -- Overwrite hiA ← uHi
    have hlkPg1Hi : pg1.lookup hiA = some rowHi :=
      (hout1 hiA hneLH.symm).trans ((Finmap.lookup_insert_of_ne _ hneTH.symm).trans rdHi)
    obtain ⟨hevO2, hpg2K, hdisP2, hkoHi, hout2, h10_2⟩ :=
      overwriteKey12_ext hdisP1 ((Finmap.lookup_union_right hhiNotS).trans rdSHi) hlkPg1Hi hhiSF
        dHi3 dHi6 dHi7 dHi8 dHi9 dHi11
        (pReg_ne (by decide : (5 : Fin 20) ≠ 15)) (pReg_ne (by decide : (7 : Fin 20) ≠ 15))
        u2 rfl
        (by simp [u2, u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 15)),
          Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 7)),
          Function.update_of_ne (pReg_ne (by decide : (5 : Fin 20) ≠ 6)), r5])
        (by simp [u2, u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (7 : Fin 20) ≠ 15))])
    let pg2 := pg1.insert hiA (copiedKeyRow sHiRow rowHi)
    let u3 : Store PageRegs 12 := ⟨Function.update u2.reg (pReg 15) (sHiRow 5), pg2 ∪ (stkRows ∪ frame)⟩
    let s1 : Store PageRegs 12 := u3.put (pReg 14) (if stkW = .nil then .scalar 1 else .nil)
    have hu3_2 : u3.reg (pReg 2) = stkW := by
      simp [u3, u2, u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 6)), r2]
    have hu3_19 : u3.reg (pReg 19) = .nil := by
      simp [u3, u2, u1, Store.put, Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 15)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 7)),
        Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 6)), r19]
    have hevFlag : (Script.branch (.equal (pReg 2) (pReg 19)) (assign (.constant 1 (pReg 14)))
        (assign (.clear (pReg 14)))).exec u3 = some s1 := by
      by_cases hw : stkW = .nil <;>
        simp [Script.exec, Comparison.target, hu3_2, hu3_19, hw, assign, Atom.exec, Assignment.eval, s1]
    have hevTip : closeTipScript.exec s = some s1 :=
      exec_seq hu1 (exec_seq hevO1 (exec_seq hevO2 hevFlag))
    have step1 := (closeTipScript.sound (pReg 17) hevTip).1
    have hdisSP2 : stkRows.Disjoint pg2 := fun i h1 h2 => hdisP2 i h2 (Finmap.mem_union.mpr (.inl h1))
    have hdisP2F : pg2.Disjoint frame := fun i h1 h2 => hdisP2 i h1 (Finmap.mem_union.mpr (.inr h2))
    have hs1h : s1.heap = stkRows ∪ (pg2 ∪ frame) := by
      change pg2 ∪ (stkRows ∪ frame) = _
      apply Finmap.ext_lookup; intro i
      by_cases hP : i ∈ pg2
      · have hnS : i ∉ stkRows := fun m => hdisSP2 i m hP
        rw [Finmap.lookup_union_left hP, Finmap.lookup_union_right hnS, Finmap.lookup_union_left hP]
      · rw [Finmap.lookup_union_right hP]
        by_cases hS : i ∈ stkRows
        · rw [Finmap.lookup_union_left hS, Finmap.lookup_union_left hS]
        · rw [Finmap.lookup_union_right hS, Finmap.lookup_union_right hS, Finmap.lookup_union_right hP]
    have hpg2Keys : pg2.keys = pg.keys := hpg2K.trans (hpg1K.trans hpg0Keys)
    have houtTip : ∀ x, x ∉ ({tipNd, loA, hiA} : Finset ℕ) → pg2.lookup x = pg.lookup x := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact (hout2 x hx.2.2).trans ((hout1 x hx.2.1).trans (Finmap.lookup_insert_of_ne _ hx.1))
    have h10Tip : ∀ i row, pg.lookup i = some row → ∃ row', pg2.lookup i = some row' ∧ row' 10 = row 10 := by
      intro i row rd
      have h0' : ∃ r0, pg0.lookup i = some r0 ∧ r0 10 = row 10 := by
        by_cases hi : i = tipNd
        · subst hi; have : row = tRow := Option.some.inj (rd.symm.trans tLk); subst this
          exact ⟨tRow', Finmap.lookup_insert _, by simp [tRow']⟩
        · exact ⟨row, (Finmap.lookup_insert_of_ne _ hi).trans rd, rfl⟩
      obtain ⟨r0, rd0, e0⟩ := h0'
      obtain ⟨r1, rd1, e1⟩ := h10_1 i r0 rd0
      obtain ⟨r2, rd2, e2⟩ := h10_2 i r1 rd1
      exact ⟨r2, rd2, e2.trans (e1.trans e0)⟩
    have htipNew : PageTree childAddr tickets pg2 (.tip eNew) tipNd {tipNd, loA, hiA} :=
      .tip tRow' ((hout2 tipNd hneTH).trans ((hout1 tipNd hneTL).trans (Finmap.lookup_insert _)))
        (by simp [tRow', t0]) (by simp [tRow', t1]) (by simp [tRow']) (by simp [tRow', t3])
        (by simp [tRow', t4]) (by simp [tRow', t5]) (by simp [tRow', t6]) (by simp [tRow', t7])
        (by simp [tRow', t8]) (by simp [tRow', t9]) (by simp [tRow', t11])
        (hkoLo.mono (hout2 loA hneLH)) hkoHi hneLH hneTL hneTH
    have hstk2 : SeekStack childAddr tickets pg2 stkRows tipNd {tipNd, loA, hiA} (.tip eOld) stkW stkAddrs frames topNd arenaList.toFinset :=
      hstk.mono_pg_outside houtTip
    obtain ⟨t, pg', runL, hth, hdisP'F, hpg'Keys, h10Loop, htreeFinal, _⟩ :=
      closeLoop_runs htk frames s1 hs1h hdisSP2 hdisSF hdisP2F hstkKeys htipNew hstk2
        ((Function.update_of_ne (pReg_ne (by decide : (2 : Fin 20) ≠ 14)) ..).trans hu3_2)
        (Function.update_self ..)
        ((Function.update_of_ne (pReg_ne (by decide : (19 : Fin 20) ≠ 14)) ..).trans hu3_19)
    have whole := Routine.seq_runs (pReg 17) step1 runL
    have hcTip : closeTipScript.cost ≤ 55 := by simp [closeTipScript, ops, overwriteKey12, assign, Script.cost]
    have hs1Sz : s1.size = s.size := by
      change (pg2 ∪ (stkRows ∪ frame)).keys.card = s.heap.keys.card
      rw [hsHeapP, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union, hpg2Keys]
    refine ⟨t, pg', whole.mono (by omega) (by rw [hs1Sz]; simp), hth, hdisP'F, hpg'Keys.trans hpg2Keys,
      ⟨htreeFinal, (hpg'Keys.trans hpg2Keys).trans hpgKeys, hndAr, spineAt_of_field10 hspAr (fun i row rd => by
        obtain ⟨r1, rd1, e1⟩ := h10Tip i row rd
        obtain ⟨r2, rd2, e2⟩ := h10Loop i r1 rd1
        exact ⟨r2, rd2, e2.trans e1⟩), hheadAr⟩⟩

end DCH.Unified.Bootstrap.PolyPageOps
