module

public import DCH.Unified.PhysSecondary
public import DCH.Machine.ArenaSweep
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Fixed-size register-bank cabinet and bridge-header primitives at uniform
record width `F = 12`.

A cabinet of `B` 12-field heap records stores `8 * B` persistent words in a
singly-linked chain anchored at `a[1]` of the bridge header `a`:
- `c[0]` = next cabinet record (`.ptr c'` or `.nil`)
- `c[1..8]` = 8 spilled registers
- `c[9..11]` = `.nil`

The bridge header `a` layout is:
- `a[0]` = query root (`.nil` when empty)
- `a[1]` = cabinet chain head (`.nil` when empty / lazy)
- `a[2]` = inner epoch arena head (`.nil` when empty)
- `a[3]` = outer extent sidecar (preserved)
- `a[4]` = `.scalar history`
- `a[5]` = outer navigation arena head (preserved)
- `a[6..9]` = `.nil`
- `a[10..11]` = outer arena prev/next links (preserved) -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Cabinet
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

abbrev R (B : ℕ) := 6 + 8 * B

def rNode (B : ℕ) : Fin (R B) := ⟨0, by dsimp [R]; omega⟩
def rX (B : ℕ) : Fin (R B) := ⟨1, by dsimp [R]; omega⟩
def rY (B : ℕ) : Fin (R B) := ⟨2, by dsimp [R]; omega⟩
def rHdr (B : ℕ) : Fin (R B) := ⟨3, by dsimp [R]; omega⟩
def rCur (B : ℕ) : Fin (R B) := ⟨4, by dsimp [R]; omega⟩
def rTmp (B : ℕ) : Fin (R B) := ⟨5, by dsimp [R]; omega⟩
def rBank (B : ℕ) (k : Fin (8 * B)) : Fin (R B) := ⟨6 + k.val, by dsimp [R]; omega⟩

private theorem bank_ne_low {B : ℕ} (k : Fin (8 * B)) (j : Fin 6) :
    rBank B k ≠ ⟨j.val, by dsimp [R]; omega⟩ := by
  intro h; have := congrArg Fin.val h; simp [rBank] at this; omega

private theorem rBank_ne_rCur {B : ℕ} (k : Fin (8 * B)) : rBank B k ≠ rCur B :=
  bank_ne_low k ⟨4, by omega⟩

private theorem rBank_ne_rTmp {B : ℕ} (k : Fin (8 * B)) : rBank B k ≠ rTmp B :=
  bank_ne_low k ⟨5, by omega⟩

private theorem low_ne {B : ℕ} {i j : ℕ} (hi : i < R B) (hj : j < R B) (hne : i ≠ j) :
    (⟨i, hi⟩ : Fin (R B)) ≠ ⟨j, hj⟩ := by
  intro h; exact hne (congrArg Fin.val h)

private theorem rNode_ne_rHdr (B : ℕ) : rNode B ≠ rHdr B := low_ne _ _ (by omega)
private theorem rNode_ne_rCur (B : ℕ) : rNode B ≠ rCur B := low_ne _ _ (by omega)
private theorem rNode_ne_rTmp (B : ℕ) : rNode B ≠ rTmp B := low_ne _ _ (by omega)
private theorem rX_ne_rHdr (B : ℕ) : rX B ≠ rHdr B := low_ne _ _ (by omega)
private theorem rX_ne_rCur (B : ℕ) : rX B ≠ rCur B := low_ne _ _ (by omega)
private theorem rX_ne_rTmp (B : ℕ) : rX B ≠ rTmp B := low_ne _ _ (by omega)
private theorem rY_ne_rHdr (B : ℕ) : rY B ≠ rHdr B := low_ne _ _ (by omega)
private theorem rY_ne_rCur (B : ℕ) : rY B ≠ rCur B := low_ne _ _ (by omega)
private theorem rY_ne_rTmp (B : ℕ) : rY B ≠ rTmp B := low_ne _ _ (by omega)
private theorem rHdr_ne_rCur (B : ℕ) : rHdr B ≠ rCur B := low_ne _ _ (by omega)
private theorem rHdr_ne_rTmp (B : ℕ) : rHdr B ≠ rTmp B := low_ne _ _ (by omega)
private theorem rCur_ne_rTmp (B : ℕ) : rCur B ≠ rTmp B := low_ne _ _ (by omega)

/-- A cabinet chain of `B` records starting at `w`, occupying exact addresses
`addrs` and storing `bank : Fin (8 * B) → Word` in fields `1..8` of each row. -/
def ChainAt (h : Rows 12) : ∀ {B : ℕ}, Word → List ℕ → (Fin (8 * B) → Word) → Prop
  | 0, w, addrs, _ => w = .nil ∧ addrs = []
  | n + 1, w, addrs, bank =>
    ∃ c rest, addrs = c :: rest ∧ w = .ptr c ∧
      ∃ row, h.lookup c = some row ∧
        (∀ j : Fin 8, row ⟨j.val + 1, by omega⟩ = bank ⟨j.val, by omega⟩) ∧
        row 9 = .nil ∧ row 10 = .nil ∧ row 11 = .nil ∧
        ChainAt h (row 0) rest (fun k : Fin (8 * n) => bank ⟨8 + k.val, by omega⟩)

theorem ChainAt.length {h : Rows 12} {B : ℕ} {w : Word} {addrs : List ℕ} {bank : Fin (8 * B) → Word}
    (hc : ChainAt h w addrs bank) : addrs.length = B := by
  induction B generalizing w addrs with
  | zero => rcases hc with ⟨_, rfl⟩; rfl
  | succ n ih =>
    obtain ⟨c, rest, rfl, _, row, _, _, _, _, _, tail⟩ := hc
    simp [ih tail]

theorem ChainAt.live {h : Rows 12} {B : ℕ} {w : Word} {addrs : List ℕ} {bank : Fin (8 * B) → Word}
    (hc : ChainAt h w addrs bank) : ∀ x ∈ addrs, x ∈ h.keys := by
  induction B generalizing w addrs with
  | zero => rcases hc with ⟨_, rfl⟩; simp
  | succ n ih =>
    obtain ⟨c, rest, rfl, _, row, rd, _, _, _, _, tail⟩ := hc
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Finmap.mem_of_lookup_eq_some rd
    · exact ih tail x hrest

theorem ChainAt.mono {h h' : Rows 12} {B : ℕ} {w : Word} {addrs : List ℕ} {bank : Fin (8 * B) → Word}
    (hc : ChainAt h w addrs bank) (heq : ∀ x ∈ addrs, h'.lookup x = h.lookup x) :
    ChainAt h' w addrs bank := by
  induction B generalizing w addrs with
  | zero => rcases hc with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨c, rest, rfl, hw, row, rd, hvals, h9, h10, h11, tail⟩ := hc
    exact ⟨c, rest, rfl, hw, row, (heq c (.head _)).trans rd, hvals, h9, h10, h11,
      ih tail (fun x hx => heq x (.tail _ hx))⟩

theorem ChainAt.front_eq {h : Rows 12} {B : ℕ} {w : Word} {addrs : List ℕ} {bank : Fin (8 * B) → Word}
    (hc : ChainAt h w addrs bank) : w = Arena.front addrs .nil := by
  cases B with
  | zero => rcases hc with ⟨rfl, rfl⟩; rfl
  | succ n =>
    obtain ⟨c, rest, rfl, rfl, _⟩ := hc
    rfl

theorem ChainAt.spine0 {h : Rows 12} {B : ℕ} {w : Word} {addrs : List ℕ} {bank : Fin (8 * B) → Word}
    (hc : ChainAt h w addrs bank) : Arena.SpineAt (F := 10) 0 h addrs := by
  induction B generalizing w addrs with
  | zero => rcases hc with ⟨_, rfl⟩; trivial
  | succ n ih =>
    obtain ⟨c, rest, rfl, _, row, rd, _, _, _, _, tail⟩ := hc
    exact ⟨⟨row, rd, tail.front_eq⟩, ih tail⟩

theorem ChainAt.closed_ptrs {h : Rows 12} {B : ℕ} {w : Word} {addrs : List ℕ}
    {bank : Fin (8 * B) → Word} {S : Finset ℕ}
    (hc : ChainAt h w addrs bank) (hsub : addrs.toFinset ⊆ S)
    (hbank : ∀ k a, bank k = .ptr a → a ∈ S) :
    ∀ x ∈ addrs, ∀ row, h.lookup x = some row →
      ∀ f : Fin 10, ∀ a, row (Fin.castAdd 2 f) = .ptr a → a ∈ S := by
  induction B generalizing w addrs with
  | zero => rcases hc with ⟨_, rfl⟩; simp
  | succ n ih =>
    obtain ⟨c, rest, rfl, _, row, rd, hvals, h9, _, _, tail⟩ := hc
    intro x hx r0 rd0 f a hptr
    rcases List.mem_cons.mp hx with rfl | hrest
    · rw [rd] at rd0; obtain rfl := Option.some.inj rd0
      by_cases hf0 : f.val = 0
      · have heq : Fin.castAdd 2 f = (0 : Fin 12) := Fin.ext hf0
        rw [heq, tail.front_eq] at hptr
        cases rest with
        | nil => simp at hptr
        | cons c' rest' =>
          have eq := Word.ptr.inj hptr
          subst eq
          exact hsub (List.mem_toFinset.mpr (.tail x (.head _)))
      · by_cases hf9 : f.val = 9
        · have heq : Fin.castAdd 2 f = (9 : Fin 12) := Fin.ext hf9
          rw [heq, h9] at hptr; cases hptr
        · have hle : f.val - 1 < 8 := by omega
          have heq : Fin.castAdd 2 f = ⟨(f.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq, hvals ⟨f.val - 1, hle⟩] at hptr
          exact hbank _ _ hptr
    · exact ih tail (fun y hy => hsub (by simp [hy])) (fun k => hbank ⟨8 + k.val, by omega⟩)
        x hrest r0 rd0 f a hptr

/-! ### 1. Bridge Header Creation (`createHeader`) -/

def blankHeaderRow : Fin 12 → Word :=
  Function.update (fun _ => .nil) 4 (.scalar 0)

def attachHeader (B : ℕ) : Script (R B) 12 := ops [
  .assignment (.constant 0 (rTmp B)),
  .write (rHdr B) 4 (rTmp B),
  .write (rNode B) 1 (rHdr B),
  .write (rNode B) 2 (rHdr B)]

def createHeader (B : ℕ) : Routine (R B) 12 :=
  .seq (rTmp B) (Barrier.allocReg (rHdr B)) ((attachHeader B).code (rTmp B))

theorem createHeader_runs (B : ℕ) (s : Store (R B) 12) (frame : Rows 12)
    (r : ℕ) (rRow : Fin 12 → Word)
    (hheap : s.heap = frame) (hr : frame.lookup r = some rRow)
    (hptr : s.reg (rNode B) = .ptr r) :
    ∃ t a owned,
      (createHeader B).Runs s t 10 (frame.keys.card + 1) ∧
      t.heap = owned ∪ (frame.insert r (Function.update (Function.update rRow 1 (.ptr a)) 2 (.ptr a))) ∧
      owned.Disjoint frame ∧
      owned = (∅ : Rows 12).insert a blankHeaderRow ∧
      owned.keys = {a} ∧
      a ∉ frame.keys ∧
      t.reg (rNode B) = .ptr r ∧
      t.reg (rHdr B) = .ptr a := by
  let a := s.heap.keys.sup Nat.succ
  have fresh : a ∉ frame.keys := by
    rw [← hheap]; exact fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have hrmem : r ∈ frame.keys := Finmap.mem_of_lookup_eq_some hr
  have hne : r ≠ a := fun eq => fresh (eq ▸ hrmem)
  have step1 := Barrier.allocReg_runs s (rHdr B)
  let s1 : Store (R B) 12 := ⟨Function.update s.reg (rHdr B) (.ptr a), s.heap.insert a (fun _ => .nil)⟩
  let rRow' := Function.update (Function.update rRow 1 (.ptr a)) 2 (.ptr a)
  let hOut : Rows 12 := (frame.insert a blankHeaderRow).insert r rRow'
  let t : Store (R B) 12 := ⟨Function.update s1.reg (rTmp B) (.scalar 0), hOut⟩
  have hr1 : s1.reg (rNode B) = .ptr r := by
    change Function.update s.reg (rHdr B) (.ptr a) (rNode B) = .ptr r
    rw [Function.update_of_ne (rNode_ne_rHdr B), hptr]
  have ha1 : s1.reg (rHdr B) = .ptr a := by
    change Function.update s.reg (rHdr B) (.ptr a) (rHdr B) = .ptr a
    exact Function.update_self ..
  have hlkA : s1.heap.lookup a = some (fun _ => .nil) := Finmap.lookup_insert _
  have hlkR : s1.heap.lookup r = some rRow := by
    rw [show s1.heap = frame.insert a (fun _ => .nil) from hheap ▸ rfl,
      Finmap.lookup_insert_of_ne _ hne, hr]
  have hlkR2 : (s1.heap.insert a (Function.update (fun _ => .nil) 4 (.scalar 0))).lookup r = some rRow := by
    rw [Finmap.lookup_insert_of_ne _ hne, hlkR]
  have hev : (attachHeader B).exec s1 = some t := by
    have h1 : (Atom.assignment (.constant 0 (rTmp B)) : Atom (R B) 12).exec s1 =
        some (s1.put (rTmp B) (.scalar 0)) := rfl
    have h2 : (Atom.write (rHdr B) 4 (rTmp B) : Atom (R B) 12).exec (s1.put (rTmp B) (.scalar 0)) =
        some ⟨(s1.put (rTmp B) (.scalar 0)).reg, s1.heap.insert a blankHeaderRow⟩ := by
      simp [Atom.exec, Store.put, Function.update_of_ne (rHdr_ne_rTmp B), ha1, hlkA, blankHeaderRow]
    have h3 : (Atom.write (rNode B) 1 (rHdr B) : Atom (R B) 12).exec
        ⟨(s1.put (rTmp B) (.scalar 0)).reg, s1.heap.insert a blankHeaderRow⟩ =
        some ⟨(s1.put (rTmp B) (.scalar 0)).reg,
          (s1.heap.insert a blankHeaderRow).insert r (Function.update rRow 1 (.ptr a))⟩ := by
      simp [Atom.exec, Store.put, Function.update_of_ne (rNode_ne_rTmp B),
        Function.update_of_ne (rHdr_ne_rTmp B), hr1, ha1, blankHeaderRow, hlkR2]
    have h4 : (Atom.write (rNode B) 2 (rHdr B) : Atom (R B) 12).exec
        ⟨(s1.put (rTmp B) (.scalar 0)).reg,
          (s1.heap.insert a blankHeaderRow).insert r (Function.update rRow 1 (.ptr a))⟩ = some t := by
      simp only [Atom.exec, Store.put, Function.update_of_ne (rNode_ne_rTmp B),
        Function.update_of_ne (rHdr_ne_rTmp B), hr1, ha1, Finmap.lookup_insert,
        Option.bind_some, Pure.pure, Bind.bind]
      congr 1
      refine Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
      apply Finmap.ext_lookup; intro i
      by_cases hir : i = r
      · subst hir; simp [hOut, rRow']
      · by_cases hia : i = a
        · subst hia; simp [hOut, Finmap.lookup_insert_of_ne _ (Ne.symm hne)]
        · simp [hOut, s1, hheap, Finmap.lookup_insert_of_ne _ hir, Finmap.lookup_insert_of_ne _ hia]
    simp only [attachHeader, ops, Script.exec, h1, h2, h3, h4, Option.bind_some]
  have step2 := ((attachHeader B).sound (rTmp B) hev).1
  have whole := Routine.seq_runs (rTmp B) step1 step2
  have ssz : s.size = frame.keys.card := by unfold Store.size; rw [hheap]
  have s1sz : s1.size = frame.keys.card + 1 := by
    change (s.heap.insert a (fun _ => .nil)).keys.card = _
    have hk : (s.heap.insert a (fun _ => .nil)).keys = insert a frame.keys := by
      ext x; simp [hheap, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem fresh]
  let owned : Rows 12 := (∅ : Rows 12).insert a blankHeaderRow
  have hownKeys : owned.keys = {a} := by
    ext x; simp [owned, Finmap.mem_keys, Finmap.notMem_empty]
  have hown : owned ∪ frame.insert r rRow' = hOut := by
    apply Finmap.ext_lookup
    intro i
    by_cases hia : i = a
    · subst hia
      have hmem : a ∈ owned := Finmap.mem_insert.mpr (.inl rfl)
      rw [Finmap.lookup_union_left hmem]
      simp [owned, hOut, Finmap.lookup_insert_of_ne _ (Ne.symm hne)]
    · have hnot : i ∉ owned := by simp [owned, Finmap.mem_insert, Finmap.notMem_empty, hia]
      rw [Finmap.lookup_union_right hnot]
      by_cases hir : i = r
      · subst hir; simp [hOut]
      · simp [hOut, Finmap.lookup_insert_of_ne _ hir, Finmap.lookup_insert_of_ne _ hia]
  have hdis : owned.Disjoint frame := by
    intro i hi1 hi2
    have rfl_ : i = a := by simpa [owned, Finmap.mem_insert, Finmap.notMem_empty] using hi1
    exact fresh (rfl_ ▸ Finmap.mem_keys.mpr hi2)
  have hcost : (attachHeader B).cost = 8 := by simp [attachHeader, ops, Script.cost]
  refine ⟨t, a, owned,
    whole.mono (by rw [hcost])
      (by rw [ssz, s1sz]; exact max_le le_rfl le_rfl),
    hown.symm, hdis, rfl, hownKeys, fresh, ?_, ?_⟩
  · change Function.update s1.reg (rTmp B) (.scalar 0) (rNode B) = .ptr r
    rw [Function.update_of_ne (rNode_ne_rTmp B), hr1]
  · change Function.update s1.reg (rTmp B) (.scalar 0) (rHdr B) = .ptr a
    rw [Function.update_of_ne (rHdr_ne_rTmp B), ha1]

/-! ### 2. Unspill (Load `8 * B` Bank Registers from Cabinet Chain) -/

def readBlock (B : ℕ) (offset : ℕ) (hoff : offset + 8 ≤ 8 * B) : Script (R B) 12 :=
  ops [
    .read (rCur B) 1 (rBank B ⟨offset + 0, by omega⟩),
    .read (rCur B) 2 (rBank B ⟨offset + 1, by omega⟩),
    .read (rCur B) 3 (rBank B ⟨offset + 2, by omega⟩),
    .read (rCur B) 4 (rBank B ⟨offset + 3, by omega⟩),
    .read (rCur B) 5 (rBank B ⟨offset + 4, by omega⟩),
    .read (rCur B) 6 (rBank B ⟨offset + 5, by omega⟩),
    .read (rCur B) 7 (rBank B ⟨offset + 6, by omega⟩),
    .read (rCur B) 8 (rBank B ⟨offset + 7, by omega⟩),
    .read (rCur B) 0 (rCur B)]

def readBlocks (B : ℕ) : ∀ (rem off : ℕ), off + 8 * rem ≤ 8 * B → Script (R B) 12
  | 0, _, _ => .skip
  | rem + 1, off, h =>
    .seq (readBlock B off (by omega)) (readBlocks B rem (off + 8) (by omega))

def clearBank (B : ℕ) : Script (R B) 12 :=
  ops ((List.finRange (8 * B)).map (fun k => Atom.assignment (.clear (rBank B k))))

def unspill (B : ℕ) : Script (R B) 12 :=
  .seq (ops [.read (rNode B) 1 (rHdr B), .read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))])
    (.branch (.equal (rCur B) (rTmp B))
      (clearBank B)
      (readBlocks B B 0 (by omega)))

private theorem readBlock_exec (B off : ℕ) (hoff : off + 8 ≤ 8 * B)
    (s : Store (R B) 12) {c : ℕ} {row : Fin 12 → Word}
    (hcur : s.reg (rCur B) = .ptr c) (hlk : s.heap.lookup c = some row) :
    ∃ t, (readBlock B off hoff).exec s = some t ∧
      t.heap = s.heap ∧
      t.reg (rCur B) = row 0 ∧
      (∀ j : Fin 8, t.reg (rBank B ⟨off + j.val, by omega⟩) = row ⟨j.val + 1, by omega⟩) ∧
      (∀ r : Fin (R B), r ≠ rCur B →
        (∀ j : Fin 8, r ≠ rBank B ⟨off + j.val, by omega⟩) → t.reg r = s.reg r) := by
  have h0 : rCur B ≠ rBank B ⟨off + 0, by omega⟩ := (rBank_ne_rCur _).symm
  have h1 : rCur B ≠ rBank B ⟨off + 1, by omega⟩ := (rBank_ne_rCur _).symm
  have h2 : rCur B ≠ rBank B ⟨off + 2, by omega⟩ := (rBank_ne_rCur _).symm
  have h3 : rCur B ≠ rBank B ⟨off + 3, by omega⟩ := (rBank_ne_rCur _).symm
  have h4 : rCur B ≠ rBank B ⟨off + 4, by omega⟩ := (rBank_ne_rCur _).symm
  have h5 : rCur B ≠ rBank B ⟨off + 5, by omega⟩ := (rBank_ne_rCur _).symm
  have h6 : rCur B ≠ rBank B ⟨off + 6, by omega⟩ := (rBank_ne_rCur _).symm
  have h7 : rCur B ≠ rBank B ⟨off + 7, by omega⟩ := (rBank_ne_rCur _).symm
  let reg1 := Function.update s.reg (rBank B ⟨off + 0, by omega⟩) (row 1)
  let reg2 := Function.update reg1 (rBank B ⟨off + 1, by omega⟩) (row 2)
  let reg3 := Function.update reg2 (rBank B ⟨off + 2, by omega⟩) (row 3)
  let reg4 := Function.update reg3 (rBank B ⟨off + 3, by omega⟩) (row 4)
  let reg5 := Function.update reg4 (rBank B ⟨off + 4, by omega⟩) (row 5)
  let reg6 := Function.update reg5 (rBank B ⟨off + 5, by omega⟩) (row 6)
  let reg7 := Function.update reg6 (rBank B ⟨off + 6, by omega⟩) (row 7)
  let reg8 := Function.update reg7 (rBank B ⟨off + 7, by omega⟩) (row 8)
  let reg9 := Function.update reg8 (rCur B) (row 0)
  have hev : (readBlock B off hoff).exec s = some ⟨reg9, s.heap⟩ := by
    have hr1 : reg1 (rCur B) = .ptr c := (Function.update_of_ne h0 ..).trans hcur
    have hr2 : reg2 (rCur B) = .ptr c := (Function.update_of_ne h1 ..).trans hr1
    have hr3 : reg3 (rCur B) = .ptr c := (Function.update_of_ne h2 ..).trans hr2
    have hr4 : reg4 (rCur B) = .ptr c := (Function.update_of_ne h3 ..).trans hr3
    have hr5 : reg5 (rCur B) = .ptr c := (Function.update_of_ne h4 ..).trans hr4
    have hr6 : reg6 (rCur B) = .ptr c := (Function.update_of_ne h5 ..).trans hr5
    have hr7 : reg7 (rCur B) = .ptr c := (Function.update_of_ne h6 ..).trans hr6
    have hr8 : reg8 (rCur B) = .ptr c := (Function.update_of_ne h7 ..).trans hr7
    have e0 : (Atom.read (rCur B) 1 (rBank B ⟨off + 0, by omega⟩) : Atom (R B) 12).exec s = some ⟨reg1, s.heap⟩ := by
      simp [Atom.exec, Store.put, hcur, hlk, reg1]
    have e1 : (Atom.read (rCur B) 2 (rBank B ⟨off + 1, by omega⟩) : Atom (R B) 12).exec ⟨reg1, s.heap⟩ = some ⟨reg2, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr1, hlk, reg2]
    have e2 : (Atom.read (rCur B) 3 (rBank B ⟨off + 2, by omega⟩) : Atom (R B) 12).exec ⟨reg2, s.heap⟩ = some ⟨reg3, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr2, hlk, reg3]
    have e3 : (Atom.read (rCur B) 4 (rBank B ⟨off + 3, by omega⟩) : Atom (R B) 12).exec ⟨reg3, s.heap⟩ = some ⟨reg4, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr3, hlk, reg4]
    have e4 : (Atom.read (rCur B) 5 (rBank B ⟨off + 4, by omega⟩) : Atom (R B) 12).exec ⟨reg4, s.heap⟩ = some ⟨reg5, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr4, hlk, reg5]
    have e5 : (Atom.read (rCur B) 6 (rBank B ⟨off + 5, by omega⟩) : Atom (R B) 12).exec ⟨reg5, s.heap⟩ = some ⟨reg6, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr5, hlk, reg6]
    have e6 : (Atom.read (rCur B) 7 (rBank B ⟨off + 6, by omega⟩) : Atom (R B) 12).exec ⟨reg6, s.heap⟩ = some ⟨reg7, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr6, hlk, reg7]
    have e7 : (Atom.read (rCur B) 8 (rBank B ⟨off + 7, by omega⟩) : Atom (R B) 12).exec ⟨reg7, s.heap⟩ = some ⟨reg8, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr7, hlk, reg8]
    have e8 : (Atom.read (rCur B) 0 (rCur B) : Atom (R B) 12).exec ⟨reg8, s.heap⟩ = some ⟨reg9, s.heap⟩ := by
      simp [Atom.exec, Store.put, hr8, hlk, reg9]
    simp only [readBlock, ops, Script.exec, e0, e1, e2, e3, e4, e5, e6, e7, e8, Option.bind_some]
  refine ⟨⟨reg9, s.heap⟩, hev, rfl, Function.update_self (rCur B) (row 0) reg8, ?_, ?_⟩
  · intro j
    have hdiff : ∀ a b : ℕ, (ha : a < 8) → (hb : b < 8) → a ≠ b →
        rBank B ⟨off + a, by omega⟩ ≠ rBank B ⟨off + b, by omega⟩ := by
      intro a b _ _ hab eq; have := congrArg Fin.val eq; simp [rBank] at this; omega
    fin_cases j
    · change reg9 (rBank B ⟨off + 0, _⟩) = row 1
      simp only [reg9, reg8, reg7, reg6, reg5, reg4, reg3, reg2, reg1,
        Function.update_of_ne h0.symm,
        Function.update_of_ne (hdiff 0 7 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 0 6 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 0 5 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 0 4 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 0 3 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 0 2 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 0 1 (by omega) (by omega) (by omega)), Function.update_self]
    · change reg9 (rBank B ⟨off + 1, _⟩) = row 2
      simp only [reg9, reg8, reg7, reg6, reg5, reg4, reg3, reg2,
        Function.update_of_ne h1.symm,
        Function.update_of_ne (hdiff 1 7 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 1 6 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 1 5 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 1 4 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 1 3 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 1 2 (by omega) (by omega) (by omega)), Function.update_self]
    · change reg9 (rBank B ⟨off + 2, _⟩) = row 3
      simp only [reg9, reg8, reg7, reg6, reg5, reg4, reg3,
        Function.update_of_ne h2.symm,
        Function.update_of_ne (hdiff 2 7 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 2 6 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 2 5 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 2 4 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 2 3 (by omega) (by omega) (by omega)), Function.update_self]
    · change reg9 (rBank B ⟨off + 3, _⟩) = row 4
      simp only [reg9, reg8, reg7, reg6, reg5, reg4,
        Function.update_of_ne h3.symm,
        Function.update_of_ne (hdiff 3 7 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 3 6 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 3 5 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 3 4 (by omega) (by omega) (by omega)), Function.update_self]
    · change reg9 (rBank B ⟨off + 4, _⟩) = row 5
      simp only [reg9, reg8, reg7, reg6, reg5,
        Function.update_of_ne h4.symm,
        Function.update_of_ne (hdiff 4 7 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 4 6 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 4 5 (by omega) (by omega) (by omega)), Function.update_self]
    · change reg9 (rBank B ⟨off + 5, _⟩) = row 6
      simp only [reg9, reg8, reg7, reg6,
        Function.update_of_ne h5.symm,
        Function.update_of_ne (hdiff 5 7 (by omega) (by omega) (by omega)),
        Function.update_of_ne (hdiff 5 6 (by omega) (by omega) (by omega)), Function.update_self]
    · change reg9 (rBank B ⟨off + 6, _⟩) = row 7
      simp only [reg9, reg8, reg7,
        Function.update_of_ne h6.symm,
        Function.update_of_ne (hdiff 6 7 (by omega) (by omega) (by omega)), Function.update_self]
    · change reg9 (rBank B ⟨off + 7, _⟩) = row 8
      simp only [reg9, reg8, Function.update_of_ne h7.symm, Function.update_self]
  · intro r hrc hrb
    simp only [reg9, reg8, reg7, reg6, reg5, reg4, reg3, reg2, reg1,
      Function.update_of_ne hrc,
      Function.update_of_ne (hrb ⟨7, by omega⟩), Function.update_of_ne (hrb ⟨6, by omega⟩),
      Function.update_of_ne (hrb ⟨5, by omega⟩), Function.update_of_ne (hrb ⟨4, by omega⟩),
      Function.update_of_ne (hrb ⟨3, by omega⟩), Function.update_of_ne (hrb ⟨2, by omega⟩),
      Function.update_of_ne (hrb ⟨1, by omega⟩), Function.update_of_ne (hrb ⟨0, by omega⟩)]

private theorem readBlocks_exec (B rem off : ℕ) (h : off + 8 * rem ≤ 8 * B)
    (s : Store (R B) 12) {addrs : List ℕ} {bank : Fin (8 * rem) → Word}
    (hc : ChainAt s.heap (s.reg (rCur B)) addrs bank) :
    ∃ t, (readBlocks B rem off h).exec s = some t ∧
      t.heap = s.heap ∧
      (∀ k : Fin (8 * rem), t.reg (rBank B ⟨off + k.val, by omega⟩) = bank k) ∧
      (∀ r : Fin (R B), r ≠ rCur B →
        (∀ k : Fin (8 * rem), r ≠ rBank B ⟨off + k.val, by omega⟩) → t.reg r = s.reg r) := by
  induction rem generalizing off s addrs with
  | zero =>
    refine ⟨s, rfl, rfl, fun k => (Nat.not_lt_zero _ k.isLt).elim, fun _ _ _ => rfl⟩
  | succ rem ih =>
    obtain ⟨c, rest, rfl, hcur, row, rd, hvals, _, _, _, tail⟩ := hc
    obtain ⟨m, hev1, hmh, hmcur, hmbank, hmkeep⟩ := readBlock_exec B off (by omega) s hcur rd
    have tail' : ChainAt m.heap (m.reg (rCur B)) rest (fun k : Fin (8 * rem) => bank ⟨8 + k.val, by omega⟩) := by
      rw [hmh, hmcur]; exact tail
    obtain ⟨t, hev2, hth, htbank, htkeep⟩ := ih (off + 8) (by omega) m tail'
    refine ⟨t, by simp [readBlocks, Script.exec, hev1, hev2], hth.trans hmh, ?_, ?_⟩
    · intro k
      by_cases hk : k.val < 8
      · have hnot : ∀ k' : Fin (8 * rem),
            rBank B ⟨off + k.val, by omega⟩ ≠ rBank B ⟨off + 8 + k'.val, by omega⟩ := by
          intro k' eq; have := congrArg Fin.val eq; simp [rBank] at this; omega
        rw [htkeep _ (rBank_ne_rCur _) hnot]
        have hstep := hmbank ⟨k.val, hk⟩
        have hv := hvals ⟨k.val, hk⟩
        simpa using hstep.trans hv
      · have hkl : k.val < 8 * (rem + 1) := k.isLt
        have hstep := htbank ⟨k.val - 8, by omega⟩
        have h1 : rBank B ⟨off + k.val, by omega⟩ = rBank B ⟨off + 8 + (k.val - 8), by omega⟩ := by
          congr 1; ext; simp; omega
        have h2 : bank k = bank ⟨8 + (k.val - 8), by omega⟩ := by
          congr 1; ext; simp; omega
        rw [h1, h2]; exact hstep
    · intro r hrc hrb
      have hrb1 : ∀ j : Fin 8, r ≠ rBank B ⟨off + j.val, by omega⟩ :=
        fun j => hrb ⟨j.val, by omega⟩
      have hrb2 : ∀ k' : Fin (8 * rem), r ≠ rBank B ⟨off + 8 + k'.val, by omega⟩ := by
        intro k' eq
        have hkl : k'.val < 8 * rem := k'.isLt
        exact hrb ⟨8 + k'.val, by omega⟩ (by
          have : rBank B ⟨off + (8 + k'.val), by omega⟩ = rBank B ⟨off + 8 + k'.val, by omega⟩ := by
            congr 1; ext; simp; omega
          rw [this]; exact eq)
      exact (htkeep r hrc hrb2).trans (hmkeep r hrc hrb1)

private theorem clearBank_exec (B : ℕ) (s : Store (R B) 12) :
    ∃ t, (clearBank B).exec s = some t ∧
      t.heap = s.heap ∧
      (∀ k : Fin (8 * B), t.reg (rBank B k) = .nil) ∧
      (∀ r : Fin (R B), (∀ k : Fin (8 * B), r ≠ rBank B k) → t.reg r = s.reg r) := by
  have aux : ∀ (ks : List (Fin (8 * B))) (st : Store (R B) 12),
      ∃ u, (ops (ks.map (fun k => Atom.assignment (.clear (rBank B k))))).exec st = some u ∧
        u.heap = st.heap ∧
        (∀ k ∈ ks, u.reg (rBank B k) = .nil) ∧
        (∀ r : Fin (R B), (∀ k ∈ ks, r ≠ rBank B k) → u.reg r = st.reg r) := by
    intro ks
    induction ks with
    | nil =>
      intro st
      exact ⟨st, rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
    | cons k ks ih =>
      intro st
      let st1 := st.put (rBank B k) .nil
      have hev1 : (Atom.assignment (.clear (rBank B k)) : Atom (R B) 12).exec st = some st1 := rfl
      obtain ⟨u, hev2, huh, huin, huout⟩ := ih st1
      refine ⟨u, by simp [ops, Script.exec, hev1, hev2], huh, ?_, ?_⟩
      · intro k' hk'
        rcases List.mem_cons.mp hk' with hEq | htail
        · subst hEq
          by_cases hmem : k' ∈ ks
          · exact huin k' hmem
          · have hne : ∀ j ∈ ks, rBank B k' ≠ rBank B j := by
              intro j hj eq
              have : k' = j := Fin.ext (by have := congrArg Fin.val eq; simp [rBank] at this; omega)
              exact hmem (this ▸ hj)
            exact (huout _ hne).trans (Function.update_self ..)
        · exact huin k' htail
      · intro r hr
        have hne0 : r ≠ rBank B k := hr k (.head _)
        have hne1 : ∀ j ∈ ks, r ≠ rBank B j := fun j hj => hr j (.tail _ hj)
        exact (huout r hne1).trans (Function.update_of_ne hne0 ..)
  obtain ⟨t, hev, hth, htin, htout⟩ := aux (List.finRange (8 * B)) s
  exact ⟨t, hev, hth, fun k => htin k (List.mem_finRange k),
    fun r hr => htout r (fun k _ => hr k)⟩

theorem unspill_runs_nil (B : ℕ) (s : Store (R B) 12) {r a : ℕ}
    {rRow aRow : Fin 12 → Word}
    (hptr : s.reg (rNode B) = .ptr r)
    (hr : s.heap.lookup r = some rRow) (hr1 : rRow 1 = .ptr a)
    (ha : s.heap.lookup a = some aRow) (ha1 : aRow 1 = .nil) :
    ∃ t, ((unspill B).code (rTmp B)).Runs s t (unspill B).cost s.size ∧
      t.heap = s.heap ∧
      t.reg (rNode B) = .ptr r ∧ t.reg (rX B) = s.reg (rX B) ∧ t.reg (rY B) = s.reg (rY B) ∧
      t.reg (rHdr B) = .ptr a ∧
      ∀ k : Fin (8 * B), t.reg (rBank B k) = .nil := by
  let s1 := ((s.put (rHdr B) (.ptr a)).put (rCur B) .nil).put (rTmp B) .nil
  have hev1 : (ops [.read (rNode B) 1 (rHdr B), .read (rHdr B) 1 (rCur B),
      .assignment (.clear (rTmp B))]).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hptr, hr, hr1, ha, ha1, s1]
  obtain ⟨t, hev2, hth, htbank, htkeep⟩ := clearBank_exec B s1
  have hbr : (Comparison.equal (rCur B) (rTmp B)).target s1 = some true := by
    simp [Comparison.target, s1, Store.put, rCur_ne_rTmp B]
  have hev : (unspill B).exec s = some t := by
    simp [unspill, Script.exec, hev1, hbr, hev2]
  have hkeepLow : ∀ j : Fin 6, t.reg ⟨j.val, by dsimp [R]; omega⟩ = s1.reg ⟨j.val, by dsimp [R]; omega⟩ :=
    fun j => htkeep ⟨j.val, by dsimp [R]; omega⟩ (fun k => (bank_ne_low k j).symm)
  refine ⟨t, ((unspill B).sound (rTmp B) hev).1, hth, ?_, ?_, ?_, ?_, htbank⟩
  · exact (hkeepLow 0).trans (by
      change s1.reg (rNode B) = .ptr r
      simp [s1, Store.put, rNode_ne_rTmp B, rNode_ne_rCur B, rNode_ne_rHdr B, hptr])
  · exact (hkeepLow 1).trans (by
      change s1.reg (rX B) = s.reg (rX B)
      simp [s1, Store.put, rX_ne_rTmp B, rX_ne_rCur B, rX_ne_rHdr B])
  · exact (hkeepLow 2).trans (by
      change s1.reg (rY B) = s.reg (rY B)
      simp [s1, Store.put, rY_ne_rTmp B, rY_ne_rCur B, rY_ne_rHdr B])
  · exact (hkeepLow 3).trans (by
      change s1.reg (rHdr B) = .ptr a
      simp [s1, Store.put, rHdr_ne_rTmp B, rHdr_ne_rCur B])

theorem unspill_runs_chain (B : ℕ) (s : Store (R B) 12) {r a : ℕ}
    {rRow aRow : Fin 12 → Word} {addrs : List ℕ} {bank : Fin (8 * B) → Word}
    (hB : 0 < B)
    (hptr : s.reg (rNode B) = .ptr r)
    (hr : s.heap.lookup r = some rRow) (hr1 : rRow 1 = .ptr a)
    (ha : s.heap.lookup a = some aRow)
    (hc : ChainAt s.heap (aRow 1) addrs bank) :
    ∃ t, ((unspill B).code (rTmp B)).Runs s t (unspill B).cost s.size ∧
      t.heap = s.heap ∧
      t.reg (rNode B) = .ptr r ∧ t.reg (rX B) = s.reg (rX B) ∧ t.reg (rY B) = s.reg (rY B) ∧
      t.reg (rHdr B) = .ptr a ∧
      ∀ k : Fin (8 * B), t.reg (rBank B k) = bank k := by
  have hneNil : aRow 1 ≠ .nil := by
    cases B with
    | zero => omega
    | succ B' =>
      obtain ⟨c, _, _, hw, _⟩ := hc
      rw [hw]; exact Word.noConfusion
  let s1 := ((s.put (rHdr B) (.ptr a)).put (rCur B) (aRow 1)).put (rTmp B) .nil
  have hev1 : (ops [.read (rNode B) 1 (rHdr B), .read (rHdr B) 1 (rCur B),
      .assignment (.clear (rTmp B))]).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hptr, hr, hr1, ha, s1]
  have hcur1 : s1.reg (rCur B) = aRow 1 := by simp [s1, Store.put, rCur_ne_rTmp B]
  have hbr : (Comparison.equal (rCur B) (rTmp B)).target s1 = some false := by
    simp [Comparison.target, s1, Store.put, rCur_ne_rTmp B, hneNil]
  obtain ⟨t, hev2, hth, htbank, htkeep⟩ := readBlocks_exec B B 0 (by omega) s1 (hcur1.symm ▸ hc)
  have hev : (unspill B).exec s = some t := by
    simp [unspill, Script.exec, hev1, hbr, hev2]
  have hkeepLow : ∀ j : Fin 6, j.val ≠ 4 → t.reg ⟨j.val, by dsimp [R]; omega⟩ = s1.reg ⟨j.val, by dsimp [R]; omega⟩ := by
    intro j hj
    exact htkeep ⟨j.val, by dsimp [R]; omega⟩ (by intro eq; have := congrArg Fin.val eq; simp [rCur] at this; omega)
      (fun k => (bank_ne_low ⟨0 + k.val, by omega⟩ j).symm)
  refine ⟨t, ((unspill B).sound (rTmp B) hev).1, hth, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hkeepLow 0 (by decide)).trans (by
      change s1.reg (rNode B) = .ptr r
      simp [s1, Store.put, rNode_ne_rTmp B, rNode_ne_rCur B, rNode_ne_rHdr B, hptr])
  · exact (hkeepLow 1 (by decide)).trans (by
      change s1.reg (rX B) = s.reg (rX B)
      simp [s1, Store.put, rX_ne_rTmp B, rX_ne_rCur B, rX_ne_rHdr B])
  · exact (hkeepLow 2 (by decide)).trans (by
      change s1.reg (rY B) = s.reg (rY B)
      simp [s1, Store.put, rY_ne_rTmp B, rY_ne_rCur B, rY_ne_rHdr B])
  · exact (hkeepLow 3 (by decide)).trans (by
      change s1.reg (rHdr B) = .ptr a
      simp [s1, Store.put, rHdr_ne_rTmp B, rHdr_ne_rCur B])
  · intro k
    have h1 : rBank B k = rBank B ⟨0 + k.val, by omega⟩ := by congr 1; ext; simp
    rw [h1]; exact htbank k

/-! ### 3. Spill (Write `8 * B` Bank Registers to Cabinet Chain, Lazy-Allocating if Nil) -/

def writeBlock (B : ℕ) (offset : ℕ) (hoff : offset + 8 ≤ 8 * B) : Script (R B) 12 :=
  ops [
    .write (rCur B) 1 (rBank B ⟨offset + 0, by omega⟩),
    .write (rCur B) 2 (rBank B ⟨offset + 1, by omega⟩),
    .write (rCur B) 3 (rBank B ⟨offset + 2, by omega⟩),
    .write (rCur B) 4 (rBank B ⟨offset + 3, by omega⟩),
    .write (rCur B) 5 (rBank B ⟨offset + 4, by omega⟩),
    .write (rCur B) 6 (rBank B ⟨offset + 5, by omega⟩),
    .write (rCur B) 7 (rBank B ⟨offset + 6, by omega⟩),
    .write (rCur B) 8 (rBank B ⟨offset + 7, by omega⟩),
    .read (rCur B) 0 (rCur B)]

def writeBlocks (B : ℕ) : ∀ (rem off : ℕ), off + 8 * rem ≤ 8 * B → Script (R B) 12
  | 0, _, _ => .skip
  | rem + 1, off, h =>
    .seq (writeBlock B off (by omega)) (writeBlocks B rem (off + 8) (by omega))

def allocWriteStep (B off : ℕ) (hoff : off + 8 ≤ 8 * B) : Script (R B) 12 :=
  ops [
    .write (rTmp B) 0 (rCur B),
    .write (rTmp B) 1 (rBank B ⟨off + 0, by omega⟩),
    .write (rTmp B) 2 (rBank B ⟨off + 1, by omega⟩),
    .write (rTmp B) 3 (rBank B ⟨off + 2, by omega⟩),
    .write (rTmp B) 4 (rBank B ⟨off + 3, by omega⟩),
    .write (rTmp B) 5 (rBank B ⟨off + 4, by omega⟩),
    .write (rTmp B) 6 (rBank B ⟨off + 5, by omega⟩),
    .write (rTmp B) 7 (rBank B ⟨off + 6, by omega⟩),
    .write (rTmp B) 8 (rBank B ⟨off + 7, by omega⟩),
    .assignment (.copy (rTmp B) (rCur B))]

def allocChain (B : ℕ) : ∀ (rem off : ℕ), off + 8 * rem ≤ 8 * B → Routine (R B) 12
  | 0, _, _ => .skip (R B) 12
  | rem + 1, off, h =>
    .seq (rTmp B) (allocChain B rem (off + 8) (by omega))
      (.seq (rTmp B) (Barrier.allocReg (rTmp B)) ((allocWriteStep B off (by omega)).code (rTmp B)))

def spill (B : ℕ) : Routine (R B) 12 :=
  let prep : Script (R B) 12 := ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]
  let onNil : Routine (R B) 12 :=
    .seq (rTmp B) (allocChain B B 0 (by omega))
      ((ops [.write (rHdr B) 1 (rCur B)]).code (rTmp B))
  let onExist : Routine (R B) 12 := (writeBlocks B B 0 (by omega)).code (rTmp B)
  .seq (rTmp B) (prep.code (rTmp B))
    (.branch (.equal (rCur B) (rTmp B)) onNil onExist)

def cabRow (next : Word) (vals : Fin 8 → Word) : Fin 12 → Word :=
  fun f =>
    if f.val = 0 then next
    else if h : f.val ≤ 8 then vals ⟨f.val - 1, by omega⟩
    else .nil

private theorem writeBlock_exec (B off : ℕ) (hoff : off + 8 ≤ 8 * B)
    (s : Store (R B) 12) {c : ℕ} {row : Fin 12 → Word}
    (hcur : s.reg (rCur B) = .ptr c) (hlk : s.heap.lookup c = some row) :
    let newRow : Fin 12 → Word :=
      fun f =>
        if h1 : 1 ≤ f.val ∧ f.val ≤ 8 then s.reg (rBank B ⟨off + (f.val - 1), by omega⟩)
        else row f
    (writeBlock B off hoff).exec s = some ⟨Function.update s.reg (rCur B) (row 0), s.heap.insert c newRow⟩ := by
  dsimp only
  simp [writeBlock, ops, Script.exec, Atom.exec, Store.put, hcur, hlk]
  apply Finmap.ext_lookup
  intro i
  by_cases hi : i = c
  · subst hi
    simp only [Finmap.lookup_insert, Option.some.injEq]
    funext f
    fin_cases f <;> simp [Function.update]
  · simp [Finmap.lookup_insert_of_ne _ hi]

private theorem writeBlocks_exec (B rem off : ℕ) (h : off + 8 * rem ≤ 8 * B)
    (s : Store (R B) 12) {addrs : List ℕ} {oldBank : Fin (8 * rem) → Word}
    (hc : ChainAt s.heap (s.reg (rCur B)) addrs oldBank) (hnd : addrs.Nodup) :
    ∃ t, (writeBlocks B rem off h).exec s = some t ∧
      t.heap.keys = s.heap.keys ∧
      (∀ i, i ∉ addrs → t.heap.lookup i = s.heap.lookup i) ∧
      ChainAt t.heap (s.reg (rCur B)) addrs (fun k : Fin (8 * rem) => s.reg (rBank B ⟨off + k.val, by omega⟩)) ∧
      (∀ r : Fin (R B), r ≠ rCur B → t.reg r = s.reg r) := by
  induction rem generalizing off s addrs with
  | zero =>
    rcases hc with ⟨hw, rfl⟩
    exact ⟨s, rfl, rfl, fun _ _ => rfl, ⟨hw, rfl⟩, fun _ _ => rfl⟩
  | succ rem ih =>
    obtain ⟨c, rest, rfl, hcur, row, rd, _, h9, h10, h11, tail⟩ := hc
    obtain ⟨hcNotRest, hndRest⟩ := List.nodup_cons.mp hnd
    have hev1 := writeBlock_exec B off (by omega) s hcur rd
    let newRow : Fin 12 → Word :=
      fun f =>
        if h1 : 1 ≤ f.val ∧ f.val ≤ 8 then s.reg (rBank B ⟨off + (f.val - 1), by omega⟩)
        else row f
    let m : Store (R B) 12 := ⟨Function.update s.reg (rCur B) (row 0), s.heap.insert c newRow⟩
    have hmKeys : m.heap.keys = s.heap.keys := by
      ext i; by_cases hi : i = c
      · subst hi; simp [m, Finmap.mem_keys, Finmap.mem_of_lookup_eq_some rd]
      · simp [m, Finmap.mem_keys, hi]
    have htailM : ChainAt m.heap (m.reg (rCur B)) rest (fun k : Fin (8 * rem) => oldBank ⟨8 + k.val, by omega⟩) := by
      have hmcur : m.reg (rCur B) = row 0 := Function.update_self (rCur B) (row 0) s.reg
      rw [hmcur]
      exact tail.mono (fun x hx => Finmap.lookup_insert_of_ne _ (fun eq => hcNotRest (eq ▸ hx)))
    obtain ⟨t, hev2, htKeys, htAway, htChain, htReg⟩ := ih (off + 8) (by omega) m htailM hndRest
    refine ⟨t, by simp only [writeBlocks, Script.exec, hev1, Option.bind_some]; exact hev2, htKeys.trans hmKeys, ?_, ?_, ?_⟩
    · intro i hi
      have hneC : i ≠ c := fun eq => hi (eq ▸ .head _)
      have hnotR : i ∉ rest := fun hr => hi (.tail _ hr)
      exact (htAway i hnotR).trans (Finmap.lookup_insert_of_ne _ hneC)
    · refine ⟨c, rest, rfl, hcur, newRow, (htAway c hcNotRest).trans (Finmap.lookup_insert _),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro j; simp [newRow]
      · simp [newRow, h9]
      · simp [newRow, h10]
      · simp [newRow, h11]
      · have hr0 : newRow 0 = row 0 := by simp [newRow]
        rw [hr0]
        have hmcur : m.reg (rCur B) = row 0 := Function.update_self (rCur B) (row 0) s.reg
        have hbankEq : (fun k : Fin (8 * rem) => m.reg (rBank B ⟨off + 8 + k.val, by omega⟩)) =
            (fun k : Fin (8 * rem) => s.reg (rBank B ⟨off + (8 + k.val), by omega⟩)) := by
          funext k
          have hkl : k.val < 8 * rem := k.isLt
          have hne : rBank B ⟨off + 8 + k.val, by omega⟩ ≠ rCur B := rBank_ne_rCur _
          change Function.update s.reg (rCur B) (row 0) _ = _
          rw [Function.update_of_ne hne]
          congr 1; congr 1; ext; simp; omega
        rw [← hbankEq, ← hmcur]
        exact htChain
    · intro r hr
      exact (htReg r hr).trans (Function.update_of_ne hr ..)

private theorem allocWriteStep_exec (B off : ℕ) (hoff : off + 8 ≤ 8 * B)
    (s : Store (R B) 12) {c : ℕ}
    (htmp : s.reg (rTmp B) = .ptr c) (hlk : s.heap.lookup c = some (fun _ => .nil)) :
    let vals : Fin 8 → Word := fun j => s.reg (rBank B ⟨off + j.val, by omega⟩)
    (allocWriteStep B off hoff).exec s =
      some ⟨Function.update s.reg (rCur B) (.ptr c), s.heap.insert c (cabRow (s.reg (rCur B)) vals)⟩ := by
  dsimp only
  simp [allocWriteStep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, htmp, hlk]
  apply Finmap.ext_lookup
  intro i
  by_cases hi : i = c
  · subst hi
    simp only [Finmap.lookup_insert, Option.some.injEq]
    funext f
    fin_cases f <;> simp [cabRow, Function.update]
  · simp [Finmap.lookup_insert_of_ne _ hi]

private theorem allocChain_runs (B rem off : ℕ) (h : off + 8 * rem ≤ 8 * B)
    (s : Store (R B) 12) (hcur : s.reg (rCur B) = .nil) :
    ∃ t addrs,
      (allocChain B rem off h).Runs s t (24 * rem) (s.size + rem) ∧
      addrs.Nodup ∧
      (∀ x ∈ addrs, x ∉ s.heap.keys) ∧
      t.heap.keys = addrs.toFinset ∪ s.heap.keys ∧
      (∀ i ∈ s.heap.keys, t.heap.lookup i = s.heap.lookup i) ∧
      ChainAt t.heap (t.reg (rCur B)) addrs (fun k : Fin (8 * rem) => s.reg (rBank B ⟨off + k.val, by omega⟩)) ∧
      (∀ r : Fin (R B), r ≠ rCur B → r ≠ rTmp B → t.reg r = s.reg r) := by
  induction rem generalizing off with
  | zero =>
    exact ⟨s, [], Routine.skip_runs s, List.nodup_nil, by simp, by simp,
      fun _ _ => rfl, ⟨hcur, rfl⟩, fun _ _ _ => rfl⟩
  | succ rem ih =>
    obtain ⟨m, rest, run1, ndRest, freshRest, keysM, keepM, chainM, regM⟩ :=
      ih (off + 8) (by omega)
    let c := m.heap.keys.sup Nat.succ
    have freshC_M : c ∉ m.heap.keys :=
      fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
    have freshC_S : c ∉ s.heap.keys :=
      fun hi => freshC_M (keysM ▸ Finset.mem_union_right _ hi)
    have cNotRest : c ∉ rest :=
      fun hi => freshC_M (keysM ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hi))
    have step2 := Barrier.allocReg_runs m (rTmp B)
    let m1 : Store (R B) 12 := ⟨Function.update m.reg (rTmp B) (.ptr c), m.heap.insert c (fun _ => .nil)⟩
    have htmp1 : m1.reg (rTmp B) = .ptr c := Function.update_self (rTmp B) (.ptr c) m.reg
    have hlk1 : m1.heap.lookup c = some (fun _ => .nil) := Finmap.lookup_insert _
    have hev3 := allocWriteStep_exec B off (by omega) m1 htmp1 hlk1
    let vals : Fin 8 → Word := fun j => m1.reg (rBank B ⟨off + j.val, by omega⟩)
    let t : Store (R B) 12 := ⟨Function.update m1.reg (rCur B) (.ptr c),
      m1.heap.insert c (cabRow (m1.reg (rCur B)) vals)⟩
    have step3 := ((allocWriteStep B off (by omega)).sound (rTmp B) hev3).1
    have whole := Routine.seq_runs (rTmp B) run1 (Routine.seq_runs (rTmp B) step2 step3)
    have msz : m.size = s.size + rem := by
      change m.heap.keys.card = s.heap.keys.card + rem
      rw [keysM, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun x hx => freshRest x (List.mem_toFinset.mp hx))),
        List.toFinset_card_of_nodup ndRest, chainM.length]; omega
    have m1sz : m1.size = s.size + rem + 1 := by
      change (m.heap.insert c (fun _ => .nil)).keys.card = _
      have hk : (m.heap.insert c (fun _ => .nil)).keys = insert c m.heap.keys := by
        ext x; simp [Finmap.mem_keys]
      rw [hk, Finset.card_insert_of_notMem freshC_M]; change m.size + 1 = _; omega
    have htHeap : ∀ i, i ≠ c → t.heap.lookup i = m.heap.lookup i := by
      intro i hi
      simp only [t, m1, Finmap.lookup_insert_of_ne _ hi]
    have htKeys : t.heap.keys = (c :: rest).toFinset ∪ s.heap.keys := by
      ext i
      by_cases hi : i = c
      · subst hi; simp [t, Finmap.mem_keys]
      · simp only [t, m1, Finmap.mem_keys, Finmap.mem_insert, hi, false_or,
          List.toFinset_cons, Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
        rw [← Finmap.mem_keys, keysM, Finset.mem_union, List.mem_toFinset, Finmap.mem_keys]
    have hvalsEq : vals = fun j => s.reg (rBank B ⟨off + j.val, by omega⟩) := by
      funext j
      have hne5 : rBank B ⟨off + j.val, by omega⟩ ≠ rTmp B := rBank_ne_rTmp _
      have hne4 : rBank B ⟨off + j.val, by omega⟩ ≠ rCur B := rBank_ne_rCur _
      simp only [vals, m1, Function.update_of_ne hne5]
      exact regM _ hne4 hne5
    have hcur1 : m1.reg (rCur B) = m.reg (rCur B) :=
      Function.update_of_ne (rCur_ne_rTmp B) (.ptr c) m.reg
    have hstep3cost : (allocWriteStep B off (by omega)).cost = 20 := by
      simp [allocWriteStep, ops, Script.cost]
    refine ⟨t, c :: rest, whole.mono (by rw [hstep3cost]; omega)
      (by rw [msz, m1sz]; omega), List.nodup_cons.mpr ⟨cNotRest, ndRest⟩, ?_, htKeys, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact freshC_S
      · exact freshRest x hrest
    · intro i hi
      have hne : i ≠ c := fun eq => freshC_S (eq ▸ hi)
      exact (htHeap i hne).trans (keepM i hi)
    · refine ⟨c, rest, rfl, Function.update_self (rCur B) (.ptr c) m1.reg, cabRow (m1.reg (rCur B)) vals,
        Finmap.lookup_insert _, ?_, rfl, rfl, rfl, ?_⟩
      · intro j; simp [cabRow, hvalsEq]
      · have h0 : cabRow (m1.reg (rCur B)) vals 0 = m.reg (rCur B) := by simp [cabRow, hcur1]
        rw [h0]
        have htailT : ChainAt t.heap (m.reg (rCur B)) rest
            (fun k : Fin (8 * rem) => s.reg (rBank B ⟨off + 8 + k.val, by omega⟩)) :=
          chainM.mono (fun x hx => htHeap x (fun eq => cNotRest (eq ▸ hx)))
        have hbankEq : (fun k : Fin (8 * rem) => s.reg (rBank B ⟨off + 8 + k.val, by omega⟩)) =
            (fun k : Fin (8 * rem) => s.reg (rBank B ⟨off + (8 + k.val), by omega⟩)) := by
          funext k; have := k.isLt; congr 1; congr 1; ext; simp; omega
        rw [← hbankEq]
        exact htailT
    · intro r hr4 hr5
      change Function.update (Function.update m.reg (rTmp B) (.ptr c)) (rCur B) (.ptr c) r = _
      rw [Function.update_of_ne hr4, Function.update_of_ne hr5]
      exact regM r hr4 hr5

def spillTime (B : ℕ) : ℕ := 24 * B + 20

theorem spill_runs_nil (B : ℕ) (s : Store (R B) 12) {a : ℕ} {aRow : Fin 12 → Word}
    (hB : 0 < B)
    (hhdr : s.reg (rHdr B) = .ptr a) (ha : s.heap.lookup a = some aRow) (ha1 : aRow 1 = .nil) :
    ∃ t addrs cabRows headW,
      (spill B).Runs s t (spillTime B) (s.size + B) ∧
      addrs.Nodup ∧ addrs.length = B ∧
      (∀ x ∈ addrs, x ∉ s.heap.keys) ∧
      t.heap = cabRows ∪ (s.heap.insert a (Function.update aRow 1 headW)) ∧
      cabRows.Disjoint s.heap ∧ cabRows.keys = addrs.toFinset ∧
      ChainAt t.heap headW addrs (fun k => s.reg (rBank B k)) ∧
      (∃ c, headW = .ptr c ∧ c ∈ addrs) ∧
      t.reg (rHdr B) = .ptr a ∧
      (∀ r : Fin (R B), r ≠ rCur B → r ≠ rTmp B → t.reg r = s.reg r) := by
  let s1 := (s.put (rCur B) .nil).put (rTmp B) .nil
  have hev1 : (ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hhdr, ha, ha1, s1]
  have step1 := ((ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]).sound (rTmp B) hev1).1
  have hbr : (Comparison.equal (rCur B) (rTmp B)).target s1 = some true := by
    simp [Comparison.target, s1, Store.put, rCur_ne_rTmp B]
  have hcur1 : s1.reg (rCur B) = .nil := by simp [s1, Store.put, rCur_ne_rTmp B]
  obtain ⟨m, addrs, run2, nd, fresh, keysM, keepM, chainM, regM⟩ :=
    allocChain_runs B B 0 (by omega) s1 hcur1
  have hhdrM : m.reg (rHdr B) = .ptr a :=
    (regM (rHdr B) (rHdr_ne_rCur B) (rHdr_ne_rTmp B)).trans
      (by simp [s1, Store.put, rHdr_ne_rCur B, rHdr_ne_rTmp B, hhdr])
  have haM : m.heap.lookup a = some aRow := (keepM a (Finmap.mem_of_lookup_eq_some ha)).trans ha
  let headW := m.reg (rCur B)
  let t : Store (R B) 12 := ⟨m.reg, m.heap.insert a (Function.update aRow 1 headW)⟩
  have hev3 : (ops [.write (rHdr B) 1 (rCur B)]).exec m = some t := by
    simp [ops, Script.exec, Atom.exec, hhdrM, haM, t, headW]
  have step3 := ((ops [.write (rHdr B) 1 (rCur B)]).sound (rTmp B) hev3).1
  have onNilRun := Routine.seq_runs (rTmp B) run2 step3
  have brRun := Routine.branch_runs (Q := (writeBlocks B B 0 (by omega)).code (rTmp B)) hbr onNilRun
  have whole := Routine.seq_runs (rTmp B) step1 brRun
  have msz : m.size ≤ s.size + B := run2.output_size
  have hbankEq : (fun k : Fin (8 * B) => s1.reg (rBank B ⟨0 + k.val, by omega⟩)) =
      (fun k : Fin (8 * B) => s.reg (rBank B k)) := by
    funext k
    have hk : rBank B ⟨0 + k.val, by omega⟩ = rBank B k := by congr 1; ext; simp
    rw [hk]
    change Function.update (Function.update s.reg (rCur B) .nil) (rTmp B) .nil (rBank B k) = _
    rw [Function.update_of_ne (rBank_ne_rTmp k), Function.update_of_ne (rBank_ne_rCur k)]
  have haNotAddrs : a ∉ addrs := fun h => fresh a h (Finmap.mem_of_lookup_eq_some ha)
  have chainT : ChainAt t.heap headW addrs (fun k => s.reg (rBank B k)) := by
    rw [← hbankEq]
    exact chainM.mono (fun x hx => Finmap.lookup_insert_of_ne _ (fun eq => haNotAddrs (eq ▸ hx)))
  let cabRows : Rows 12 :=
    Finmap.keysLookupEquiv.symm
      ⟨⟨addrs.toFinset, fun i => if i ∈ addrs then m.heap.lookup i else none⟩,
        fun i => by
          simp only [List.mem_toFinset]
          by_cases hi : i ∈ addrs
          · simp only [hi, ↓reduceIte, Finmap.lookup_isSome, iff_true]
            exact Finmap.mem_keys.mp (keysM ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hi))
          · simp [hi]⟩
  have hcabKeys : cabRows.keys = addrs.toFinset := by simp [cabRows]
  have hcabLk : ∀ i, cabRows.lookup i = if i ∈ addrs then m.heap.lookup i else none := by
    intro i; simp [cabRows]
  have hcabDis : cabRows.Disjoint s.heap := by
    intro i hi1 hi2
    have hm : i ∈ addrs := List.mem_toFinset.mp (hcabKeys ▸ Finmap.mem_keys.mpr hi1)
    exact fresh i hm (Finmap.mem_keys.mpr hi2)
  have htEq : t.heap = cabRows ∪ s.heap.insert a (Function.update aRow 1 headW) := by
    apply Finmap.ext_lookup
    intro i
    by_cases hi : i ∈ addrs
    · have hmem : i ∈ cabRows := Finmap.mem_keys.mp (hcabKeys ▸ List.mem_toFinset.mpr hi)
      have hneA : i ≠ a := fun eq => haNotAddrs (eq ▸ hi)
      rw [Finmap.lookup_union_left hmem, hcabLk, ite_eq_left hi]
      exact Finmap.lookup_insert_of_ne _ hneA
    · have hnot : i ∉ cabRows := fun hm => hi (List.mem_toFinset.mp (hcabKeys ▸ Finmap.mem_keys.mpr hm))
      rw [Finmap.lookup_union_right hnot]
      by_cases hia : i = a
      · subst hia; simp [t]
      · simp only [t, Finmap.lookup_insert_of_ne _ hia]
        by_cases his : i ∈ s.heap.keys
        · exact keepM i his
        · have hnotM : i ∉ m.heap.keys := by
            rw [keysM, Finset.mem_union, List.mem_toFinset]; exact not_or.mpr ⟨hi, his⟩
          rw [Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using hnotM),
            Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using his)]
  have hheadPtr : ∃ c, headW = .ptr c ∧ c ∈ addrs := by
    cases B with
    | zero => omega
    | succ B' =>
      obtain ⟨c, rest, rfl, hw, _⟩ := chainT
      exact ⟨c, hw, .head _⟩
  have hc1 : (ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))] : Script (R B) 12).cost = 4 := by
    simp [ops, Script.cost]
  have hc3 : (ops [.write (rHdr B) 1 (rCur B)] : Script (R B) 12).cost = 2 := by
    simp [ops, Script.cost]
  refine ⟨t, addrs, cabRows, headW, whole.mono (by rw [hc1, hc3]; unfold spillTime; omega)
    (by
      have hs1sz : s1.size = s.size := rfl
      change max s.size (max s1.size (max (s1.size + B) m.size)) ≤ s.size + B
      omega),
    nd, chainT.length, fresh, htEq, hcabDis, hcabKeys, chainT, hheadPtr, hhdrM, ?_⟩
  intro r hr4 hr5
  exact (regM r hr4 hr5).trans (by
    change Function.update (Function.update s.reg (rCur B) .nil) (rTmp B) .nil r = s.reg r
    rw [Function.update_of_ne hr5, Function.update_of_ne hr4])

theorem spill_runs_chain (B : ℕ) (s : Store (R B) 12) {a : ℕ} {aRow : Fin 12 → Word}
    {addrs : List ℕ} {oldBank : Fin (8 * B) → Word}
    (hB : 0 < B)
    (hhdr : s.reg (rHdr B) = .ptr a) (ha : s.heap.lookup a = some aRow)
    (hc : ChainAt s.heap (aRow 1) addrs oldBank) (hnd : addrs.Nodup) :
    ∃ t,
      (spill B).Runs s t (spillTime B) (s.size + B) ∧
      t.heap.keys = s.heap.keys ∧
      (∀ i, i ∉ addrs → t.heap.lookup i = s.heap.lookup i) ∧
      ChainAt t.heap (aRow 1) addrs (fun k => s.reg (rBank B k)) ∧
      t.reg (rHdr B) = .ptr a ∧
      (∀ r : Fin (R B), r ≠ rCur B → r ≠ rTmp B → t.reg r = s.reg r) := by
  have hneNil : aRow 1 ≠ .nil := by
    cases B with
    | zero => omega
    | succ B' => obtain ⟨c, _, _, hw, _⟩ := hc; rw [hw]; exact Word.noConfusion
  let s1 := (s.put (rCur B) (aRow 1)).put (rTmp B) .nil
  have hev1 : (ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hhdr, ha, s1]
  have step1 := ((ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]).sound (rTmp B) hev1).1
  have hcur1 : s1.reg (rCur B) = aRow 1 := by simp [s1, Store.put, rCur_ne_rTmp B]
  have hbr : (Comparison.equal (rCur B) (rTmp B)).target s1 = some false := by
    simp [Comparison.target, s1, Store.put, rCur_ne_rTmp B, hneNil]
  obtain ⟨t, hev2, htKeys, htAway, htChain, htReg⟩ :=
    writeBlocks_exec B B 0 (by omega) s1 (hcur1.symm ▸ hc) hnd
  have step2 := ((writeBlocks B B 0 (by omega)).sound (rTmp B) hev2).1
  have hcost : (writeBlocks B B 0 (by omega)).cost ≤ 24 * B := by
    have aux : ∀ (rem off : ℕ) (h : off + 8 * rem ≤ 8 * B),
        (writeBlocks B rem off h).cost ≤ 20 * rem := by
      intro rem
      induction rem with
      | zero => intro _ _; simp [writeBlocks, Script.cost]
      | succ rem ih =>
        intro off h
        have h1 : (writeBlock B off (by omega)).cost = 18 := by simp [writeBlock, ops, Script.cost]
        have h2 := ih (off + 8) (by omega)
        change (writeBlock B off (by omega)).cost + 1 + (writeBlocks B rem (off + 8) (by omega)).cost ≤ _
        omega
    have := aux B 0 (by omega); omega
  have brRun := Routine.branch_runs (P := .seq (rTmp B) (allocChain B B 0 (by omega))
    ((ops [.write (rHdr B) 1 (rCur B)]).code (rTmp B))) hbr step2
  have whole := Routine.seq_runs (rTmp B) step1 brRun
  have hbankEq : (fun k : Fin (8 * B) => s1.reg (rBank B ⟨0 + k.val, by omega⟩)) =
      (fun k : Fin (8 * B) => s.reg (rBank B k)) := by
    funext k
    have hk : rBank B ⟨0 + k.val, by omega⟩ = rBank B k := by congr 1; ext; simp
    rw [hk]
    change Function.update (Function.update s.reg (rCur B) (aRow 1)) (rTmp B) .nil (rBank B k) = _
    rw [Function.update_of_ne (rBank_ne_rTmp k), Function.update_of_ne (rBank_ne_rCur k)]
  have hc1 : (ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))] : Script (R B) 12).cost = 4 := by
    simp [ops, Script.cost]
  refine ⟨t, whole.mono (by rw [hc1]; unfold spillTime; omega)
    (by
      have hs1sz : s1.size = s.size := rfl
      change max s.size (max s1.size s1.size) ≤ s.size + B
      omega),
    htKeys, htAway, ?_, ?_, ?_⟩
  · rw [hcur1, hbankEq] at htChain; exact htChain
  · exact (htReg (rHdr B) (rHdr_ne_rCur B)).trans
      (by simp [s1, Store.put, rHdr_ne_rCur B, rHdr_ne_rTmp B, hhdr])
  · intro r hr4 hr5
    exact (htReg r hr4).trans (by
      change Function.update (Function.update s.reg (rCur B) (aRow 1)) (rTmp B) .nil r = s.reg r
      rw [Function.update_of_ne hr5, Function.update_of_ne hr4])

/-! ### 4. Free Cabinet Chain & Header Reset (`sweepField`, `freeCabinet`, `resetHeader`) -/

def sweepEmbed (B : ℕ) : Fin (2 + 4) ↪ Fin (R B) :=
  ⟨fun i => match i.val with
    | 0 => rNode B   -- port 0
    | 1 => rHdr B    -- port 1
    | 2 => rCur B    -- Arena.head 2
    | 3 => rX B      -- Arena.prev 2
    | 4 => rY B      -- Arena.next 2
    | _ => rTmp B,   -- Arena.null 2
   by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd (congrArg Fin.val h) (by simp [rNode, rHdr, rCur, rX, rY, rTmp])⟩

def sweepField (B : ℕ) (field : Fin 12) : Routine (R B) 12 :=
  RegisterMap.program (Arena.sweepFrom 2 10 field) (sweepEmbed B)

theorem sweepField_runs (B : ℕ) (field : Fin 12) (s : Store (R B) 12)
    (xs : List ℕ) (nd : xs.Nodup) (spine : Arena.SpineAt (F := 10) field s.heap xs)
    (hcur : s.reg (rCur B) = Arena.front xs .nil) (htmp : s.reg (rTmp B) = .nil) :
    ∃ t, (sweepField B field).Runs s t (4 * xs.length + 1) s.size ∧
      t.heap = Arena.clearedRows s.heap xs ∧
      t.reg (rCur B) = .nil ∧ t.reg (rTmp B) = .nil ∧
      t.reg (rNode B) = s.reg (rNode B) ∧ t.reg (rHdr B) = s.reg (rHdr B) ∧
      ∀ k : Fin (8 * B), t.reg (rBank B k) = s.reg (rBank B k) := by
  let m := RegisterMap.gather (sweepEmbed B) s
  have hm0 : m.reg (Arena.head 2) = Arena.front xs .nil := by
    change s.reg (sweepEmbed B ⟨2, by omega⟩) = _; simpa [sweepEmbed] using hcur
  have hm3 : m.reg (Arena.null 2) = .nil := by
    change s.reg (sweepEmbed B ⟨5, by omega⟩) = _; simpa [sweepEmbed] using htmp
  obtain ⟨u, run, huHeap, huHead, huNull, huPorts⟩ :=
    Arena.sweepFrom_runs field m xs nd spine hm0 hm3
  have lifted := RegisterMap.runs (Arena.sweepFrom 2 10 field) (sweepEmbed B) s.reg run
  rw [RegisterMap.store_gather] at lifted
  refine ⟨RegisterMap.store (sweepEmbed B) s.reg u, lifted, huHeap, ?_, ?_, ?_, ?_, ?_⟩
  · change RegisterMap.words (sweepEmbed B) s.reg u.reg (sweepEmbed B ⟨2, by omega⟩) = .nil
    rw [RegisterMap.inside]; exact huHead
  · change RegisterMap.words (sweepEmbed B) s.reg u.reg (sweepEmbed B ⟨5, by omega⟩) = .nil
    rw [RegisterMap.inside]; exact huNull
  · change RegisterMap.words (sweepEmbed B) s.reg u.reg (sweepEmbed B ⟨0, by omega⟩) = _
    rw [RegisterMap.inside]; exact huPorts 0
  · change RegisterMap.words (sweepEmbed B) s.reg u.reg (sweepEmbed B ⟨1, by omega⟩) = _
    rw [RegisterMap.inside]; exact huPorts 1
  · intro k
    apply RegisterMap.outside
    intro j eq
    fin_cases j <;> (have := congrArg Fin.val eq; simp [sweepEmbed, rBank, rNode, rHdr, rCur, rX, rY, rTmp] at this; omega)

def freeCabinet (B : ℕ) : Routine (R B) 12 :=
  let prep : Script (R B) 12 := ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]
  let clearField : Script (R B) 12 := ops [.write (rHdr B) 1 (rTmp B)]
  .seq (rTmp B) (prep.code (rTmp B))
    (.seq (rTmp B) (sweepField B 0) (clearField.code (rTmp B)))

theorem freeCabinet_runs (B : ℕ) (s : Store (R B) 12) {a : ℕ} {aRow : Fin 12 → Word}
    {addrs : List ℕ}
    (hhdr : s.reg (rHdr B) = .ptr a) (ha : s.heap.lookup a = some aRow)
    (haNot : a ∉ addrs) (hnd : addrs.Nodup)
    (hsp : Arena.SpineAt (F := 10) 0 s.heap addrs)
    (hfront : aRow 1 = Arena.front addrs .nil) :
    ∃ t, (freeCabinet B).Runs s t (4 * addrs.length + 10) s.size ∧
      t.heap = (Arena.clearedRows s.heap addrs).insert a (Function.update aRow 1 .nil) ∧
      t.reg (rNode B) = s.reg (rNode B) ∧ t.reg (rHdr B) = .ptr a := by
  let s1 := (s.put (rCur B) (aRow 1)).put (rTmp B) .nil
  have hev1 : (ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hhdr, ha, s1]
  have step1 := ((ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))]).sound (rTmp B) hev1).1
  have hcur1 : s1.reg (rCur B) = Arena.front addrs .nil := by simp [s1, Store.put, rCur_ne_rTmp B, hfront]
  have htmp1 : s1.reg (rTmp B) = .nil := by simp [s1, Store.put]
  obtain ⟨m, step2, hmHeap, _, hmTmp, hmNode, hmHdr, _⟩ :=
    sweepField_runs B 0 s1 addrs hnd hsp hcur1 htmp1
  have hmHdr' : m.reg (rHdr B) = .ptr a :=
    hmHdr.trans (by simp [s1, Store.put, rHdr_ne_rCur B, rHdr_ne_rTmp B, hhdr])
  have hmA : m.heap.lookup a = some aRow := by
    rw [hmHeap, Arena.clearedRows_lookup, ite_eq_right haNot]; exact ha
  let t : Store (R B) 12 := ⟨m.reg, m.heap.insert a (Function.update aRow 1 .nil)⟩
  have hev3 : (ops [.write (rHdr B) 1 (rTmp B)]).exec m = some t := by
    simp [ops, Script.exec, Atom.exec, hmHdr', hmA, hmTmp, t]
  have step3 := ((ops [.write (rHdr B) 1 (rTmp B)]).sound (rTmp B) hev3).1
  have whole := Routine.seq_runs (rTmp B) step1 (Routine.seq_runs (rTmp B) step2 step3)
  have msz : m.size ≤ s.size := step2.output_size
  have hs1sz : s1.size = s.size := rfl
  have hc1 : (ops [.read (rHdr B) 1 (rCur B), .assignment (.clear (rTmp B))] : Script (R B) 12).cost = 4 := by
    simp [ops, Script.cost]
  have hc3 : (ops [.write (rHdr B) 1 (rTmp B)] : Script (R B) 12).cost = 2 := by
    simp [ops, Script.cost]
  refine ⟨t, whole.mono (by rw [hc1, hc3]; omega)
    (by omega),
    by simp [t, hmHeap, s1, Store.put], ?_, hmHdr'⟩
  exact hmNode.trans (by simp [s1, Store.put, rNode_ne_rCur B, rNode_ne_rTmp B])

/-- Reset `a[0] := .nil`, `a[1] := .nil`, `a[2] := .nil`, `a[4] := .scalar 0`
preserving `a[3]`, `a[5]`, `a[10]`, `a[11]` and all other heap rows. -/
def resetHeader (B : ℕ) : Script (R B) 12 := ops [
  .assignment (.clear (rTmp B)),
  .write (rHdr B) 0 (rTmp B),
  .write (rHdr B) 1 (rTmp B),
  .write (rHdr B) 2 (rTmp B),
  .assignment (.constant 0 (rTmp B)),
  .write (rHdr B) 4 (rTmp B)]

theorem resetHeader_runs (B : ℕ) (s : Store (R B) 12) {a : ℕ} {aRow : Fin 12 → Word}
    (hhdr : s.reg (rHdr B) = .ptr a) (ha : s.heap.lookup a = some aRow) :
    let newRow := Function.update (Function.update (Function.update (Function.update aRow 0 .nil) 1 .nil) 2 .nil) 4 (.scalar 0)
    ∃ t, ((resetHeader B).code (rTmp B)).Runs s t 12 s.size ∧
      t.heap = s.heap.insert a newRow ∧
      t.reg (rNode B) = s.reg (rNode B) ∧ t.reg (rHdr B) = .ptr a ∧
      newRow 0 = .nil ∧ newRow 1 = .nil ∧ newRow 2 = .nil ∧ newRow 4 = .scalar 0 ∧
      newRow 3 = aRow 3 ∧ newRow 5 = aRow 5 ∧ newRow 10 = aRow 10 ∧ newRow 11 = aRow 11 := by
  dsimp only
  let newRow := Function.update (Function.update (Function.update (Function.update aRow 0 .nil) 1 .nil) 2 .nil) 4 (.scalar 0)
  let t : Store (R B) 12 := ⟨Function.update s.reg (rTmp B) (.scalar 0), s.heap.insert a newRow⟩
  have hev : (resetHeader B).exec s = some t := by
    simp [resetHeader, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      Function.update_of_ne (rHdr_ne_rTmp B), hhdr, ha, t, newRow]
  have hc : (resetHeader B).cost = 12 := by simp [resetHeader, ops, Script.cost]
  refine ⟨t, ((resetHeader B).sound (rTmp B) hev).1.mono (by omega) le_rfl, rfl, ?_, ?_,
    by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp⟩
  · change Function.update s.reg (rTmp B) (.scalar 0) (rNode B) = s.reg (rNode B)
    exact Function.update_of_ne (rNode_ne_rTmp B) ..
  · change Function.update s.reg (rTmp B) (.scalar 0) (rHdr B) = .ptr a
    exact (Function.update_of_ne (rHdr_ne_rTmp B) ..).trans hhdr

end DCH.Unified.Bootstrap.Cabinet
