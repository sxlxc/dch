module

public import DCH.Unified.Bootstrap.PrimaryChunkOps
import Mathlib.Tactic

/-! Part 3a-3a of the polymorphic 12-field primary catalog: the 45-register
chunk-tree register bank (`ChunkRegs`), `RegisterMap`-embedded 12-field RB-tree
insert/delete wrappers (`rbInsertCall12`, `rbDeleteCall12`), bulk DLL-to-RB
insertion (`insertDLLIntoRB12`), and full chunk-tree creation + report emission
(`packAndBuild12`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryChunkRB
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open IntervalTree Kinetic DCH.Columns.TreeMachine RBTree RBNode
open DCH.Unified.Bootstrap.PrimaryTicket
open DCH.Unified.Bootstrap.PrimaryCallList
open DCH.Unified.Bootstrap.PrimaryRBTree
open DCH.Unified.Bootstrap.PrimaryChunkDLL
open DCH.Unified.Bootstrap.PrimaryChunkOps
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open DCH.Unified.Bootstrap.PolyPage
open FingerTree.Code.Flow
open scoped Classical

/-! ### 1. Generic Register-Bank Clear Helper & `ChunkRegs` -/

section BankSetup

/-- Clear a list of registers to `.nil` without touching the heap. -/
def clearRegsSc {R : ℕ} (rs : List (Fin R)) : Script R 12 :=
  ops (rs.map fun r => .assignment (.clear r))

theorem clearRegsSc_cost {R : ℕ} (rs : List (Fin R)) :
    (clearRegsSc rs).cost ≤ 2 * rs.length + 1 := by
  unfold clearRegsSc
  induction rs with
  | nil => simp [ops, Script.cost]
  | cons r rs ih =>
    simp only [List.map_cons, ops, Script.cost, List.length_cons] at ih ⊢
    omega

theorem clearRegsSc_exec {R : ℕ} (rs : List (Fin R)) (s : PointerMachine.Store R 12) :
    (clearRegsSc rs).exec s =
      some ⟨fun r => if r ∈ rs then .nil else s.reg r, s.heap⟩ := by
  unfold clearRegsSc
  induction rs generalizing s with
  | nil => simp [ops, Script.exec]
  | cons r rs ih =>
    simp only [List.map_cons, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, Option.bind_some]
    rw [ih]
    congr 1; congr 1; funext x
    by_cases h1 : x ∈ rs
    · simp [h1]
    · by_cases h2 : x = r
      · subst h2; simp [h1]
      · simp [h1, h2]

/-- 45-register injective bank for all chunk-tree build and repair operations.
- `0..11`: interface registers (RB root, DLL head/tail, `h`, `.nil`, call pool/gone/reports, src, target)
- `12..25`: repair window & cursor registers (preserved across RB insert/delete calls!)
- `26..42`: 17-register bank for `RegisterMap.program rbInsert12` / `rbDelete12`
- `43`: `rFlag`, `44`: `rT0` -/
structure ChunkRegs (R : ℕ) where
  reg : Fin 45 → Fin R
  inj : Function.Injective reg

namespace ChunkRegs
variable {R : ℕ} (g : ChunkRegs R)

abbrev rRbRoot   : Fin R := g.reg 0
abbrev rDllH     : Fin R := g.reg 1
abbrev rDllT     : Fin R := g.reg 2
abbrev rH        : Fin R := g.reg 3
abbrev rNil      : Fin R := g.reg 4
abbrev rAr       : Fin R := g.reg 5
abbrev rGoneH    : Fin R := g.reg 6
abbrev rGoneT    : Fin R := g.reg 7
abbrev rRepH     : Fin R := g.reg 8
abbrev rRepT     : Fin R := g.reg 9
abbrev rSrc      : Fin R := g.reg 10
abbrev rTgtTk    : Fin R := g.reg 11
abbrev rPrevCh   : Fin R := g.reg 12
abbrev rCenterCh : Fin R := g.reg 13
abbrev rNextCh   : Fin R := g.reg 14
abbrev rLeftOut  : Fin R := g.reg 15
abbrev rRightOut : Fin R := g.reg 16
abbrev rNewH     : Fin R := g.reg 17
abbrev rNewT     : Fin R := g.reg 18
abbrev rFragH    : Fin R := g.reg 19
abbrev rFragT    : Fin R := g.reg 20
abbrev rCurCh    : Fin R := g.reg 21
abbrev rStopCh   : Fin R := g.reg 22
abbrev rKey      : Fin R := g.reg 23
abbrev rLeftTk   : Fin R := g.reg 24
abbrev rRightTk  : Fin R := g.reg 25
abbrev rFlag     : Fin R := g.reg 43
abbrev rT0       : Fin R := g.reg 44

theorem ne {i j : Fin 45} (h : i ≠ j) : g.reg i ≠ g.reg j := fun eq => h (g.inj eq)

/-- Embedding `Fin 17 ↪ Fin R` into scratch slots `26..42`, disjoint from `0..25` and `43..44`. -/
def rbBank : Fin 17 ↪ Fin R :=
  ⟨fun i => g.reg ⟨26 + i.val, by omega⟩, fun a b h => by
    have := g.inj h; ext; have := congrArg Fin.val this; simp at this; omega⟩

theorem rbBank_ne_of_lt26 (i : Fin 17) (j : Fin 45) (hj : j.val < 26) :
    g.rbBank i ≠ g.reg j := fun eq => by
  have := congrArg Fin.val (g.inj eq); simp at this; omega

theorem rbBank_ne_of_ge43 (i : Fin 17) (j : Fin 45) (hj : 43 ≤ j.val) :
    g.rbBank i ≠ g.reg j := fun eq => by
  have := congrArg Fin.val (g.inj eq); simp at this; omega

/-- Index table embedding `PackRegs R` (18 registers) into `ChunkRegs R`:
reads `rH (3)` and `rNil (4)`, outputs `(rNewH (17), rNewT (18))`, uses `26..37, 43, 44`. -/
def packIdx : Fin 18 → Fin 45 :=
  ![26, 3, 27, 17, 18, 28, 29, 30, 4, 31, 32, 33, 34, 35, 36, 37, 43, 44]

theorem packIdx_inj : Function.Injective packIdx := by decide

def packRegs : PackRegs R :=
  ⟨fun i => g.reg (packIdx i), g.inj.comp packIdx_inj⟩

/-- Index table embedding `CallRegs R` (27 registers) into `ChunkRegs R`:
uses `rNil (4), rAr (5), rCurCh (21), rStopCh (22), rLeftTk (24), rRightTk (25),
rRepH (8), rRepT (9)` plus scratch `26..44`. Does not touch `0..3, 6, 7, 10..20, 23`. -/
def callIdx : Fin 27 → Fin 45 :=
  ![4, 5, 21, 22, 24, 25, 8, 9,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]

theorem callIdx_inj : Function.Injective callIdx := by decide

def callRegs : CallRegs R :=
  ⟨fun i => g.reg (callIdx i), g.inj.comp callIdx_inj⟩

end ChunkRegs

/-- Helper: `Closed6` on `tickets` implies `Closed4` on `tickets` inside any superset. -/
theorem closed6_to_closed4 {S : Finset ℕ} {tickets : Rows 12}
    (hcl6 : Closed6 tickets.keys tickets) (hsub : tickets.keys ⊆ S) :
    Closed4 S tickets := fun i row rd f a hptr => by
  have hf : Fin.castAdd 8 f = Fin.castAdd 6 (Fin.castAdd 2 f) := by ext; simp
  rw [hf] at hptr
  exact hsub (hcl6 i row rd (Fin.castAdd 2 f) a hptr)

/-- Helper: combined payload `chRows ∪ ptRows ∪ tickets` satisfies `Closed4` and `Table`. -/
theorem payload_closed4_table {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows tickets rbRows : Rows 12}
    {dllH dllT : Word} {es : List ChunkEntry}
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil dllH dllT es)
    (htk : ∀ e ∈ es, ∀ p ∈ e.pts, tkAddr (tag p) ∈ tickets.keys)
    (hcl6 : Closed6 tickets.keys tickets) :
    let payload := chRows ∪ ptRows ∪ tickets
    (es.map ChunkEntry.addr).toFinset ⊆ payload.keys ∧
    Table (Barrier.projectN 8 payload) (es.map ChunkEntry.addr).toFinset (chKey es) ∧
    Closed4 (rbRows.keys ∪ payload.keys) payload := by
  intro payload
  obtain ⟨hchK, hnd, _⟩ := hdll.keys_eq
  obtain ⟨hcCh, hcPt, _⟩ := hdll.closed4_ptrs htk
  have hpayKeys : payload.keys = chRows.keys ∪ ptRows.keys ∪ tickets.keys := by
    simp [payload, Finmap.keys_union]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [hpayKeys]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (hchK.symm ▸ hx))
  · have htabCh := hdll.table (key := chKey es) (fun e he => chKey_of_mem hnd he)
    intro a ha
    obtain ⟨w, rd, h0⟩ := htabCh a ha
    have haCh : a ∈ chRows := Finmap.mem_keys.mp (hchK.symm ▸ ha)
    refine ⟨w, ?_, h0⟩
    rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl haCh)),
      Finmap.lookup_union_left haCh, ← Barrier.projectN_lookup]
    exact rd
  · intro i row rd f a hptr
    have hlift : chRows.keys ∪ ptRows.keys ∪ tickets.keys ⊆ rbRows.keys ∪ payload.keys := by
      rw [hpayKeys]; exact Finset.subset_union_right
    by_cases h1 : i ∈ chRows
    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1] at rd
      exact hlift (hcCh i row rd f a hptr)
    · by_cases h2 : i ∈ ptRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1] at rd
        exact hlift (hcPt i row rd f a hptr)
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2)] at rd
        have hcT : Closed4 (rbRows.keys ∪ payload.keys) tickets :=
          closed6_to_closed4 hcl6 (fun x hx => hlift (Finset.mem_union_right _ hx))
        exact hcT i row rd f a hptr

end BankSetup

/-! ### 2. `RegisterMap`-Embedded 12-Field RB Insert & Delete Wrappers -/

section RBWrappers

/-- Insert chunk at register `rCh` (outside `rbBank`) into `g.rRbRoot` using `rbInsert12`. -/
def rbInsertCall12 {R : ℕ} (g : ChunkRegs R) (rCh : Fin R) : Routine R 12 :=
  let cleared : List (Fin R) :=
    ([1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).map g.rbBank
  let prep : Script R 12 :=
    .seq (clearRegsSc cleared)
      (ops [.assignment (.copy g.rRbRoot (g.rbBank 0)),
        .assignment (.copy rCh (g.rbBank 5)),
        .read rCh 0 (g.rbBank 6)])
  let post : Script R 12 := ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)]
  .seq g.rT0 (prep.code g.rT0)
    (.seq g.rT0 (RegisterMap.program rbInsert12 g.rbBank)
      (post.code g.rT0))

/-- Delete chunk with key `rCh[0]` (where `rCh` is outside `rbBank`) from `g.rRbRoot` using `rbDelete12`. -/
def rbDeleteCall12 {R : ℕ} (g : ChunkRegs R) (rCh : Fin R) : Routine R 12 :=
  let cleared : List (Fin R) :=
    ([1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).map g.rbBank
  let prep : Script R 12 :=
    .seq (clearRegsSc cleared)
      (ops [.assignment (.copy g.rRbRoot (g.rbBank 0)),
        .read rCh 0 (g.rbBank 6)])
  let post : Script R 12 := ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)]
  .seq g.rT0 (prep.code g.rT0)
    (.seq g.rT0 (RegisterMap.program rbDelete12 g.rbBank)
      (post.code g.rT0))

theorem rbInsertCall12_runs {R : ℕ} (g : ChunkRegs R) {rCh : Fin R}
    (hChNotBank : ∀ i : Fin 17, g.rbBank i ≠ rCh)
    {key : Word → ℝ} {ids : Finset ℕ} {t : Tree}
    (s : PointerMachine.Store R 12) {rbRows payload frame : Rows 12} {a : ℕ}
    (hheap : s.heap = rbRows ∪ payload ∪ frame)
    (hdisRP : rbRows.Disjoint payload) (hdisRF : rbRows.Disjoint frame) (hdisPF : payload.Disjoint frame)
    (hrbKeys : rbRows.keys = names t)
    (hst : Stored (Barrier.projectN 8 rbRows) t)
    (hsep : Separate t) (href : References ids t) (hdisIds : Disjoint ids (names t))
    (hen : ExtraNil4 rbRows)
    (hidsSub : ids ⊆ payload.keys)
    (htab : Table (Barrier.projectN 8 payload) ids key)
    (hc4P : Closed4 (rbRows.keys ∪ payload.keys) payload)
    (hrb : s.reg g.rRbRoot = root t)
    (hch : s.reg rCh = .ptr a) (haIn : a ∈ ids) :
    ∃ u p rbRows', p.data = .ptr a ∧
      (rbInsertCall12 g rCh).Runs s u (insertionRate * (t.depth + 1) + 46) (s.size + 2) ∧
      u.reg g.rRbRoot = root (changed t p key) ∧
      u.heap = rbRows' ∪ payload ∪ frame ∧
      rbRows'.Disjoint payload ∧ rbRows'.Disjoint frame ∧
      rbRows'.keys = names (changed t p key) ∧
      Stored (Barrier.projectN 8 rbRows') (changed t p key) ∧
      Separate (changed t p key) ∧
      References ids (changed t p key) ∧
      Disjoint ids (names (changed t p key)) ∧
      ExtraNil4 rbRows' ∧
      (∀ reg : Fin R, reg ≠ g.rRbRoot → (∀ i : Fin 17, reg ≠ g.rbBank i) → u.reg reg = s.reg reg) := by
  -- Read key of `a` from `htab`
  obtain ⟨w4, rdA4, hw40⟩ := htab a haIn
  rw [Barrier.projectN_lookup] at rdA4
  obtain ⟨rowA, rdAP, hprojA⟩ := Option.map_eq_some_iff.mp rdA4
  have haMemP : a ∈ payload := Finmap.mem_of_lookup_eq_some rdAP
  have haNotRb : a ∉ rbRows := fun m => hdisRP a m haMemP
  have hlkAS : s.heap.lookup a = some rowA := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haMemP)),
      Finmap.lookup_union_right haNotRb, rdAP]
  have hrA0 : rowA 0 = .scalar (key (.ptr a)) := by
    have := congrFun hprojA 0; simpa [Barrier.projectRow, hw40] using this
  let cleared : List (Fin R) :=
    ([1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).map g.rbBank
  have hrbNotCl : g.rRbRoot ∉ cleared := by
    simp only [cleared, List.mem_map]; rintro ⟨i, _, hi⟩
    exact g.rbBank_ne_of_lt26 i 0 (by decide) hi
  have hchNotCl : rCh ∉ cleared := by
    simp only [cleared, List.mem_map]; rintro ⟨i, _, hi⟩; exact hChNotBank i hi
  let s0 : PointerMachine.Store R 12 := ⟨fun r => if r ∈ cleared then .nil else s.reg r, s.heap⟩
  let s1 := ((s0.put (g.rbBank 0) (root t)).put (g.rbBank 5) (.ptr a)).put (g.rbBank 6) (.scalar (key (.ptr a)))
  let prep : Script R 12 :=
    .seq (clearRegsSc cleared)
      (ops [.assignment (.copy g.rRbRoot (g.rbBank 0)),
        .assignment (.copy rCh (g.rbBank 5)),
        .read rCh 0 (g.rbBank 6)])
  have evPrep : prep.exec s = some s1 := by
    dsimp only [prep]
    rw [Script.exec, clearRegsSc_exec, Option.bind_some]
    change (ops [.assignment (.copy g.rRbRoot (g.rbBank 0)),
        .assignment (.copy rCh (g.rbBank 5)),
        .read rCh 0 (g.rbBank 6)] : Script R 12).exec s0 = some s1
    have hs0Rb : s0.reg g.rRbRoot = root t := by simp [s0, hrbNotCl, hrb]
    have hs0Ch : s0.reg rCh = .ptr a := by simp [s0, hchNotCl, hch]
    have hChNe0 : rCh ≠ g.rbBank 0 := (hChNotBank 0).symm
    have hChNe5 : rCh ≠ g.rbBank 5 := (hChNotBank 5).symm
    have hlkA0 : s0.heap.lookup a = some rowA := hlkAS
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs0Rb, hs0Ch,
      Function.update_of_ne hChNe0, Function.update_of_ne hChNe5, hlkA0, hrA0, s1]
  have step1 := (prep.sound g.rT0 evPrep).1
  have hcost1 : prep.cost ≤ 36 := by
    have hclLen : cleared.length = 13 := by simp [cleared]
    have hc := clearRegsSc_cost cleared
    rw [hclLen] at hc
    simp only [prep, Script.cost, ops]; omega
  -- Gather 17-register sub-store for `rbInsert12`
  let g1 : PointerMachine.Store 17 12 := RegisterMap.gather g.rbBank s1
  have hg1_0 : g1.reg ⟨0, by decide⟩ = root t := by
    change s1.reg (g.rbBank 0) = root t
    simp [s1, Store.put]
  have hg1_5 : g1.reg ⟨5, by decide⟩ = .ptr a := by
    change s1.reg (g.rbBank 5) = .ptr a
    simp [s1, Store.put]
  have hg1_6 : g1.reg ⟨6, by decide⟩ = .scalar (key (g1.reg ⟨5, by decide⟩)) := by
    rw [hg1_5]; exact Function.update_self ..
  have hg1_other : ∀ r : Fin 16, r ≠ 0 → r ≠ 5 → r ≠ 6 → g1.reg (Fin.castAdd 1 r) = .nil := by
    intro r h0 h5 h6
    change s1.reg (g.rbBank (Fin.castAdd 1 r)) = .nil
    have hne0 : Fin.castAdd 1 r ≠ (0 : Fin 17) := fun eq => h0 (by ext; simpa using congrArg Fin.val eq)
    have hne5 : Fin.castAdd 1 r ≠ (5 : Fin 17) := fun eq => h5 (by ext; simpa using congrArg Fin.val eq)
    have hne6 : Fin.castAdd 1 r ≠ (6 : Fin 17) := fun eq => h6 (by ext; simpa using congrArg Fin.val eq)
    have hin : g.rbBank (Fin.castAdd 1 r) ∈ cleared := by
      simp only [cleared, List.mem_map]
      refine ⟨Fin.castAdd 1 r, ?_, rfl⟩
      fin_cases r <;> first | exact absurd rfl h0 | exact absurd rfl h5 | exact absurd rfl h6 | decide
    simp [s1, s0, Store.put, Function.update_of_ne (g.rbBank.injective.ne hne6),
      Function.update_of_ne (g.rbBank.injective.ne hne5), Function.update_of_ne (g.rbBank.injective.ne hne0), hin]
  obtain ⟨u17, p, rbRows', hpData, hrun17, hu17_0, hu17Heap, hdisR'P, hdisR'F, hrbK', hst', hsep', href', hdisIds', hen'⟩ :=
    rbInsert12_runs g1 hheap hdisRP hdisRF hdisPF hrbKeys hst hsep href hdisIds hen hidsSub htab hc4P
      hg1_0 ⟨a, haIn, hg1_5⟩ hg1_6 hg1_other
  have step2Raw := RegisterMap.runs rbInsert12 g.rbBank s1.reg hrun17
  rw [RegisterMap.store_gather] at step2Raw
  let s2 := RegisterMap.store g.rbBank s1.reg u17
  have hs2_0 : s2.reg (g.rbBank 0) = root (changed t p key) := by
    simpa [s2, RegisterMap.store] using hu17_0
  let s3 := s2.put g.rRbRoot (root (changed t p key))
  have evPost : (ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)] : Script R 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_0, s3]
  have step3 := ((ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)] : Script R 12).sound g.rT0 evPost).1
  have hcost3 : (ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  have hfull : (rbInsertCall12 g rCh).Runs s s3 _ _ :=
    Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2Raw step3)
  have hsz1 : s1.size = s.size := rfl
  have hsz2 : s2.size ≤ s.size + 2 := by
    have := step2Raw.output_size; change s2.size ≤ g1.size + 2 at this; exact this
  refine ⟨s3, p, rbRows', hpData.trans hg1_5,
    hfull.mono (by omega) (max_le (by omega) (max_le (by change s.size + 2 ≤ _; omega) hsz2)),
    Function.update_self .., hu17Heap, hdisR'P, hdisR'F, hrbK', hst', hsep', href', hdisIds', hen', ?_⟩
  intro reg hnotRb hnotB
  have hnotCl : reg ∉ cleared := by
    simp only [cleared, List.mem_map]; rintro ⟨i, _, hi⟩; exact hnotB i hi.symm
  rw [show s3.reg reg = s2.reg reg from Function.update_of_ne hnotRb ..]
  rw [show s2.reg reg = s1.reg reg from RegisterMap.outside g.rbBank s1.reg u17.reg (fun i eq => hnotB i eq.symm)]
  simp [s1, s0, Store.put, Function.update_of_ne (hnotB 6), Function.update_of_ne (hnotB 5),
    Function.update_of_ne (hnotB 0), hnotCl]

theorem rbDeleteCall12_runs {R : ℕ} (g : ChunkRegs R) {rCh : Fin R}
    (hChNotBank : ∀ i : Fin 17, g.rbBank i ≠ rCh)
    {key : Word → ℝ} {ids : Finset ℕ} {t : Tree}
    (s : PointerMachine.Store R 12) {rbRows payload frame : Rows 12} {a : ℕ}
    (hheap : s.heap = rbRows ∪ payload ∪ frame)
    (hdisRP : rbRows.Disjoint payload) (hdisRF : rbRows.Disjoint frame) (hdisPF : payload.Disjoint frame)
    (hrbKeys : rbRows.keys = names t)
    (hst : Stored (Barrier.projectN 8 rbRows) t)
    (hsep : Separate t) (href : References ids t) (hdisIds : Disjoint ids (names t))
    (hen : ExtraNil4 rbRows)
    (hidsSub : ids ⊆ payload.keys)
    (htab : Table (Barrier.projectN 8 payload) ids key)
    (hc4P : Closed4 (rbRows.keys ∪ payload.keys) payload)
    (hrb : s.reg g.rRbRoot = root t)
    (hch : s.reg rCh = .ptr a) (haIn : a ∈ ids) :
    ∃ u rbRows',
      (rbDeleteCall12 g rCh).Runs s u (deletionRate * (t.depth + 1) + 46) (s.size + 1) ∧
      u.reg g.rRbRoot = root (erased t (key (.ptr a)) key) ∧
      u.heap = rbRows' ∪ payload ∪ frame ∧
      rbRows'.Disjoint payload ∧ rbRows'.Disjoint frame ∧
      rbRows'.keys = names (erased t (key (.ptr a)) key) ∧
      Stored (Barrier.projectN 8 rbRows') (erased t (key (.ptr a)) key) ∧
      Separate (erased t (key (.ptr a)) key) ∧
      References ids (erased t (key (.ptr a)) key) ∧
      Disjoint ids (names (erased t (key (.ptr a)) key)) ∧
      ExtraNil4 rbRows' ∧
      (∀ reg : Fin R, reg ≠ g.rRbRoot → (∀ i : Fin 17, reg ≠ g.rbBank i) → u.reg reg = s.reg reg) := by
  obtain ⟨w4, rdA4, hw40⟩ := htab a haIn
  rw [Barrier.projectN_lookup] at rdA4
  obtain ⟨rowA, rdAP, hprojA⟩ := Option.map_eq_some_iff.mp rdA4
  have haMemP : a ∈ payload := Finmap.mem_of_lookup_eq_some rdAP
  have haNotRb : a ∉ rbRows := fun m => hdisRP a m haMemP
  have hlkAS : s.heap.lookup a = some rowA := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haMemP)),
      Finmap.lookup_union_right haNotRb, rdAP]
  have hrA0 : rowA 0 = .scalar (key (.ptr a)) := by
    have := congrFun hprojA 0; simpa [Barrier.projectRow, hw40] using this
  let cleared : List (Fin R) :=
    ([1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).map g.rbBank
  have hrbNotCl : g.rRbRoot ∉ cleared := by
    simp only [cleared, List.mem_map]; rintro ⟨i, _, hi⟩
    exact g.rbBank_ne_of_lt26 i 0 (by decide) hi
  have hchNotCl : rCh ∉ cleared := by
    simp only [cleared, List.mem_map]; rintro ⟨i, _, hi⟩; exact hChNotBank i hi
  let s0 : PointerMachine.Store R 12 := ⟨fun r => if r ∈ cleared then .nil else s.reg r, s.heap⟩
  let s1 := (s0.put (g.rbBank 0) (root t)).put (g.rbBank 6) (.scalar (key (.ptr a)))
  let prep : Script R 12 :=
    .seq (clearRegsSc cleared)
      (ops [.assignment (.copy g.rRbRoot (g.rbBank 0)),
        .read rCh 0 (g.rbBank 6)])
  have evPrep : prep.exec s = some s1 := by
    dsimp only [prep]
    rw [Script.exec, clearRegsSc_exec, Option.bind_some]
    change (ops [.assignment (.copy g.rRbRoot (g.rbBank 0)),
        .read rCh 0 (g.rbBank 6)] : Script R 12).exec s0 = some s1
    have hs0Rb : s0.reg g.rRbRoot = root t := by simp [s0, hrbNotCl, hrb]
    have hs0Ch : s0.reg rCh = .ptr a := by simp [s0, hchNotCl, hch]
    have hChNe0 : rCh ≠ g.rbBank 0 := (hChNotBank 0).symm
    have hlkA0 : s0.heap.lookup a = some rowA := hlkAS
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs0Rb, hs0Ch,
      Function.update_of_ne hChNe0, hlkA0, hrA0, s1]
  have step1 := (prep.sound g.rT0 evPrep).1
  have hcost1 : prep.cost ≤ 36 := by
    have hclLen : cleared.length = 14 := by simp [cleared]
    have hc := clearRegsSc_cost cleared
    rw [hclLen] at hc
    simp only [prep, Script.cost, ops]; omega
  let g1 : PointerMachine.Store 17 12 := RegisterMap.gather g.rbBank s1
  have hg1_0 : g1.reg ⟨0, by decide⟩ = root t := by
    change s1.reg (g.rbBank 0) = root t
    simp [s1, Store.put]
  have hg1_6 : g1.reg ⟨6, by decide⟩ = .scalar (key (.ptr a)) := Function.update_self ..
  have hg1_other : ∀ r : Fin 16, r ≠ 0 → r ≠ 6 → g1.reg (Fin.castAdd 1 r) = .nil := by
    intro r h0 h6
    change s1.reg (g.rbBank (Fin.castAdd 1 r)) = .nil
    have hne0 : Fin.castAdd 1 r ≠ (0 : Fin 17) := fun eq => h0 (by ext; simpa using congrArg Fin.val eq)
    have hne6 : Fin.castAdd 1 r ≠ (6 : Fin 17) := fun eq => h6 (by ext; simpa using congrArg Fin.val eq)
    have hin : g.rbBank (Fin.castAdd 1 r) ∈ cleared := by
      simp only [cleared, List.mem_map]
      refine ⟨Fin.castAdd 1 r, ?_, rfl⟩
      fin_cases r <;> first | exact absurd rfl h0 | exact absurd rfl h6 | decide
    simp [s1, s0, Store.put, Function.update_of_ne (g.rbBank.injective.ne hne6),
      Function.update_of_ne (g.rbBank.injective.ne hne0), hin]
  obtain ⟨u17, rbRows', hrun17, hu17_0, hu17Heap, hdisR'P, hdisR'F, hrbK', hst', hsep', href', hdisIds', hen'⟩ :=
    rbDelete12_runs g1 (key (.ptr a)) hheap hdisRP hdisRF hdisPF hrbKeys hst hsep href hdisIds hen hidsSub htab hc4P
      hg1_0 hg1_6 hg1_other
  have step2Raw := RegisterMap.runs rbDelete12 g.rbBank s1.reg hrun17
  rw [RegisterMap.store_gather] at step2Raw
  let s2 := RegisterMap.store g.rbBank s1.reg u17
  have hs2_0 : s2.reg (g.rbBank 0) = root (erased t (key (.ptr a)) key) := by
    simpa [s2, RegisterMap.store] using hu17_0
  let s3 := s2.put g.rRbRoot (root (erased t (key (.ptr a)) key))
  have evPost : (ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)] : Script R 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_0, s3]
  have step3 := ((ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)] : Script R 12).sound g.rT0 evPost).1
  have hcost3 : (ops [.assignment (.copy (g.rbBank 0) g.rRbRoot)] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  have hfull : (rbDeleteCall12 g rCh).Runs s s3 _ _ :=
    Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2Raw step3)
  have hsz2 : s2.size ≤ s.size + 1 := by
    have := step2Raw.output_size; change s2.size ≤ g1.size + 1 at this; exact this
  refine ⟨s3, rbRows',
    hfull.mono (by omega) (max_le (by omega) (max_le (by change s.size + 1 ≤ _; omega) hsz2)),
    Function.update_self .., hu17Heap, hdisR'P, hdisR'F, hrbK', hst', hsep', href', hdisIds', hen', ?_⟩
  intro reg hnotRb hnotB
  have hnotCl : reg ∉ cleared := by
    simp only [cleared, List.mem_map]; rintro ⟨i, _, hi⟩; exact hnotB i hi.symm
  rw [show s3.reg reg = s2.reg reg from Function.update_of_ne hnotRb ..]
  rw [show s2.reg reg = s1.reg reg from RegisterMap.outside g.rbBank s1.reg u17.reg (fun i eq => hnotB i eq.symm)]
  simp [s1, s0, Store.put, Function.update_of_ne (hnotB 6), Function.update_of_ne (hnotB 0), hnotCl]

end RBWrappers

/-! ### 3. Bulk DLL-to-RB Insertion (`insertDLLIntoRB12`) & Full Tree Builder (`packAndBuild12`) -/

section BulkInsert

/-- One iteration of `insertDLLIntoRB12`: insert `g.rCurCh` into `g.rRbRoot`,
advance `g.rCurCh := g.rCurCh[5]`, refresh `g.rFlag := (g.rCurCh == g.rStopCh)`. -/
def insertDLLStep12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  .seq g.rT0 (rbInsertCall12 g g.rCurCh)
    (.seq g.rT0 ((ops [.read g.rCurCh 5 g.rCurCh] : Script R 12).code g.rT0)
      (setEqFlag12 g.rCurCh g.rStopCh g.rFlag g.rT0))

/-- Insert every chunk in the `ChunkDLL12` segment from `g.rCurCh` up to `g.rStopCh`
into the balanced RB-tree rooted at `g.rRbRoot`. -/
def insertDLLIntoRB12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  .seq g.rT0 (setEqFlag12 g.rCurCh g.rStopCh g.rFlag g.rT0)
    (.repeatWhile (.equal g.rFlag g.rNil) g.rT0 (insertDLLStep12 g))

private theorem rb_depth_le_of_toList {t : Tree} {k : Word → ℝ} {xs : List Word} {n : ℕ}
    (hwf : (contents id t).WF (compareOn k)) (htoL : (contents id t).toList = xs) (hle : xs.length ≤ n) :
    t.depth ≤ 2 * Nat.log2 (n + 1) + 2 := by
  have hd := rb_depth_bound (t := t) hwf
  have hsz : t.size = xs.length := by rw [← PrimaryRBTree.contents_size id t, RBNode.size_eq, htoL]
  rw [hsz] at hd
  have hlog : Nat.log2 (xs.length + 1) ≤ Nat.log2 (n + 1) :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
  omega

private theorem insertDLLLoop_runs {R : ℕ} (g : ChunkRegs R)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows tickets frame : Rows 12} {dllH dllT stopW : Word}
    {esAll : List ChunkEntry}
    (hdisPF : (chRows ∪ ptRows ∪ tickets).Disjoint frame)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil dllH dllT esAll)
    (htk : ∀ e ∈ esAll, ∀ p ∈ e.pts, tkAddr (tag p) ∈ tickets.keys)
    (hcl6 : Closed6 tickets.keys tickets)
    (hpwAll : (esAll.map ChunkEntry.key).Pairwise (· < ·))
    (Rlist : List ChunkEntry) (hstopW : stopW = Option.elim Rlist.head? .nil (fun e => .ptr e.addr))
    (M : List ChunkEntry) :
    ∀ (L : List ChunkEntry) (s : PointerMachine.Store R 12) (rbRows : Rows 12) (rbTree : Tree),
      esAll = L ++ M ++ Rlist →
      s.heap = rbRows ∪ (chRows ∪ ptRows ∪ tickets) ∪ frame →
      rbRows.Disjoint (chRows ∪ ptRows ∪ tickets) → rbRows.Disjoint frame →
      rbRows.keys = names rbTree →
      Stored (Barrier.projectN 8 rbRows) rbTree →
      Separate rbTree → ExtraNil4 rbRows →
      References (esAll.map ChunkEntry.addr).toFinset rbTree →
      Disjoint (esAll.map ChunkEntry.addr).toFinset (names rbTree) →
      (contents id rbTree).WF (compareOn (chKey esAll)) →
      (contents id rbTree).toList = (L ++ Rlist).map (fun e => Word.ptr e.addr) →
      s.reg g.rRbRoot = root rbTree →
      s.reg g.rCurCh = Option.elim (M ++ Rlist).head? .nil (fun e => .ptr e.addr) →
      s.reg g.rStopCh = stopW → s.reg g.rNil = .nil →
      s.reg g.rFlag = (if s.reg g.rCurCh = stopW then .scalar 1 else .nil) →
      ∃ u rbRows' rbTree' work,
        (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT0 (insertDLLStep12 g)).Runs s u work
          (s.size + M.length + 2) ∧
        work ≤ M.length * (insertionRate * (2 * Nat.log2 (esAll.length + 1) + 3) + 56) + 2 ∧
        u.reg g.rRbRoot = root rbTree' ∧
        u.heap = rbRows' ∪ (chRows ∪ ptRows ∪ tickets) ∪ frame ∧
        rbRows'.Disjoint (chRows ∪ ptRows ∪ tickets) ∧ rbRows'.Disjoint frame ∧
        rbRows'.keys = names rbTree' ∧
        Stored (Barrier.projectN 8 rbRows') rbTree' ∧
        Separate rbTree' ∧ ExtraNil4 rbRows' ∧
        References (esAll.map ChunkEntry.addr).toFinset rbTree' ∧
        Disjoint (esAll.map ChunkEntry.addr).toFinset (names rbTree') ∧
        (contents id rbTree').WF (compareOn (chKey esAll)) ∧
        (contents id rbTree').toList = esAll.map (fun e => Word.ptr e.addr) ∧
        (∀ reg : Fin R, reg ≠ g.rRbRoot → reg ≠ g.rCurCh → reg ≠ g.rFlag → reg ≠ g.rT0 →
          (∀ i : Fin 17, reg ≠ g.rbBank i) → u.reg reg = s.reg reg) := by
  let payload := chRows ∪ ptRows ∪ tickets
  let ids := (esAll.map ChunkEntry.addr).toFinset
  have hndAll : (esAll.map ChunkEntry.addr).Nodup := hdll.keys_eq.2.1
  induction M with
  | nil =>
    intro L s rbRows rbTree heq hheap hdisRP hdisRF hrbK hst hsep hen href hdisIds hwf htoL hrb hcur hstop hnil hflag
    have hcurEq : s.reg g.rCurCh = stopW := by simpa [hstopW] using hcur
    have hfl1 : s.reg g.rFlag = .scalar 1 := by simp [hflag, hcurEq]
    have hbr : (Comparison.equal g.rFlag g.rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    have hLR : L ++ Rlist = esAll := by simpa using heq.symm
    exact ⟨s, rbRows, rbTree, 1,
      (Routine.while_done hbr).mono le_rfl (by omega), by simp, hrb, hheap, hdisRP, hdisRF,
      hrbK, hst, hsep, hen, href, hdisIds, hwf, hLR ▸ htoL, fun _ _ _ _ _ _ => rfl⟩
  | cons e rest ih =>
    intro L s rbRows rbTree heq hheap hdisRP hdisRF hrbK hst hsep hen href hdisIds hwf htoL hrb hcur hstop hnil hflag
    have hcurPtr : s.reg g.rCurCh = .ptr e.addr := by simpa using hcur
    have hneStop : s.reg g.rCurCh ≠ stopW := by
      rw [hcurPtr, hstopW]
      cases Rlist with
      | nil => intro h; cases h
      | cons r0 rs =>
        simp only [List.head?_cons, Option.elim_some]
        intro hEq
        have hEq' : e.addr = r0.addr := Word.ptr.inj hEq
        have hnd2 := hndAll
        rw [heq, List.map_append, List.map_append, List.map_cons, List.map_cons] at hnd2
        exact (List.nodup_append.mp hnd2).2.2 e.addr (List.mem_append_right _ (.head _)) r0.addr (.head _) hEq'
    have hfl0 : s.reg g.rFlag = .nil := by rw [hflag, ite_eq_right hneStop]
    have hbrLoop : (Comparison.equal g.rFlag g.rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    obtain ⟨hidsSub, htab, hc4P⟩ := payload_closed4_table (rbRows := rbRows) hdll htk hcl6
    have heMemAll : e ∈ esAll := by rw [heq]; exact List.mem_append_left _ (List.mem_append_right _ (.head _))
    have haIn : e.addr ∈ ids := List.mem_toFinset.mpr (List.mem_map_of_mem heMemAll)
    obtain ⟨s1, pE, rb1, hpData, step1, hs1Rb, hs1Heap, hdis1P, hdis1F, hrbK1, hst1, hsep1, href1, hdisIds1, hen1, hs1Keep⟩ :=
      rbInsertCall12_runs g (fun i => g.rbBank_ne_of_lt26 i 21 (by decide)) s hheap hdisRP hdisRF hdisPF
        hrbK hst hsep href hdisIds hen hidsSub htab hc4P hrb hcurPtr haIn
    -- Compute `chRows.lookup e.addr` and its next link `row 5` using `ChunkDLL12.split_append`
    have hsplit1 : esAll = (L ++ [e]) ++ (rest ++ Rlist) := by simpa [List.append_assoc] using heq
    obtain ⟨chL, chR, ptL, ptR, _, _, _, _, hchEq, _, _, _, hdllL, _, _, _, _⟩ :=
      (hsplit1 ▸ hdll).split_append
    rcases hdllL.ends with ⟨habs, _⟩ | ⟨_, _, eT, rE, _, hlastL, _, _, _, _, _, rdEL, _, rE5, _⟩
    · simp at habs
    have heTeq : eT = e := by simp at hlastL; exact hlastL.symm
    subst eT
    have hrdECh : chRows.lookup e.addr = some rE := by
      rw [hchEq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rdEL), rdEL]
    have heNotRb1 : e.addr ∉ rb1 := fun m =>
      hdis1P e.addr m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hrdECh)))))
    have hlkES1 : s1.heap.lookup e.addr = some rE := by
      rw [hs1Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hrdECh))))))),
        Finmap.lookup_union_right heNotRb1,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hrdECh))),
        Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hrdECh), hrdECh]
    let nextW := Option.elim (rest ++ Rlist).head? .nil (fun x => Word.ptr x.addr)
    have hs1Cur : s1.reg g.rCurCh = .ptr e.addr :=
      (hs1Keep g.rCurCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 21 (by decide)).symm)).trans hcurPtr
    let s2 := s1.put g.rCurCh nextW
    have ev2 : (ops [.read g.rCurCh 5 g.rCurCh] : Script R 12).exec s1 = some s2 := by
      simp [ops, Script.exec, Atom.exec, Store.put, hs1Cur, hlkES1, rE5, nextW, s2]
    have step2 := ((ops [.read g.rCurCh 5 g.rCurCh] : Script R 12).sound g.rT0 ev2).1
    have hcost2 : (ops [.read g.rCurCh 5 g.rCurCh] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
    let s3 := s2.put g.rFlag (if s2.reg g.rCurCh = s2.reg g.rStopCh then .scalar 1 else .nil)
    have step3 := setEqFlag12_runs g.rCurCh g.rStopCh g.rFlag g.rT0 s2
    have hbody : (insertDLLStep12 g).Runs s s3 _ _ :=
      Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2 step3)
    -- Prove new RB-tree `changed rbTree pE (chKey esAll)` has `WF` and `toList = ((L ++ [e]) ++ Rlist).map ptr`
    let rbTree1 := changed rbTree pE (chKey esAll)
    have hcont1 : contents id rbTree1 = (contents id rbTree).insert (compareOn (chKey esAll)) (.ptr e.addr) := by
      have h1 := contents_changed id (chKey esAll) rbTree pE
      simpa [rbTree1, hpData] using h1
    have hpwL_e_R : ((L.map (fun x => Word.ptr x.addr)) ++
        Word.ptr e.addr :: (Rlist.map (fun x => Word.ptr x.addr))).Pairwise (fun a b => chKey esAll a < chKey esAll b) := by
      have hsub : (L ++ e :: Rlist).Sublist esAll := by
        rw [heq]; simp [List.append_assoc]
      have hpwSub : ((L ++ e :: Rlist).map ChunkEntry.key).Pairwise (· < ·) := hpwAll.sublist (hsub.map _)
      have hkeyEq : ∀ x ∈ L ++ e :: Rlist, chKey esAll (.ptr x.addr) = x.key := fun x hx =>
        chKey_of_mem hndAll (hsub.subset hx)
      have hpwW : ((L ++ e :: Rlist).map (fun x => Word.ptr x.addr)).Pairwise (fun a b => chKey esAll a < chKey esAll b) := by
        rw [List.pairwise_map] at hpwSub ⊢
        exact hpwSub.imp_of_mem fun {x y} hx hy hlt => by rw [hkeyEq x hx, hkeyEq y hy]; exact hlt
      simpa [List.map_append, List.map_cons] using hpwW
    obtain ⟨hwf1, htoL1⟩ := rb_toList_insert hwf (by simpa [List.map_append] using htoL) hpwL_e_R
    rw [← hcont1] at hwf1 htoL1
    have htoL1' : (contents id rbTree1).toList = ((L ++ [e]) ++ Rlist).map (fun x => Word.ptr x.addr) := by
      simpa [List.map_append] using htoL1
    -- Size and depth bounds
    have hdep : rbTree.depth ≤ 2 * Nat.log2 (esAll.length + 1) + 2 := by
      refine rb_depth_le_of_toList hwf htoL ?_
      rw [List.length_map, List.length_append, heq, List.length_append, List.length_append]; omega
    have hszRb1 : rb1.keys.card = rbRows.keys.card + 1 := by
      rw [hrbK1, hrbK, names_card_eq_size hsep1, names_card_eq_size hsep,
        ← PrimaryRBTree.contents_size id rbTree1, ← PrimaryRBTree.contents_size id rbTree,
        RBNode.size_eq, RBNode.size_eq, htoL1', htoL]
      simp [List.length_map, List.length_append]; omega
    have hs1Sz : s1.size = s.size + 1 := by
      unfold PointerMachine.Store.size
      rw [hs1Heap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdis1F, hdisPF⟩), rows_union_card hdis1P,
        hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisRF, hdisPF⟩), rows_union_card hdisRP, hszRb1]
      omega
    have hs3Sz : s3.size = s.size + 1 := hs1Sz
    have hs3Keep : ∀ reg : Fin R, reg ≠ g.rRbRoot → reg ≠ g.rCurCh → reg ≠ g.rFlag → reg ≠ g.rT0 →
        (∀ i : Fin 17, reg ≠ g.rbBank i) → s3.reg reg = s.reg reg := by
      intro reg hRb hC hFl _ hB
      exact (Function.update_of_ne hFl ..).trans ((Function.update_of_ne hC ..).trans (hs1Keep reg hRb hB))
    have hs2Stop : s2.reg g.rStopCh = stopW :=
      (Function.update_of_ne (g.ne (by decide)) ..).trans
        ((hs1Keep g.rStopCh (g.ne (by decide)) (fun i => (g.rbBank_ne_of_lt26 i 22 (by decide)).symm)).trans hstop)
    have hs3Rb : s3.reg g.rRbRoot = root rbTree1 :=
      (Function.update_of_ne (g.ne (by decide)) ..).trans ((Function.update_of_ne (g.ne (by decide)) ..).trans hs1Rb)
    have hs3Cur : s3.reg g.rCurCh = nextW :=
      (Function.update_of_ne (g.ne (by decide : (21 : Fin 45) ≠ 43)) ..).trans (Function.update_self ..)
    have hs3Stop : s3.reg g.rStopCh = stopW := (Function.update_of_ne (g.ne (by decide)) ..).trans hs2Stop
    have hs3Nil : s3.reg g.rNil = .nil :=
      (hs3Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 4 (by decide)).symm)).trans hnil
    have hs3Flag : s3.reg g.rFlag = if s3.reg g.rCurCh = stopW then .scalar 1 else .nil := by
      rw [hs3Cur]; simp only [s3, Store.put, Function.update_self, hs2Stop]; simp [s2, Store.put]
    obtain ⟨u, rbF, rbTreeF, wT, hrunT, hwT, huRb, huHeap, hdisFP, hdisFF, hrbKF, hstF, hsepF, henF,
        hrefF, hdisIdsF, hwfF, htoLF, huKeep⟩ :=
      ih (L ++ [e]) s3 rb1 rbTree1 (by simpa [List.append_assoc] using heq) hs1Heap hdis1P hdis1F
        hrbK1 hst1 hsep1 hen1 href1 hdisIds1 hwf1 htoL1' hs3Rb hs3Cur hs3Stop hs3Nil hs3Flag
    have hbody' : (insertDLLStep12 g).Runs s s3
        (insertionRate * (2 * Nat.log2 (esAll.length + 1) + 3) + 54) (s.size + 2) := by
      refine hbody.mono ?_ (by change max (s.size + 2) (max s1.size s1.size) ≤ _; rw [hs1Sz]; omega)
      have hmul : insertionRate * (rbTree.depth + 1) ≤ insertionRate * (2 * Nat.log2 (esAll.length + 1) + 3) :=
        Nat.mul_le_mul_left insertionRate (by omega)
      omega
    have hloop := Routine.while_step hbrLoop hbody' hrunT
    refine ⟨u, rbF, rbTreeF, _,
      hloop.mono le_rfl (by simp only [List.length_cons]; rw [hs3Sz]; omega),
      ?_, huRb, huHeap, hdisFP, hdisFF, hrbKF, hstF, hsepF, henF, hrefF, hdisIdsF, hwfF, htoLF,
      fun reg hRb hC hFl h0 hB => (huKeep reg hRb hC hFl h0 hB).trans (hs3Keep reg hRb hC hFl h0 hB)⟩
    have hsucc := Nat.succ_mul rest.length (insertionRate * (2 * Nat.log2 (esAll.length + 1) + 3) + 56)
    rw [List.length_cons, hsucc]; omega

theorem insertDLLIntoRB12_runs {R : ℕ} (g : ChunkRegs R)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows tickets rbRows frame : Rows 12} {dllH dllT stopW : Word}
    {esAll L M Rlist : List ChunkEntry} {rbTree : Tree}
    (s : PointerMachine.Store R 12)
    (heq : esAll = L ++ M ++ Rlist)
    (hdisPF : (chRows ∪ ptRows ∪ tickets).Disjoint frame)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil dllH dllT esAll)
    (htk : ∀ e ∈ esAll, ∀ p ∈ e.pts, tkAddr (tag p) ∈ tickets.keys)
    (hcl6 : Closed6 tickets.keys tickets)
    (hpwAll : (esAll.map ChunkEntry.key).Pairwise (· < ·))
    (hstopW : stopW = Option.elim Rlist.head? .nil (fun e => .ptr e.addr))
    (hheap : s.heap = rbRows ∪ (chRows ∪ ptRows ∪ tickets) ∪ frame)
    (hdisRP : rbRows.Disjoint (chRows ∪ ptRows ∪ tickets)) (hdisRF : rbRows.Disjoint frame)
    (hrbK : rbRows.keys = names rbTree)
    (hst : Stored (Barrier.projectN 8 rbRows) rbTree)
    (hsep : Separate rbTree) (hen : ExtraNil4 rbRows)
    (href : References (esAll.map ChunkEntry.addr).toFinset rbTree)
    (hdisIds : Disjoint (esAll.map ChunkEntry.addr).toFinset (names rbTree))
    (hwf : (contents id rbTree).WF (compareOn (chKey esAll)))
    (htoL : (contents id rbTree).toList = (L ++ Rlist).map (fun e => Word.ptr e.addr))
    (hrb : s.reg g.rRbRoot = root rbTree)
    (hcur : s.reg g.rCurCh = Option.elim (M ++ Rlist).head? .nil (fun e => .ptr e.addr))
    (hstop : s.reg g.rStopCh = stopW) (hnil : s.reg g.rNil = .nil) :
    ∃ u rbRows' rbTree' work,
      (insertDLLIntoRB12 g).Runs s u work (s.size + M.length + 2) ∧
      work ≤ M.length * (insertionRate * (2 * Nat.log2 (esAll.length + 1) + 3) + 56) + 6 ∧
      u.reg g.rRbRoot = root rbTree' ∧
      u.heap = rbRows' ∪ (chRows ∪ ptRows ∪ tickets) ∪ frame ∧
      rbRows'.Disjoint (chRows ∪ ptRows ∪ tickets) ∧ rbRows'.Disjoint frame ∧
      rbRows'.keys = names rbTree' ∧
      Stored (Barrier.projectN 8 rbRows') rbTree' ∧
      Separate rbTree' ∧ ExtraNil4 rbRows' ∧
      References (esAll.map ChunkEntry.addr).toFinset rbTree' ∧
      Disjoint (esAll.map ChunkEntry.addr).toFinset (names rbTree') ∧
      (contents id rbTree').WF (compareOn (chKey esAll)) ∧
      (contents id rbTree').toList = esAll.map (fun e => Word.ptr e.addr) ∧
      (∀ reg : Fin R, reg ≠ g.rRbRoot → reg ≠ g.rCurCh → reg ≠ g.rFlag → reg ≠ g.rT0 →
        (∀ i : Fin 17, reg ≠ g.rbBank i) → u.reg reg = s.reg reg) := by
  let s1 := s.put g.rFlag (if s.reg g.rCurCh = s.reg g.rStopCh then .scalar 1 else .nil)
  have step1 := setEqFlag12_runs g.rCurCh g.rStopCh g.rFlag g.rT0 s
  have hs1Keep : ∀ reg : Fin R, reg ≠ g.rFlag → s1.reg reg = s.reg reg := fun reg h => Function.update_of_ne h ..
  obtain ⟨u, rbRows', rbTree', wL, hrunL, hwL, huRb, huHeap, hdisRP', hdisRF', hrbK', hst', hsep', hen',
      href', hdisIds', hwf', htoL', huKeep⟩ :=
    insertDLLLoop_runs g hdisPF hdll htk hcl6 hpwAll Rlist hstopW M L s1 rbRows rbTree heq
      hheap hdisRP hdisRF hrbK hst hsep hen href hdisIds hwf htoL
      ((hs1Keep g.rRbRoot (g.ne (by decide))).trans hrb)
      ((hs1Keep g.rCurCh (g.ne (by decide))).trans hcur)
      ((hs1Keep g.rStopCh (g.ne (by decide))).trans hstop)
      ((hs1Keep g.rNil (g.ne (by decide))).trans hnil)
      (by simp [s1, Store.put, hstop, Function.update_of_ne (g.ne (by decide : (21 : Fin 45) ≠ 43))])
  have hfull : (insertDLLIntoRB12 g).Runs s u _ _ := Routine.seq_runs g.rT0 step1 hrunL
  exact ⟨u, rbRows', rbTree', _,
    hfull.mono le_rfl (by change max s.size (s.size + M.length + 2) ≤ _; omega),
    by omega, huRb, huHeap, hdisRP', hdisRF', hrbK', hst', hsep', hen', href', hdisIds', hwf', htoL',
    fun reg hRb hC hFl h0 hB => (huKeep reg hRb hC hFl h0 hB).trans (hs1Keep reg hFl)⟩

/-- Pack read-only `PointList12` at `g.rSrc` into a fresh `ChunkTreeRep12` at
`(g.rRbRoot, g.rDllH, g.rDllT)` and emit `RecordKeys.describe none none ...`
reports into `callRows` with head at `g.rRepH`. -/
def packAndBuild12 {R : ℕ} (g : ChunkRegs R) : Routine R 12 :=
  let toPack : Script R 12 := ops [.assignment (.copy g.rSrc g.packRegs.rSrc)]
  let prepRB : Script R 12 := ops [
    .assignment (.clear g.rRbRoot),
    .assignment (.copy g.rNewH g.rDllH),
    .assignment (.copy g.rNewT g.rDllT),
    .assignment (.copy g.rNewH g.rCurCh),
    .assignment (.clear g.rStopCh)]
  let prepDesc : Script R 12 := ops [
    .assignment (.copy g.rDllH g.rCurCh),
    .assignment (.clear g.rStopCh),
    .assignment (.clear g.rLeftTk),
    .assignment (.clear g.rRightTk)]
  .seq g.rT0 (toPack.code g.rT0)
    (.seq g.rT0 (packPtList12 g.packRegs)
      (.seq g.rT0 (prepRB.code g.rT0)
        (.seq g.rT0 (insertDLLIntoRB12 g)
          (.seq g.rT0 (prepDesc.code g.rT0)
            (buildDescribe12 g.callRegs)))))

theorem packAndBuild12_runs {R : ℕ} (g : ChunkRegs R)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets callRows restFrame : Rows 12} {order : List ℕ}
    {xs : List Point} {h : ℕ} (hpos : 0 < h)
    (hheap : s.heap = callRows ∪ (tickets ∪ restFrame))
    (hdisCT : callRows.Disjoint tickets) (hdisCF : callRows.Disjoint restFrame) (hdisTF : tickets.Disjoint restFrame)
    (hcl6 : Closed6 tickets.keys tickets)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hxsIn : ∀ q ∈ xs, tag q ∈ lineSet)
    (hord : (xs.map Prod.fst).Pairwise (· < ·))
    (hsrc : PointList12 tkAddr tag (tickets ∪ restFrame) (s.reg g.rSrc) xs)
    (hpool : CallPool12 tickets callRows (s.reg g.rAr) order)
    (hHreg : s.reg g.rH = .scalar (h : ℝ)) (hnil : s.reg g.rNil = .nil) :
    let cs := packList h xs
    ∃ t ownRows callRows' order' work,
      (packAndBuild12 g).Runs s t work (s.size + 6 * xs.length + 3 * cs.length + 4) ∧
      work ≤ 315 * xs.length + cs.length * (insertionRate * (2 * Nat.log2 (cs.length + 1) + 3) + 250) + 100 ∧
      t.heap = ownRows ∪ callRows' ∪ (tickets ∪ restFrame) ∧
      ownRows.Disjoint callRows' ∧ ownRows.Disjoint (tickets ∪ restFrame) ∧ callRows'.Disjoint (tickets ∪ restFrame) ∧
      ChunkTreeRep12 tkAddr tag tickets.keys (t.reg g.rRbRoot) (t.reg g.rDllH) (t.reg g.rDllT) cs ownRows ∧
      CallPool12 tickets callRows' (t.reg g.rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + 3 * (xs.length + cs.length) ∧
      (∀ i row, callRows.lookup i = some row → callRows'.lookup i = some row) ∧
      ReportListOwned12 tkAddr lineSet tag tickets callRows' (t.reg g.rRepH)
        ((Sentinels.Symbolic.RecordKeys.describe none none (cs.map (List.map (Row.ofPoint tag)))).ret) ∧
      (∀ reg : Fin R, (∀ i : Fin 45, reg ≠ g.reg i) → t.reg reg = s.reg reg) ∧
      t.reg g.rH = .scalar (h : ℝ) ∧ t.reg g.rNil = .nil ∧
      t.reg g.rGoneH = s.reg g.rGoneH ∧ t.reg g.rGoneT = s.reg g.rGoneT := by
  dsimp only
  -- Step 1: copy `g.rSrc → g.packRegs.rSrc`
  let s1 := s.put g.packRegs.rSrc (s.reg g.rSrc)
  have ev1 : (ops [.assignment (.copy g.rSrc g.packRegs.rSrc)] : Script R 12).exec s = some s1 := rfl
  have step1 := ((ops [.assignment (.copy g.rSrc g.packRegs.rSrc)] : Script R 12).sound g.rT0 ev1).1
  have hcost1 : (ops [.assignment (.copy g.rSrc g.packRegs.rSrc)] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  -- Step 2: `packPtList12 g.packRegs` on `frame = callRows ∪ (tickets ∪ restFrame)`
  have hdisC_TF : callRows.Disjoint (tickets ∪ restFrame) := rows_disjoint_union_right.mpr ⟨hdisCT, hdisCF⟩
  have hsrcAll : PointList12 tkAddr tag (callRows ∪ (tickets ∪ restFrame)) (s1.reg g.packRegs.rSrc) xs := by
    rw [show s1.reg g.packRegs.rSrc = s.reg g.rSrc from Function.update_self ..]
    exact hsrc.mono fun i row rd => by
      have hnC : i ∉ callRows := fun m => hdisC_TF i m (Finmap.mem_of_lookup_eq_some rd)
      rw [Finmap.lookup_union_right hnC, rd]
  have htkAll : ∀ q ∈ xs, PointAt12 (callRows ∪ (tickets ∪ restFrame)) (tkAddr (tag q)) (Row.ofPoint tag q) := by
    intro q hq
    obtain ⟨tkRow, rdTk, hrest⟩ := htkPts q (hxsIn q hq)
    have hmemT : tkAddr (tag q) ∈ tickets := Finmap.mem_of_lookup_eq_some rdTk
    have hnC : tkAddr (tag q) ∉ callRows := fun m => hdisCT _ m hmemT
    exact ⟨tkRow, by rw [Finmap.lookup_union_right hnC, Finmap.lookup_union_left hmemT, rdTk], hrest⟩
  have hs1H : s1.reg g.packRegs.rH = .scalar (h : ℝ) := by
    change Function.update s.reg (g.reg 26) (s.reg g.rSrc) (g.reg 3) = _
    rw [Function.update_of_ne (g.ne (by decide : (3 : Fin 45) ≠ 26))]; exact hHreg
  have hs1Nil : s1.reg g.packRegs.rNil = .nil := by
    change Function.update s.reg (g.reg 26) (s.reg g.rSrc) (g.reg 4) = _
    rw [Function.update_of_ne (g.ne (by decide : (4 : Fin 45) ≠ 26))]; exact hnil
  obtain ⟨s2, chRows, ptRows, es, wPack, step2, hwPack, hs2HeapRaw, hdisCP, hdisOwn_All, hesEq, hdll, hs2H, hs2Nil, hs2Keep⟩ :=
    packPtList12_runs g.packRegs s1 hpos (show s1.heap = callRows ∪ (tickets ∪ restFrame) from hheap)
      hsrcAll htkAll hs1H hs1Nil
  -- Step 3: `prepRB`
  let prepRB : Script R 12 := ops [
    .assignment (.clear g.rRbRoot),
    .assignment (.copy g.rNewH g.rDllH),
    .assignment (.copy g.rNewT g.rDllT),
    .assignment (.copy g.rNewH g.rCurCh),
    .assignment (.clear g.rStopCh)]
  let s3 := ((((s2.put g.rRbRoot .nil).put g.rDllH (s2.reg g.rNewH)).put g.rDllT (s2.reg g.rNewT)).put
    g.rCurCh (s2.reg g.rNewH)).put g.rStopCh .nil
  have ev3 : prepRB.exec s2 = some s3 := by
    have h1 : Function.update s2.reg g.rRbRoot .nil g.rNewH = s2.reg g.rNewH :=
      Function.update_of_ne (g.ne (by decide : (17 : Fin 45) ≠ 0)) ..
    have h2 : Function.update (Function.update s2.reg g.rRbRoot .nil) g.rDllH (s2.reg g.rNewH) g.rNewT = s2.reg g.rNewT := by
      rw [Function.update_of_ne (g.ne (by decide : (18 : Fin 45) ≠ 1)),
          Function.update_of_ne (g.ne (by decide : (18 : Fin 45) ≠ 0))]
    have h3 : Function.update (Function.update (Function.update s2.reg g.rRbRoot .nil) g.rDllH (s2.reg g.rNewH))
        g.rDllT (s2.reg g.rNewT) g.rNewH = s2.reg g.rNewH := by
      rw [Function.update_of_ne (g.ne (by decide : (17 : Fin 45) ≠ 2)),
          Function.update_of_ne (g.ne (by decide : (17 : Fin 45) ≠ 1)),
          Function.update_of_ne (g.ne (by decide : (17 : Fin 45) ≠ 0))]
    simp [prepRB, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h1, h2, h3, s3]
  have step3 := (prepRB.sound g.rT0 ev3).1
  have hcost3 : prepRB.cost ≤ 10 := by simp [prepRB, ops, Script.cost]
  -- Establish `es` ordering and ticket membership
  have hflatEq : es.flatMap ChunkEntry.pts = xs := by
    rw [List.flatMap_def, hesEq]
    exact (Chunks.pack h hpos xs).1
  have hpwEs : (es.map ChunkEntry.key).Pairwise (· < ·) := (pairwise_x_chunks (hflatEq.symm ▸ hord)).1
  have htkEs : ∀ e ∈ es, ∀ p ∈ e.pts, tkAddr (tag p) ∈ tickets.keys := by
    intro e he p hp
    have hpXs : p ∈ xs := hflatEq ▸ List.mem_flatMap.mpr ⟨e, he, hp⟩
    obtain ⟨_, rdTk, _⟩ := htkPts p (hxsIn p hpXs)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdTk)
  -- Repartition `s3.heap = ∅ ∪ (chRows ∪ ptRows ∪ tickets) ∪ (callRows ∪ restFrame)` for `insertDLLIntoRB12`
  have hdisCh_T : chRows.Disjoint tickets := fun i h1 h2 =>
    hdisOwn_All i (Finmap.mem_union.mpr (.inl h1)) (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2))))
  have hdisPt_T : ptRows.Disjoint tickets := fun i h1 h2 =>
    hdisOwn_All i (Finmap.mem_union.mpr (.inr h1)) (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2))))
  have hdisCh_C : chRows.Disjoint callRows := fun i h1 h2 =>
    hdisOwn_All i (Finmap.mem_union.mpr (.inl h1)) (Finmap.mem_union.mpr (.inl h2))
  have hdisPt_C : ptRows.Disjoint callRows := fun i h1 h2 =>
    hdisOwn_All i (Finmap.mem_union.mpr (.inr h1)) (Finmap.mem_union.mpr (.inl h2))
  have hdisCh_F : chRows.Disjoint restFrame := fun i h1 h2 =>
    hdisOwn_All i (Finmap.mem_union.mpr (.inl h1)) (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))
  have hdisPt_F : ptRows.Disjoint restFrame := fun i h1 h2 =>
    hdisOwn_All i (Finmap.mem_union.mpr (.inr h1)) (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2))))
  have hdisPay_CF : (chRows ∪ ptRows ∪ tickets).Disjoint (callRows ∪ restFrame) :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisCh_C, hdisPt_C⟩, rows_disjoint_comm hdisCT⟩,
       rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisCh_F, hdisPt_F⟩, hdisTF⟩⟩
  have hs3HeapRB : s3.heap = (∅ : Rows 12) ∪ (chRows ∪ ptRows ∪ tickets) ∪ (callRows ∪ restFrame) := by
    change s2.heap = _; rw [hs2HeapRaw]
    apply Finmap.ext_lookup; intro i
    simp only [Finmap.empty_union]
    by_cases hcp : i ∈ chRows ∪ ptRows
    · rw [Finmap.lookup_union_left hcp, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcp)),
        Finmap.lookup_union_left hcp]
    · rw [Finmap.lookup_union_right hcp]
      by_cases ht : i ∈ tickets
      · have hnC : i ∉ callRows := fun m => hdisCT i m ht
        rw [Finmap.lookup_union_right hnC, Finmap.lookup_union_left ht,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr ht)), Finmap.lookup_union_right hcp]
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hcp ht)]
        by_cases hc : i ∈ callRows
        · rw [Finmap.lookup_union_left hc, Finmap.lookup_union_left hc]
        · rw [Finmap.lookup_union_right hc, Finmap.lookup_union_right ht, Finmap.lookup_union_right hc]
  have hs3Keep2 : ∀ reg : Fin R, reg ≠ g.rRbRoot → reg ≠ g.rDllH → reg ≠ g.rDllT → reg ≠ g.rCurCh →
      reg ≠ g.rStopCh → s3.reg reg = s2.reg reg := fun reg h0 h1 h2 h21 h22 => by
    simp [s3, Store.put, Function.update_of_ne h22, Function.update_of_ne h21, Function.update_of_ne h2,
      Function.update_of_ne h1, Function.update_of_ne h0]
  have hs2KeepOut : ∀ j : Fin 45, (∀ k : Fin 18, j ≠ ChunkRegs.packIdx k) → s2.reg (g.reg j) = s.reg (g.reg j) := by
    intro j hj
    have h1 : s2.reg (g.reg j) = s1.reg (g.reg j) := hs2Keep (g.reg j) fun k => g.ne (hj k)
    have h26 : j ≠ 26 := hj 0
    exact h1.trans (Function.update_of_ne (g.ne h26) ..)
  have hs3Rb : s3.reg g.rRbRoot = root .nil := by
    simp [s3, Store.put, root, Function.update_of_ne (g.ne (by decide : (0 : Fin 45) ≠ 22)),
      Function.update_of_ne (g.ne (by decide : (0 : Fin 45) ≠ 21)),
      Function.update_of_ne (g.ne (by decide : (0 : Fin 45) ≠ 2)),
      Function.update_of_ne (g.ne (by decide : (0 : Fin 45) ≠ 1))]
  have hs3DllH : s3.reg g.rDllH = s2.reg g.rNewH := by
    simp [s3, Store.put, Function.update_of_ne (g.ne (by decide : (1 : Fin 45) ≠ 22)),
      Function.update_of_ne (g.ne (by decide : (1 : Fin 45) ≠ 21)),
      Function.update_of_ne (g.ne (by decide : (1 : Fin 45) ≠ 2))]
  have hs3DllT : s3.reg g.rDllT = s2.reg g.rNewT := by
    simp [s3, Store.put, Function.update_of_ne (g.ne (by decide : (2 : Fin 45) ≠ 22)),
      Function.update_of_ne (g.ne (by decide : (2 : Fin 45) ≠ 21))]
  have hs3Cur : s3.reg g.rCurCh = Option.elim (es ++ []).head? .nil (fun e => .ptr e.addr) := by
    have h1 : s3.reg g.rCurCh = s2.reg g.rNewH := by
      simp [s3, Store.put, Function.update_of_ne (g.ne (by decide : (21 : Fin 45) ≠ 22))]
    rw [h1]; rcases hdll.ends with ⟨rfl, _, _, hH, _⟩ | ⟨eH, _, _, _, hhd, _, hH, _⟩
    · exact hH
    · simp only [List.append_nil, hhd, Option.elim_some]; exact hH
  have hs3Stop : s3.reg g.rStopCh = .nil := Function.update_self ..
  have hs3Nil : s3.reg g.rNil = .nil :=
    (hs3Keep2 g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs2Nil
  -- Step 4: `insertDLLIntoRB12 g`
  obtain ⟨s4, rbRows, rbTree, wIns, step4, hwIns, hs4Rb, hs4HeapRB, hdisR_Pay, hdisR_CF, hrbK, hstRB, hsepRB,
      henRB, hrefRB, hdisIdsRB, hwfRB, htoLRB, hs4Keep⟩ :=
    insertDLLIntoRB12_runs g s3 (L := []) (M := es) (Rlist := []) (by simp)
      hdisPay_CF hdll htkEs hcl6 hpwEs rfl
      hs3HeapRB (fun _ h _ => Finmap.notMem_empty h) (fun _ h _ => Finmap.notMem_empty h)
      (by simp [names]) .nil trivial (fun _ _ rd => by simp at rd) trivial (by simp [names])
      (RBNode.WF_iff.mpr ⟨trivial, ⟨.black, 0, .nil⟩⟩) rfl hs3Rb hs3Cur hs3Stop hs3Nil
  -- Step 5: `prepDesc` + `buildDescribe12 g.callRegs`
  let prepDesc : Script R 12 := ops [
    .assignment (.copy g.rDllH g.rCurCh),
    .assignment (.clear g.rStopCh),
    .assignment (.clear g.rLeftTk),
    .assignment (.clear g.rRightTk)]
  let s5 := (((s4.put g.rCurCh (s4.reg g.rDllH)).put g.rStopCh .nil).put g.rLeftTk .nil).put g.rRightTk .nil
  have ev5 : prepDesc.exec s4 = some s5 := rfl
  have step5 := (prepDesc.sound g.rT0 ev5).1
  have hcost5 : prepDesc.cost ≤ 8 := by simp [prepDesc, ops, Script.cost]
  let ownRows := rbRows ∪ chRows ∪ ptRows
  have hdisR_Ch : rbRows.Disjoint chRows := fun i h1 h2 => hdisR_Pay i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))
  have hdisR_Pt : rbRows.Disjoint ptRows := fun i h1 h2 => hdisR_Pay i h1 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2))))
  have hdisR_Tk : rbRows.Disjoint tickets := fun i h1 h2 => hdisR_Pay i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisR_Call : rbRows.Disjoint callRows := fun i h1 h2 => hdisR_CF i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisR_Rest : rbRows.Disjoint restFrame := fun i h1 h2 => hdisR_CF i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisOwn_Call : ownRows.Disjoint callRows :=
    rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisR_Call, hdisCh_C⟩, hdisPt_C⟩
  have hdisOwn_TF : ownRows.Disjoint (tickets ∪ restFrame) :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisR_Tk, hdisCh_T⟩, hdisPt_T⟩,
       rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisR_Rest, hdisCh_F⟩, hdisPt_F⟩⟩
  have hdisCall_OwnTF : callRows.Disjoint (ownRows ∪ (tickets ∪ restFrame)) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisOwn_Call, hdisC_TF⟩
  have hs5HeapCall : s5.heap = callRows ∪ (ownRows ∪ (tickets ∪ restFrame)) := by
    change s4.heap = _; rw [hs4HeapRB]
    apply Finmap.ext_lookup; intro i
    by_cases hc : i ∈ callRows
    · have hnr : i ∉ rbRows := fun m => hdisR_Call i m hc
      have hnp : i ∉ chRows ∪ ptRows ∪ tickets := fun m => hdisPay_CF i m (Finmap.mem_union.mpr (.inl hc))
      rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnr hnp),
        Finmap.lookup_union_left hc, Finmap.lookup_union_left hc]
    · rw [Finmap.lookup_union_right hc]
      by_cases hr : i ∈ rbRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hr)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr]
      · by_cases hch : i ∈ chRows
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hch)))))),
            Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hch)),
            Finmap.lookup_union_left hch,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hch)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hch)), Finmap.lookup_union_right hr]
        · by_cases hpt : i ∈ ptRows
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hpt)))))),
              Finmap.lookup_union_right hr, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpt)),
              Finmap.lookup_union_right hch,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpt)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr hch)]
          · have hnOwn : i ∉ ownRows := fun m =>
              (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim hr hch) hpt
            rw [Finmap.lookup_union_right hnOwn]
            by_cases ht : i ∈ tickets
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr ht)))),
                Finmap.lookup_union_right hr, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hch hpt),
                Finmap.lookup_union_left ht]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hr fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hch hpt) ht),
                Finmap.lookup_union_right hc, Finmap.lookup_union_right ht]
  have hs4DllH : s4.reg g.rDllH = s2.reg g.rNewH :=
    (hs4Keep g.rDllH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (fun i => (g.rbBank_ne_of_lt26 i 1 (by decide)).symm)).trans hs3DllH
  have hs4DllT : s4.reg g.rDllT = s2.reg g.rNewT :=
    (hs4Keep g.rDllT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (fun i => (g.rbBank_ne_of_lt26 i 2 (by decide)).symm)).trans hs3DllT
  have htreeRep : ChunkTreeRep12 tkAddr tag tickets.keys (s4.reg g.rRbRoot) (s4.reg g.rDllH) (s4.reg g.rDllT)
      (packList h xs) ownRows :=
    ⟨rbRows, chRows, ptRows, rbTree, es, rfl, hdisR_Ch, hdisR_Pt, hdisCP, hesEq.symm, htkEs, hpwEs,
      hs4DllH.symm ▸ hs4DllT.symm ▸ hdll, hs4Rb, hrbK, hstRB, hsepRB, henRB, hrefRB, hdisIdsRB, hwfRB, htoLRB⟩
  have htkSub : ∀ i row, tickets.lookup i = some row → (ownRows ∪ (tickets ∪ restFrame)).lookup i = some row := by
    intro i row rd
    have hmT : i ∈ tickets := Finmap.mem_of_lookup_eq_some rd
    have hnOwn : i ∉ ownRows := fun m => hdisOwn_TF i m (Finmap.mem_union.mpr (.inl hmT))
    rw [Finmap.lookup_union_right hnOwn, Finmap.lookup_union_left hmT, rd]
  have hs5Keep4 : ∀ reg : Fin R, reg ≠ g.rCurCh → reg ≠ g.rStopCh → reg ≠ g.rLeftTk → reg ≠ g.rRightTk →
      s5.reg reg = s4.reg reg := fun reg h21 h22 h24 h25 => by
    simp [s5, Store.put, Function.update_of_ne h25, Function.update_of_ne h24,
      Function.update_of_ne h22, Function.update_of_ne h21]
  have hs5Ar : s5.reg g.callRegs.rAr = s.reg g.rAr :=
    (hs5Keep4 g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs4Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 5 (by decide)).symm)).trans
        ((hs3Keep2 g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
          (hs2KeepOut 5 (by decide))))
  have hs5Nil : s5.reg g.callRegs.rNil = .nil :=
    (hs5Keep4 g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs4Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (fun i => (g.rbBank_ne_of_lt26 i 4 (by decide)).symm)).trans hs3Nil)
  have hs5Stop : s5.reg g.callRegs.rStopCh = .nil := by
    change s5.reg g.rStopCh = .nil
    simp [s5, Store.put, Function.update_of_ne (g.ne (by decide : (22 : Fin 45) ≠ 25)),
      Function.update_of_ne (g.ne (by decide : (22 : Fin 45) ≠ 24))]
  have hs5Left : s5.reg g.callRegs.rDLeft = .nil := by
    change s5.reg g.rLeftTk = .nil
    simp [s5, Store.put, Function.update_of_ne (g.ne (by decide : (24 : Fin 45) ≠ 25))]
  have hs5Right : s5.reg g.callRegs.rDRight = .nil := Function.update_self ..
  have hs5Cur : s5.reg g.callRegs.rCurCh = (if es = [] then .nil else s2.reg g.rNewH) := by
    have h1 : s5.reg g.rCurCh = s2.reg g.rNewH := by
      simp only [s5, Store.put, Function.update_of_ne (g.ne (by decide : (21 : Fin 45) ≠ 25)),
        Function.update_of_ne (g.ne (by decide : (21 : Fin 45) ≠ 24)),
        Function.update_of_ne (g.ne (by decide : (21 : Fin 45) ≠ 22)), Function.update_self]
      exact hs4DllH
    rw [show g.callRegs.rCurCh = g.rCurCh from rfl, h1]
    cases es with
    | nil => obtain ⟨_, _, hH, _⟩ := hdll; exact hH
    | cons _ _ => rfl
  have hslice : ChunkSlice12 tkAddr tag (ownRows ∪ (tickets ∪ restFrame)) .nil (s5.reg g.callRegs.rCurCh) (packList h xs) := by
    rw [hs5Cur, ← hesEq]
    refine (hdll.slice_self hdisCP (fun _ h => by cases h)).mono fun i row rd => ?_
    have hmCP : i ∈ chRows ∪ ptRows := Finmap.mem_of_lookup_eq_some rd
    have hnr : i ∉ rbRows := fun m => (Finmap.mem_union.mp hmCP).elim (hdisR_Ch i m) (hdisR_Pt i m)
    rw [Finmap.lookup_union_left (show i ∈ ownRows from by
      rcases Finmap.mem_union.mp hmCP with h1 | h2
      · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))
      · exact Finmap.mem_union.mpr (.inr h2))]
    rcases Finmap.mem_union.mp hmCP with h1 | h2
    · rw [Finmap.lookup_union_left h1] at rd
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h1)), Finmap.lookup_union_right hnr, rd]
    · have hnch : i ∉ chRows := fun m => hdisCP i m h2
      rw [Finmap.lookup_union_right hnch] at rd
      rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnr hnch), rd]
  have hcsIn : ∀ c ∈ packList h xs, ∀ p ∈ c, tag p ∈ lineSet := fun c hc p hp =>
    hxsIn p (hflatEq ▸ List.mem_flatMap.mpr (by
      rw [← hesEq] at hc; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc; exact ⟨e, he, hp⟩))
  obtain ⟨s6, callRows', order', wDesc, step6, hwDesc, hs6HeapCall, hdis6Call, hpool', hcardC', hpresC, hreps, hs6Keep⟩ :=
    buildDescribe12_runs g.callRegs s5 (l := none) (r := none) hs5HeapCall hdisCall_OwnTF htkSub htkPts
      (hs5Ar.symm ▸ hpool) hs5Nil hs5Stop hslice hcsIn (fun _ h => by cases h) (fun _ h => by cases h)
      hs5Left hs5Right
  have hfull : (packAndBuild12 g).Runs s s6 _ _ :=
    Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2
      (Routine.seq_runs g.rT0 step3 (Routine.seq_runs g.rT0 step4 (Routine.seq_runs g.rT0 step5 step6))))
  -- Reassemble final heap & register preservation
  have htotPts : totalPts (packList h xs) = xs.length := by
    rw [← hesEq]; unfold totalPts
    rw [← List.length_flatten, ← List.flatMap_def, hflatEq]
  have hcsLen : (packList h xs).length = es.length := by rw [← hesEq, List.length_map]
  have hsz2Le : s2.size ≤ s.size + 2 * xs.length + 1 := step2.output_size
  have hsz4Le : s4.size ≤ s.size + 3 * xs.length + 3 := by
    have h1 := step4.output_size
    have hle : es.length ≤ xs.length := by
      have := ChunkDLL12.len_le_totalPts es; rw [hesEq, htotPts] at this; exact this
    have hsz3 : s3.size = s2.size := rfl
    omega
  have hdisOwn_Call' : ownRows.Disjoint callRows' := fun i h1 h2 =>
    hdis6Call i h2 (Finmap.mem_union.mpr (.inl h1))
  have hdisCall'_TF : callRows'.Disjoint (tickets ∪ restFrame) := fun i h1 h2 =>
    hdis6Call i h1 (Finmap.mem_union.mpr (.inr h2))
  have hs6Heap : s6.heap = ownRows ∪ callRows' ∪ (tickets ∪ restFrame) := by
    rw [hs6HeapCall, ← rows_union_assoc callRows' ownRows (tickets ∪ restFrame),
      rows_union_comm (rows_disjoint_comm hdisOwn_Call')]
  have hkeepCall : ∀ j : Fin 45, (∀ k : Fin 27, j ≠ ChunkRegs.callIdx k) → s6.reg (g.reg j) = s5.reg (g.reg j) := by
    intro j hj
    exact hs6Keep (g.reg j)
      (g.ne (hj 1)) (g.ne (hj 2)) (g.ne (hj 4)) (g.ne (hj 6)) (g.ne (hj 7))
      (g.ne (hj 8)) (g.ne (hj 9)) (g.ne (hj 10)) (g.ne (hj 11)) (g.ne (hj 12))
      (g.ne (hj 13)) (g.ne (hj 14)) (g.ne (hj 15)) (g.ne (hj 16)) (g.ne (hj 17))
      (g.ne (hj 18)) (g.ne (hj 19)) (g.ne (hj 20)) (g.ne (hj 21)) (g.ne (hj 22))
      (g.ne (hj 23)) (g.ne (hj 24)) (g.ne (hj 25)) (g.ne (hj 26))
  have hs6Rb : s6.reg g.rRbRoot = s4.reg g.rRbRoot :=
    (hkeepCall 0 (by decide)).trans (hs5Keep4 g.rRbRoot (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
  have hs6DllH : s6.reg g.rDllH = s4.reg g.rDllH :=
    (hkeepCall 1 (by decide)).trans (hs5Keep4 g.rDllH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
  have hs6DllT : s6.reg g.rDllT = s4.reg g.rDllT :=
    (hkeepCall 2 (by decide)).trans (hs5Keep4 g.rDllT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
  refine ⟨s6, ownRows, callRows', order', _,
    hfull.mono le_rfl (by
      have hsz1 : s1.size = s.size := rfl
      have hsz3 : s3.size = s2.size := rfl
      have hsz5 : s5.size = s4.size := rfl
      rw [htotPts] at step6
      have hle : es.length ≤ xs.length := by
        have := ChunkDLL12.len_le_totalPts es; rw [hesEq, htotPts] at this; exact this
      omega),
    by
      rw [htotPts] at hwDesc; rw [← hcsLen] at hwIns
      have hmul : (packList h xs).length * (insertionRate * (2 * ((packList h xs).length + 1).log2 + 3) + 56) +
          190 * (packList h xs).length ≤
          (packList h xs).length * (insertionRate * (2 * ((packList h xs).length + 1).log2 + 3) + 250) := by
        nlinarith
      omega,
    hs6Heap, hdisOwn_Call', hdisOwn_TF, hdisCall'_TF,
    hs6Rb.symm ▸ hs6DllH.symm ▸ hs6DllT.symm ▸ htreeRep, hpool',
    by rw [htotPts] at hcardC'; exact hcardC', hpresC, hreps, ?_, ?_, ?_, ?_, ?_⟩
  · intro reg hall
    rw [hs6Keep reg (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _)
        (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _) (hall _)
        (hall _) (hall _) (hall _) (hall _) (hall _)]
    rw [hs5Keep4 reg (hall 21) (hall 22) (hall 24) (hall 25)]
    rw [hs4Keep reg (hall 0) (hall 21) (hall 43) (hall 44) (fun i => hall ⟨26 + i.val, by omega⟩)]
    rw [hs3Keep2 reg (hall 0) (hall 1) (hall 2) (hall 21) (hall 22)]
    rw [hs2Keep reg (fun i => hall (ChunkRegs.packIdx i))]
    exact Function.update_of_ne (hall 26) ..
  · exact (hkeepCall 3 (by decide)).trans
      ((hs5Keep4 g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
        ((hs4Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          (fun i => (g.rbBank_ne_of_lt26 i 3 (by decide)).symm)).trans
          ((hs3Keep2 g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
            hs2H)))
  · exact (hs6Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs5Nil
  · exact (hkeepCall 6 (by decide)).trans
      ((hs5Keep4 g.rGoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
        ((hs4Keep g.rGoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          (fun i => (g.rbBank_ne_of_lt26 i 6 (by decide)).symm)).trans
          ((hs3Keep2 g.rGoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
            (hs2KeepOut 6 (by decide)))))
  · exact (hkeepCall 7 (by decide)).trans
      ((hs5Keep4 g.rGoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
        ((hs4Keep g.rGoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          (fun i => (g.rbBank_ne_of_lt26 i 7 (by decide)).symm)).trans
          ((hs3Keep2 g.rGoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
            (hs2KeepOut 7 (by decide)))))

end BulkInsert
end DCH.Unified.Bootstrap.PrimaryChunkRB
