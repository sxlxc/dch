module

public import DCH.Unified.Bootstrap.CostShadow
public import DCH.Unified.Bootstrap.Cabinet
public import DCH.Parametric.PageKeyMachine
public import DCH.Parametric.RecordRun
import Mathlib.Tactic

/-! Polymorphic 12-field historical-key comparators, homogeneous separator
arithmetic, and leak-free in-place / balanced routing page operations.

Every `KeyAt12` row stores BOTH its exact symbolic provenance (`fields 0..2`)
and its cached homogeneous `QueryPageMachine.endpoint` (`fields 4..5`), while
referencing immutable `TicketTree` rows (`fields 0, 1` = coords, `field 3` =
perturbation exponent). Comparisons instantiate `RecordKeys.Physical.Entry.routine`
directly at `F = 12` (zero widening, zero barrier, zero heap allocations).

Every internal routing page `PageAt12` stores `DirectoryMachine.Stored` directly
in fields `0..3`, owns disjoint `KeyAt12` rows in fields `4..7`, and chains all
its nodes and keys via `field 10` so `Arena.sweepFrom` reclaims 100% of any
replaced or destroyed page with real hardware `.release`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyPage
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.Physical
open IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine
open IntervalTree.BTree.Addressed.DirectoryMachine
open Perturb Perturb.Sparse.Physical.Template
open Perturb.Sparse.Physical.Template.Workspace
open DCH.Unified.Bootstrap.CostShadow
open scoped Classical

/-! ### 1. Ticket (`PointAt12`), Historical Key (`KeyAt12`), and Direct 12-Field Comparators -/

/-- A 12-field ticket row storing `(x, y)` in fields `0, 1` and perturbation
exponent `3^(tag p)` in field `3` (matching `TicketTree.payload` directly!). -/
def PointAt12 (h : Rows 12) (addr : ℕ) (r : RecordKeys.Row) : Prop :=
  ∃ row, h.lookup addr = some row ∧
    row 0 = .scalar r.point.1 ∧
    row 1 = .scalar r.point.2 ∧
    row 3 = .scalar r.exponent

theorem PointAt12.mono {h k : Rows 12} {addr r} (hp : PointAt12 h addr r)
    (heq : h.lookup addr = k.lookup addr) : PointAt12 k addr r := by
  obtain ⟨row, rd, h0, h1, h3⟩ := hp
  exact ⟨row, heq ▸ rd, h0, h1, h3⟩

/-- A 12-field historical-key row storing tag (`0`), crossing ticket pointers (`1, 2`),
and cached `QueryPageMachine.endpoint` numerator/denominator (`4, 5`), with `3, 6..9, 11` blank.
Field `10` is reserved for the enclosing page/key arena chain. -/
def KeyAt12 (h : Rows 12) (addr : ℕ) (k : RecordKeys.Key) : Prop :=
  ∃ row, h.lookup addr = some row ∧
    row 0 = .scalar (Entry.tag k).val ∧
    row 3 = .nil ∧
    row 4 = .scalar (QueryPageMachine.endpoint k).num ∧
    row 5 = .scalar (QueryPageMachine.endpoint k).den ∧
    row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil ∧ row 11 = .nil ∧
    (match k with
     | .crossing a b _ =>
         ∃ pa pb, row 1 = .ptr pa ∧ row 2 = .ptr pb ∧
           PointAt12 h pa a ∧ PointAt12 h pb b
     | _ => row 1 = .nil ∧ row 2 = .nil)

/-- Key row living inside `pg` whose crossing ticket pointers resolve in `tickets`. -/
def KeyOwned12 (tickets pg : Rows 12) (addr : ℕ) (k : RecordKeys.Key) : Prop :=
  ∃ row, pg.lookup addr = some row ∧
    row 0 = .scalar (Entry.tag k).val ∧
    row 3 = .nil ∧
    row 4 = .scalar (QueryPageMachine.endpoint k).num ∧
    row 5 = .scalar (QueryPageMachine.endpoint k).den ∧
    row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil ∧ row 11 = .nil ∧
    (match k with
     | .crossing a b _ =>
         ∃ pa pb, row 1 = .ptr pa ∧ row 2 = .ptr pb ∧
           PointAt12 tickets pa a ∧ PointAt12 tickets pb b
     | _ => row 1 = .nil ∧ row 2 = .nil)

theorem KeyOwned12.toKeyAt12 {tickets pg h : Rows 12} {addr k}
    (hk : KeyOwned12 tickets pg addr k)
    (hpg : ∀ i r, pg.lookup i = some r → h.lookup i = some r)
    (htk : ∀ i r, tickets.lookup i = some r → h.lookup i = some r) :
    KeyAt12 h addr k := by
  obtain ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩ := hk
  refine ⟨row, hpg addr row rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, ?_⟩
  cases k with
  | zero | bottom | top => exact hrest
  | crossing a b _ =>
    obtain ⟨pa, pb, r1, r2, ⟨ra, rda, ha⟩, ⟨rb, rdb, hb⟩⟩ := hrest
    exact ⟨pa, pb, r1, r2, ⟨ra, htk pa ra rda, ha⟩, ⟨rb, htk pb rb rdb, hb⟩⟩

theorem KeyAt12.mono {h k : Rows 12} {addr key} (hk : KeyAt12 h addr key)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    KeyAt12 k addr key := by
  obtain ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩ := hk
  refine ⟨row, hsub addr row rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, ?_⟩
  cases key with
  | zero | bottom | top => exact hrest
  | crossing a b _ =>
    obtain ⟨pa, pb, r1, r2, ⟨ra, rda, ha⟩, ⟨rb, rdb, hb⟩⟩ := hrest
    exact ⟨pa, pb, r1, r2, ⟨ra, hsub pa ra rda, ha⟩, ⟨rb, hsub pb rb rdb, hb⟩⟩

theorem KeyOwned12.mono {tickets pg pg' : Rows 12} {addr k}
    (hk : KeyOwned12 tickets pg addr k) (heq : pg'.lookup addr = pg.lookup addr) :
    KeyOwned12 tickets pg' addr k := by
  obtain ⟨row, rd, rest⟩ := hk
  exact ⟨row, heq.trans rd, rest⟩

theorem KeyOwned12.mono_tickets {tickets tickets' pg : Rows 12} {addr k}
    (hk : KeyOwned12 tickets pg addr k)
    (htk : ∀ i r, tickets.lookup i = some r → tickets'.lookup i = some r) :
    KeyOwned12 tickets' pg addr k := by
  obtain ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩ := hk
  refine ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, ?_⟩
  cases k with
  | zero | bottom | top => exact hrest
  | crossing a b _ =>
    obtain ⟨pa, pb, r1, r2, ⟨ra, rda, ha⟩, ⟨rb, rdb, hb⟩⟩ := hrest
    exact ⟨pa, pb, r1, r2, ⟨ra, htk pa ra rda, ha⟩, ⟨rb, htk pb rb rdb, hb⟩⟩

/-- Every pointer in fields `0..9` of a `KeyOwned12` row points into `tickets.keys`. -/
theorem KeyOwned12.ptrs {tickets pg : Rows 12} {addr k}
    (hk : KeyOwned12 tickets pg addr k) :
    ∀ row, pg.lookup addr = some row →
      ∀ f : Fin 10, ∀ a, row (Fin.castAdd 2 f) = .ptr a → a ∈ tickets.keys := by
  obtain ⟨r0, rd0, h0, h3, h4, h5, h6, h7, h8, h9, _, hrest⟩ := hk
  intro row rd f a eq
  have : row = r0 := Option.some.inj (rd.symm.trans rd0)
  subst this
  fin_cases f
  · simp [h0] at eq
  · cases k with
    | zero | bottom | top => simp [hrest.1] at eq
    | crossing x y _ =>
      obtain ⟨pa, pb, r1, _, ⟨ra, rda, _⟩, _⟩ := hrest
      have eq' : row 1 = .ptr a := eq
      rw [r1] at eq'; cases eq'; exact Finmap.mem_of_lookup_eq_some rda
  · cases k with
    | zero | bottom | top => simp [hrest.2] at eq
    | crossing x y _ =>
      obtain ⟨pa, pb, _, r2, _, ⟨rb, rdb, _⟩⟩ := hrest
      have eq' : row 2 = .ptr a := eq
      rw [r2] at eq'; cases eq'; exact Finmap.mem_of_lookup_eq_some rdb
  · simp [h3] at eq
  · simp [h4] at eq
  · simp [h5] at eq
  · simp [h6] at eq
  · simp [h7] at eq
  · simp [h8] at eq
  · simp [h9] at eq

/-! #### Direct 12-Field `Entry.routine` Comparators (`cmpKK`, `cmpKS`, `cmpSK`)

Arguments `0..3` hold pointers to the four `KeyAt12` rows (`leaves a b 0..3`);
argument `4` holds the fallback ticket pointer `fbAddr` (`PointAt12 h fbAddr fb`).
Mode-dependent paths follow crossing ticket pointers when `mode j = 3` and read
`arg 4` otherwise, reading `x` from field `0`, `y` from field `1`, and `exponent`
from field `3` — directly matching `TicketTree.payload`! -/

abbrev CmpWidth := Entry.bank + (5 + 8)
abbrev CmpMem := Entry.Mem 5 12
abbrev CmpPath := Binding 5 12

def cmpLeaf (i : Fin 4) : CmpPath := .arg (Fin.castAdd 1 i)
def cmpFallback : CmpPath := .arg 4

def cmpTags (cutA cutB : Fin 4) : Fin 6 → CmpPath :=
  Fin.addCases (m := 4) (n := 2) (motive := fun _ => CmpPath)
    (fun i => .field (cmpLeaf i) 0)
    (fun j => .const (if j.val = 0 then (cutA.val : ℝ) else (cutB.val : ℝ)))

def cmpEndpoint (m : Dispatch.Mode) : Fin 8 → CmpPath :=
  Fin.addCases (m := 4) (n := 4) (motive := fun _ => CmpPath)
    (fun i => if m (Fin.castAdd 2 i) = 3 then .field (cmpLeaf i) 1 else cmpFallback)
    (fun i => if m (Fin.castAdd 2 i) = 3 then .field (cmpLeaf i) 2 else cmpFallback)

def cmpPaths (m : Dispatch.Mode) : Fin (arity 8) → CmpPath :=
  Fin.addCases (fun i => .field (cmpEndpoint m i) 0)
    (Fin.addCases (fun i => .field (cmpEndpoint m i) 1)
      (Fin.addCases (fun i => .field (cmpEndpoint m i) 3) (fun _ => .const 0)))

def mkCmp12 (cutA cutB : Fin 4) : Routine CmpWidth 12 :=
  Entry.routine (cmpTags cutA cutB) cmpPaths

def cmpKK : Routine CmpWidth 12 := mkCmp12 0 0
def cmpKS : Routine CmpWidth 12 := mkCmp12 0 1
def cmpSK : Routine CmpWidth 12 := mkCmp12 1 0

def cmpClock12 : ℕ :=
  max (Entry.clock (cmpTags 0 0) cmpPaths)
    (max (Entry.clock (cmpTags 0 1) cmpPaths) (Entry.clock (cmpTags 1 0) cmpPaths))

private theorem mkCmp12_ready (s : CmpMem) (a b : Cut) (fb : RecordKeys.Row)
    {u0 u1 u2 u3 uFb : ℕ}
    (hk0 : KeyAt12 s.heap u0 (first a)) (hk1 : KeyAt12 s.heap u1 (second a))
    (hk2 : KeyAt12 s.heap u2 (first b)) (hk3 : KeyAt12 s.heap u3 (second b))
    (hfb : PointAt12 s.heap uFb fb)
    (ha0 : external s 0 = .ptr u0) (ha1 : external s 1 = .ptr u1)
    (ha2 : external s 2 = .ptr u2) (ha3 : external s 3 = .ptr u3)
    (ha4 : external s 4 = .ptr uFb) :
    (∀ i, (cmpTags (Entry.cutTag a) (Entry.cutTag b) i).value (external s) s.heap =
        some (.scalar (Entry.mode a b i).val)) ∧
    (∀ i, (cmpPaths (Entry.mode a b) i).value (external s) s.heap =
        some (.scalar ((operands a b fb).values i))) := by
  let ks : Fin 4 → ℕ := ![u0, u1, u2, u3]
  have atKey (i : Fin 4) : KeyAt12 s.heap (ks i) (leaves a b i) := by
    fin_cases i <;> assumption
  have hleaf (i : Fin 4) : (cmpLeaf i).value (external s) s.heap = some (.ptr (ks i)) := by
    fin_cases i <;> simp [cmpLeaf, Binding.value, ha0, ha1, ha2, ha3, ks]
  have hfbVal : cmpFallback.value (external s) s.heap = some (.ptr uFb) := by
    simp [cmpFallback, Binding.value, ha4]
  have hmode (i : Fin 4) : Entry.mode a b (Fin.castAdd 2 i) = Entry.tag (leaves a b i) := by
    simp [Entry.mode]
  have hrows (i : Fin 8) : ∃ x, (cmpEndpoint (Entry.mode a b) i).value (external s) s.heap = some (.ptr x) ∧
      PointAt12 s.heap x (Physical.endpoints a b fb i) := by
    refine Fin.addCases (m := 4) (n := 4)
      (motive := fun j => ∃ x, (cmpEndpoint (Entry.mode a b) j).value (external s) s.heap = some (.ptr x) ∧
        PointAt12 s.heap x (Physical.endpoints a b fb j))
      (fun j => ?_) (fun j => ?_) i
    · simp only [cmpEndpoint, Fin.addCases_left, Physical.endpoints, hmode j]
      obtain ⟨row, rd, _, _, _, _, _, _, _, _, _, hrest⟩ := atKey j
      cases hlv : leaves a b j with
      | zero | bottom | top =>
        have hne : Entry.tag (leaves a b j) ≠ 3 := by rw [hlv]; decide
        rw [hlv] at hne; simp only [hne, ↓reduceIte, ends]
        exact ⟨uFb, hfbVal, hfb⟩
      | crossing x y hxy =>
        rw [hlv] at hrest
        obtain ⟨pa, pb, r1, _, hpa, _⟩ := hrest
        simp only [Entry.tag, ↓reduceIte, ends]
        exact ⟨pa, by simp [Binding.value, hleaf j, rd, r1], hpa⟩
    · simp only [cmpEndpoint, Fin.addCases_right, Physical.endpoints, hmode j]
      obtain ⟨row, rd, _, _, _, _, _, _, _, _, _, hrest⟩ := atKey j
      cases hlv : leaves a b j with
      | zero | bottom | top =>
        have hne : Entry.tag (leaves a b j) ≠ 3 := by rw [hlv]; decide
        rw [hlv] at hne; simp only [hne, ↓reduceIte, ends]
        exact ⟨uFb, hfbVal, hfb⟩
      | crossing x y hxy =>
        rw [hlv] at hrest
        obtain ⟨pa, pb, _, r2, _, hpb⟩ := hrest
        simp only [Entry.tag, ↓reduceIte, ends]
        exact ⟨pb, by simp [Binding.value, hleaf j, rd, r2], hpb⟩
  constructor
  · intro i
    refine Fin.addCases (m := 4) (n := 2)
      (motive := fun j => (cmpTags (Entry.cutTag a) (Entry.cutTag b) j).value (external s) s.heap =
        some (.scalar (Entry.mode a b j).val)) (fun j => ?_) (fun j => ?_) i
    · simp only [cmpTags, Entry.mode, Fin.addCases_left]
      obtain ⟨row, rd, h0, _⟩ := atKey j
      simp [Binding.value, hleaf j, rd, h0]
    · simp only [cmpTags, Entry.mode, Fin.addCases_right]
      fin_cases j <;> simp [Binding.value]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨x, hx, row, rd, h0, _, _⟩ := hrows j
      simp [cmpPaths, Binding.value, hx, rd, h0, Operands.values, operands]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · obtain ⟨x, hx, row, rd, _, h1, _⟩ := hrows k
        simp [cmpPaths, Binding.value, hx, rd, h1, Operands.values, operands]
      · refine Fin.addCases (fun n => ?_) (fun n => ?_) k
        · obtain ⟨x, hx, row, rd, _, _, h3⟩ := hrows n
          simp [cmpPaths, Binding.value, hx, rd, h3, Operands.values, operands]
        · simp only [cmpPaths, Operands.values, operands, Fin.addCases_right, Binding.value]

theorem mkCmp12_runs (s : CmpMem) (a b : Cut) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (va : ∀ r ∈ a.origin, r.Valid tag) (vb : ∀ r ∈ b.origin, r.Valid tag)
    {u0 u1 u2 u3 uFb : ℕ}
    (hk0 : KeyAt12 s.heap u0 (first a)) (hk1 : KeyAt12 s.heap u1 (second a))
    (hk2 : KeyAt12 s.heap u2 (first b)) (hk3 : KeyAt12 s.heap u3 (second b))
    (hfb : PointAt12 s.heap uFb fb)
    (ha0 : external s 0 = .ptr u0) (ha1 : external s 1 = .ptr u1)
    (ha2 : external s 2 = .ptr u2) (ha3 : external s 3 = .ptr u3)
    (ha4 : external s 4 = .ptr uFb) :
    ∃ t, (mkCmp12 (Entry.cutTag a) (Entry.cutTag b)).Runs s t
        (Entry.clock (cmpTags (Entry.cutTag a) (Entry.cutTag b)) cmpPaths) s.size ∧
      t.heap = s.heap ∧ external t = external s ∧
      t.reg (Entry.work 5 1) = .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test a b).ret) := by
  obtain ⟨hmode, hpaths⟩ := mkCmp12_ready s a b fb hk0 hk1 hk2 hk3 hfb ha0 ha1 ha2 ha3 ha4
  obtain ⟨t, tr, he, ext, ord⟩ :=
    Entry.comparator (cmpTags (Entry.cutTag a) (Entry.cutTag b)) cmpPaths a b fb tag hfbV va vb s hmode hpaths
  exact ⟨t, tr, he, ext, (evaluate_cost a b).1 ▸ ord⟩

theorem cmpKK_runs (s : CmpMem) (k1 k2 : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (v1 : ∀ r ∈ k1.origin, r.Valid tag) (v2 : ∀ r ∈ k2.origin, r.Valid tag)
    {u1 u2 uFb : ℕ}
    (hk1 : KeyAt12 s.heap u1 k1) (hk2 : KeyAt12 s.heap u2 k2) (hfb : PointAt12 s.heap uFb fb)
    (ha0 : external s 0 = .ptr u1) (ha1 : external s 1 = .ptr u1)
    (ha2 : external s 2 = .ptr u2) (ha3 : external s 3 = .ptr u2)
    (ha4 : external s 4 = .ptr uFb) :
    ∃ t, cmpKK.Runs s t cmpClock12 s.size ∧ t.heap = s.heap ∧
      t.reg (Entry.work 5 1) = .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key k1) (.key k2)).ret) := by
  obtain ⟨t, tr, he, _, out⟩ :=
    mkCmp12_runs s (.key k1) (.key k2) fb tag hfbV v1 v2 hk1 hk1 hk2 hk2 hfb ha0 ha1 ha2 ha3 ha4
  exact ⟨t, tr.mono (le_max_left ..) le_rfl, he, out⟩

theorem cmpKS_runs (s : CmpMem) (k1 a b : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (v1 : ∀ r ∈ k1.origin, r.Valid tag)
    (va : ∀ r ∈ a.origin, r.Valid tag) (vb : ∀ r ∈ b.origin, r.Valid tag)
    {u1 ua ub uFb : ℕ}
    (hk1 : KeyAt12 s.heap u1 k1) (hka : KeyAt12 s.heap ua a) (hkb : KeyAt12 s.heap ub b)
    (hfb : PointAt12 s.heap uFb fb)
    (ha0 : external s 0 = .ptr u1) (ha1 : external s 1 = .ptr u1)
    (ha2 : external s 2 = .ptr ua) (ha3 : external s 3 = .ptr ub)
    (ha4 : external s 4 = .ptr uFb) :
    ∃ t, cmpKS.Runs s t cmpClock12 s.size ∧ t.heap = s.heap ∧
      t.reg (Entry.work 5 1) =
        .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key k1) (.separator a b)).ret) := by
  have vab : ∀ r ∈ (Cut.separator a b).origin, r.Valid tag :=
    fun r hr => (List.mem_append.mp hr).elim (va r) (vb r)
  obtain ⟨t, tr, he, _, out⟩ :=
    mkCmp12_runs s (.key k1) (.separator a b) fb tag hfbV v1 vab hk1 hk1 hka hkb hfb ha0 ha1 ha2 ha3 ha4
  exact ⟨t, tr.mono ((le_max_left ..).trans (le_max_right ..)) le_rfl, he, out⟩

theorem cmpSK_runs (s : CmpMem) (a b k2 : RecordKeys.Key) (fb : RecordKeys.Row) (tag : Point → ℕ)
    (hfbV : fb.Valid tag) (va : ∀ r ∈ a.origin, r.Valid tag)
    (vb : ∀ r ∈ b.origin, r.Valid tag) (v2 : ∀ r ∈ k2.origin, r.Valid tag)
    {ua ub u2 uFb : ℕ}
    (hka : KeyAt12 s.heap ua a) (hkb : KeyAt12 s.heap ub b) (hk2 : KeyAt12 s.heap u2 k2)
    (hfb : PointAt12 s.heap uFb fb)
    (ha0 : external s 0 = .ptr ua) (ha1 : external s 1 = .ptr ub)
    (ha2 : external s 2 = .ptr u2) (ha3 : external s 3 = .ptr u2)
    (ha4 : external s 4 = .ptr uFb) :
    ∃ t, cmpSK.Runs s t cmpClock12 s.size ∧ t.heap = s.heap ∧
      t.reg (Entry.work 5 1) =
        .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.separator a b) (.key k2)).ret) := by
  have vab : ∀ r ∈ (Cut.separator a b).origin, r.Valid tag :=
    fun r hr => (List.mem_append.mp hr).elim (va r) (vb r)
  obtain ⟨t, tr, he, _, out⟩ :=
    mkCmp12_runs s (.separator a b) (.key k2) fb tag hfbV vab v2 hka hkb hk2 hk2 hfb ha0 ha1 ha2 ha3 ha4
  exact ⟨t, tr.mono ((le_max_right ..).trans (le_max_right ..)) le_rfl, he, out⟩

/-! ### 2. Register Bank, Key Helpers, and Homogeneous Separator Arithmetic at `F = 12` -/

abbrev PageRegs := CmpWidth + 20

def embCmp : Fin CmpWidth ↪ Fin PageRegs :=
  ⟨Fin.castAdd 20, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

def pReg (k : Fin 20) : Fin PageRegs := Fin.natAdd CmpWidth k

theorem pReg_ne_embCmp (k : Fin 20) (j : Fin CmpWidth) : pReg k ≠ embCmp j := by
  intro h
  have h1 : (pReg k).val = CmpWidth + k.val := rfl
  have h2 : (embCmp j).val = j.val := rfl
  have hj := j.isLt
  have := congrArg Fin.val h
  omega

theorem pReg_ne {i j : Fin 20} (hne : i ≠ j) : pReg i ≠ pReg j := by
  intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; simp [pReg] at this; omega))

theorem embCmp_src_eq (s : Store PageRegs 12) (i : Fin 5) :
    external (RegisterMap.gather embCmp s) i = s.reg (embCmp (Entry.src i)) := by
  simp only [external, Store.extra, RegisterMap.gather, Entry.src, embCmp]
  rfl

theorem exec_seq {R F : ℕ} {a b : Script R F} {s m t : Store R F}
    (ha : a.exec s = some m) (hb : b.exec m = some t) :
    (a.seq b).exec s = some t := by
  simp [Script.exec, ha, hb]

/-- Copy fields `0, 1, 2, 4, 5` of `KeyAt12` row `src` into existing `KeyAt12` row `dst`,
preserving `dst[10]` (its arena link) and all other fields. Zero allocations! -/
def overwriteKey12 {R : ℕ} (src dst tmp : Fin R) : Script R 12 := ops [
  .read src 0 tmp, .write dst 0 tmp,
  .read src 1 tmp, .write dst 1 tmp,
  .read src 2 tmp, .write dst 2 tmp,
  .read src 4 tmp, .write dst 4 tmp,
  .read src 5 tmp, .write dst 5 tmp]

def copiedKeyRow (srcRow dstRow : Fin 12 → Word) : Fin 12 → Word :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update dstRow 0 (srcRow 0)) 1 (srcRow 1)) 2 (srcRow 2)) 4 (srcRow 4)) 5 (srcRow 5)

theorem overwriteKey12_exec {R : ℕ} {src dst tmp : Fin R}
    (hs : src ≠ tmp) (hd : dst ≠ tmp)
    (s : Store R 12) {a b : ℕ} {sRow dRow : Fin 12 → Word}
    (hsrc : s.reg src = .ptr a) (hdst : s.reg dst = .ptr b)
    (hlkS : s.heap.lookup a = some sRow) (hlkD : s.heap.lookup b = some dRow)
    (hne : a ≠ b) :
    (overwriteKey12 src dst tmp).exec s =
      some ⟨Function.update s.reg tmp (sRow 5), s.heap.insert b (copiedKeyRow sRow dRow)⟩ := by
  simp [overwriteKey12, ops, Script.exec, Atom.exec, Store.put, copiedKeyRow,
    hsrc, hdst, hlkS, hlkD, Function.update_of_ne hs, Function.update_of_ne hd,
    Finmap.lookup_insert_of_ne _ hne]

theorem copiedKeyRow_keyOwned {tickets pg : Rows 12} {a b : ℕ} {sRow dRow : Fin 12 → Word} {k : RecordKeys.Key}
    (hs : pg.lookup a = some sRow)
    (hk : KeyOwned12 tickets pg a k)
    (hd3 : dRow 3 = .nil) (hd6 : dRow 6 = .nil) (hd7 : dRow 7 = .nil)
    (hd8 : dRow 8 = .nil) (hd9 : dRow 9 = .nil) (hd11 : dRow 11 = .nil) :
    KeyOwned12 tickets (pg.insert b (copiedKeyRow sRow dRow)) b k := by
  obtain ⟨r0, rd0, h0, _, h4, h5, _, _, _, _, _, hrest⟩ := hk
  have : sRow = r0 := Option.some.inj (hs.symm.trans rd0)
  subst this
  refine ⟨copiedKeyRow sRow dRow, Finmap.lookup_insert _, by simp [copiedKeyRow, h0],
    by simp [copiedKeyRow, hd3], by simp [copiedKeyRow, h4], by simp [copiedKeyRow, h5],
    by simp [copiedKeyRow, hd6], by simp [copiedKeyRow, hd7], by simp [copiedKeyRow, hd8],
    by simp [copiedKeyRow, hd9], by simp [copiedKeyRow, hd11], ?_⟩
  cases k with
  | zero | bottom | top => simp [copiedKeyRow, hrest.1, hrest.2]
  | crossing x y _ =>
    obtain ⟨pa, pb, r1, r2, hpa, hpb⟩ := hrest
    exact ⟨pa, pb, by simp [copiedKeyRow, r1], by simp [copiedKeyRow, r2], hpa, hpb⟩

theorem copiedKeyRow_10 (srcRow dstRow : Fin 12 → Word) :
    copiedKeyRow srcRow dstRow 10 = dstRow 10 := by
  simp [copiedKeyRow]

/-- Allocate a fresh `KeyAt12` row into `dst`, copying fields `0, 1, 2, 4, 5` from `src`,
and prepending `dst` onto the singly-linked arena chain in `arena` (via field `10`). -/
def cloneKey12 {R : ℕ} (src arena dst tmp : Fin R) : Routine R 12 :=
  .seq tmp (Barrier.allocReg dst)
    ((Script.seq (overwriteKey12 src dst tmp)
      (ops [.write dst 10 arena, .assignment (.copy dst arena)])).code tmp)

theorem cloneKey12_runs {R : ℕ} {src arena dst tmp : Fin R}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (had : arena ≠ dst) (hat : arena ≠ tmp)
    (s : Store R 12) {a : ℕ} {sRow : Fin 12 → Word}
    (hsrc : s.reg src = .ptr a) (hlkS : s.heap.lookup a = some sRow) :
    let g := s.heap.keys.sup Nat.succ
    let newRow := Function.update (copiedKeyRow sRow (fun _ => .nil)) 10 (s.reg arena)
    ∃ t, (cloneKey12 src arena dst tmp).Runs s t 27 (s.size + 1) ∧
      g ∉ s.heap.keys ∧
      t.heap = s.heap.insert g newRow ∧
      t.reg dst = .ptr g ∧ t.reg arena = .ptr g ∧
      (∀ r : Fin R, r ≠ dst → r ≠ arena → r ≠ tmp → t.reg r = s.reg r) := by
  dsimp only
  let g := s.heap.keys.sup Nat.succ
  have hfresh : g ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have hne : a ≠ g := fun eq => hfresh (eq ▸ Finmap.mem_of_lookup_eq_some hlkS)
  let s1 : Store R 12 := ⟨Function.update s.reg dst (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg dst).Runs s s1 1 (s.size + 1) := Barrier.allocReg_runs s dst
  have hs1Src : s1.reg src = .ptr a := (Function.update_of_ne hsd ..).trans hsrc
  have hs1Dst : s1.reg dst = .ptr g := Function.update_self ..
  have hs1Ar : s1.reg arena = s.reg arena := Function.update_of_ne had ..
  have hs1LkS : s1.heap.lookup a = some sRow := (Finmap.lookup_insert_of_ne _ hne).trans hlkS
  have hs1LkD : s1.heap.lookup g = some (fun _ => .nil) := Finmap.lookup_insert _
  have hev1 := overwriteKey12_exec hst hdt s1 hs1Src hs1Dst hs1LkS hs1LkD hne
  let s2 : Store R 12 := ⟨Function.update s1.reg tmp (sRow 5),
    s1.heap.insert g (copiedKeyRow sRow (fun _ => .nil))⟩
  let newRow := Function.update (copiedKeyRow sRow (fun _ => .nil)) 10 (s.reg arena)
  let t : Store R 12 := ⟨Function.update s2.reg arena (.ptr g), s.heap.insert g newRow⟩
  have hs2Heap : s2.heap.insert g newRow = s.heap.insert g newRow := by
    apply Finmap.ext_lookup; intro i
    by_cases hi : i = g
    · subst hi; simp
    · simp [s2, s1, Finmap.lookup_insert_of_ne _ hi]
  have hev2 : (ops [.write dst 10 arena, .assignment (.copy dst arena)] : Script R 12).exec s2 = some t := by
    have h2d : s2.reg dst = .ptr g := (Function.update_of_ne hdt ..).trans hs1Dst
    have h2a : s2.reg arena = s.reg arena := (Function.update_of_ne hat ..).trans hs1Ar
    have h2lk : s2.heap.lookup g = some (copiedKeyRow sRow (fun _ => .nil)) := Finmap.lookup_insert _
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h2d, h2a, h2lk, t, newRow, hs2Heap]
  have hev : (Script.seq (overwriteKey12 src dst tmp)
      (ops [.write dst 10 arena, .assignment (.copy dst arena)])).exec s1 = some t := by
    change (overwriteKey12 src dst tmp).exec s1 >>=
      (ops [.write dst 10 arena, .assignment (.copy dst arena)]).exec = some t
    rw [hev1]; exact hev2
  have step2 := ((Script.seq (overwriteKey12 src dst tmp)
      (ops [.write dst 10 arena, .assignment (.copy dst arena)])).sound tmp hev).1
  have hcost : (Script.seq (overwriteKey12 src dst tmp)
      (ops [.write dst 10 arena, .assignment (.copy dst arena)]) : Script R 12).cost = 25 := by
    simp [overwriteKey12, ops, Script.cost]
  have hs1Sz : s1.size = s.size + 1 := by
    change (s.heap.insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert g (fun _ => .nil)).keys = insert g s.heap.keys := by
      ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hfresh]
  refine ⟨t, (Routine.seq_runs tmp step1 step2).mono (by rw [hcost]) (by rw [hs1Sz]; omega),
    hfresh, rfl, ?_, Function.update_self .., ?_⟩
  · change Function.update (Function.update (Function.update s.reg dst (.ptr g)) tmp (sRow 5)) arena (.ptr g) dst = .ptr g
    rw [Function.update_of_ne had.symm, Function.update_of_ne hdt, Function.update_self]
  · intro r hrd hra hrt
    change Function.update (Function.update (Function.update s.reg dst (.ptr g)) tmp (sRow 5)) arena (.ptr g) r = s.reg r
    rw [Function.update_of_ne hra, Function.update_of_ne hrt, Function.update_of_ne hrd]

/-! #### 12-Field Homogeneous Separator Arithmetic (`sepCode12`)

Given `KeyAt12` rows in `rA`, `rB`, computes `(QueryPageMachine.separator a b).num`
in `rN` and `.den` in `rD` using temporaries `rT1, rT2, rZ, rAbs`. Exact 12-field
port of `PageEditMachine.midpointCode + decodeCode` with zero heap writes. -/

def sepMid12 {R : ℕ} (rA rB rN rD rT1 rT2 rZ rAbs : Fin R) : Script R 12 := ops [
  .read rA 4 rN, .read rA 5 rD,
  .read rB 4 rT1, .read rB 5 rT2,
  .assignment (.arithmetic .mul rN rT2 rN),
  .assignment (.arithmetic .mul rT1 rD rT1),
  .assignment (.arithmetic .add rN rT1 rN),
  .assignment (.constant 2 rAbs),
  .assignment (.arithmetic .mul rAbs rD rD),
  .assignment (.arithmetic .mul rD rT2 rD),
  .assignment (.constant 0 rZ)]

def sepDec12 {R : ℕ} (rN rD rZ rAbs : Fin R) : Script R 12 :=
  let mag : Script R 12 :=
    .branch (.less rN rZ) (assign (.arithmetic .sub rZ rN rAbs)) (assign (.copy rN rAbs))
  let norm : Script R 12 :=
    .branch (.less rD rZ)
      (ops [.assignment (.arithmetic .sub rZ rN rN), .assignment (.arithmetic .sub rZ rD rD)])
      (.branch (.equal rD rZ)
        (ops [.assignment (.constant 0 rN), .assignment (.constant 1 rD)]) .skip)
  .seq mag (.seq (assign (.arithmetic .sub rD rAbs rD)) norm)

def sepCode12 {R : ℕ} (rA rB rN rD rT1 rT2 rZ rAbs : Fin R) : Script R 12 :=
  .seq (sepMid12 rA rB rN rD rT1 rT2 rZ rAbs) (sepDec12 rN rD rZ rAbs)

theorem sepCode12_cost {R : ℕ} (rA rB rN rD rT1 rT2 rZ rAbs : Fin R) :
    (sepCode12 rA rB rN rD rT1 rT2 rZ rAbs).cost ≤ 40 := by
  simp [sepCode12, sepMid12, sepDec12, ops, assign, Script.cost]

theorem sepCode12_exec {R : ℕ} {rA rB rN rD rT1 rT2 rZ rAbs : Fin R}
    (hdist : [rA, rB, rN, rD, rT1, rT2, rZ, rAbs].Nodup)
    (s : Store R 12) {pa pb : ℕ} {ka kb : RecordKeys.Key}
    (hka : KeyAt12 s.heap pa ka) (hkb : KeyAt12 s.heap pb kb)
    (hra : s.reg rA = .ptr pa) (hrb : s.reg rB = .ptr pb) :
    ∃ u, (sepCode12 rA rB rN rD rT1 rT2 rZ rAbs).exec s = some u ∧
      u.heap = s.heap ∧
      u.reg rN = .scalar (QueryPageMachine.separator ka kb).num ∧
      u.reg rD = .scalar (QueryPageMachine.separator ka kb).den ∧
      ∀ r : Fin R, r ≠ rN → r ≠ rD → r ≠ rT1 → r ≠ rT2 → r ≠ rZ → r ≠ rAbs →
        u.reg r = s.reg r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨_, hAN, hAD, hAT1, hAT2, hAZ, hAA⟩, ⟨hBN, hBD, hBT1, hBT2, hBZ, hBA⟩,
    ⟨hND, hNT1, hNT2, hNZ, hNA⟩, ⟨hDT1, hDT2, hDZ, hDA⟩, ⟨hT1T2, hT1Z, hT1A⟩,
    ⟨hT2Z, hT2A⟩, hZA, _⟩ := hdist
  obtain ⟨rowA, rdA, _, _, ha4, ha5, _⟩ := hka
  obtain ⟨rowB, rdB, _, _, hb4, hb5, _⟩ := hkb
  let A := QueryPageMachine.endpoint ka
  let B := QueryPageMachine.endpoint kb
  let M := QueryPageMachine.midpoint A B
  let m : Store R 12 :=
    ((((((s.put rN (.scalar M.num)).put rD (.scalar M.den)).put rT1 (.scalar (B.num * A.den))).put
      rT2 (.scalar B.den)).put rZ (.scalar 0)).put rAbs (.scalar 2))
  have hmid : (sepMid12 rA rB rN rD rT1 rT2 rZ rAbs).exec s = some m := by
    have hstep :
        (((((((((((s.put rN (.scalar A.num)).put rD (.scalar A.den)).put rT1 (.scalar B.num)).put
          rT2 (.scalar B.den)).put rN (.scalar (A.num * B.den))).put rT1 (.scalar (B.num * A.den))).put
          rN (.scalar (A.num * B.den + B.num * A.den))).put rAbs (.scalar 2)).put
          rD (.scalar (2 * A.den))).put rD (.scalar (2 * A.den * B.den))).put rZ (.scalar 0)) = m := by
      cases s with | mk reg hp =>
      simp only [m, Store.put, PointerMachine.Store.mk.injEq, and_true]
      funext r
      by_cases h1 : r = rAbs
      · subst h1; simp [Ne.symm hZA, Ne.symm hDA]
      · by_cases h2 : r = rZ
        · subst h2; simp [hZA]
        · by_cases h3 : r = rT2
          · subst h3; simp [hT2Z, hT2A, Ne.symm hDT2, Ne.symm hNT2, Ne.symm hT1T2]
          · by_cases h4 : r = rT1
            · subst h4; simp [hT1Z, hT1A, Ne.symm hDT1, Ne.symm hNT1, hT1T2]
            · by_cases h5 : r = rD
              · subst h5; simp [hDZ, hDA, hDT2, hDT1, M, QueryPageMachine.midpoint]
              · by_cases h6 : r = rN
                · subst h6; simp [hNZ, hNA, hND, hNT2, hNT1, M, QueryPageMachine.midpoint]
                · simp [h1, h2, h3, h4, h5, h6]
    rw [← hstep]
    simp [sepMid12, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
      hra, hrb, rdA, rdB, ha4, ha5, hb4, hb5, A, B,
      Function.update_of_ne hAN, Function.update_of_ne hBN, Function.update_of_ne hBD,
      Function.update_of_ne hBT1, Function.update_of_ne hND, Function.update_of_ne (Ne.symm hND),
      Function.update_of_ne hNT1, Function.update_of_ne (Ne.symm hNT1),
      Function.update_of_ne hNT2, Function.update_of_ne (Ne.symm hNT2),
      Function.update_of_ne hDT1, Function.update_of_ne hDT2, Function.update_of_ne (Ne.symm hDT2),
      Function.update_of_ne hT1T2, Function.update_of_ne (Ne.symm hT1T2),
      Function.update_of_ne hDA, Function.update_of_ne hT2A]
  have hmN : m.reg rN = .scalar M.num := by
    simp [m, Store.put, Function.update_of_ne hNA, Function.update_of_ne hNZ,
      Function.update_of_ne hNT2, Function.update_of_ne hNT1, Function.update_of_ne hND]
  have hmD : m.reg rD = .scalar M.den := by
    simp [m, Store.put, Function.update_of_ne hDA, Function.update_of_ne hDZ,
      Function.update_of_ne hDT2, Function.update_of_ne hDT1]
  have hmZ : m.reg rZ = .scalar 0 := by
    simp [m, Store.put, Function.update_of_ne hZA]
  let m1 := m.put rAbs (.scalar |M.num|)
  have hmag : (Script.branch (.less rN rZ) (assign (.arithmetic .sub rZ rN rAbs)) (assign (.copy rN rAbs))).exec m =
      some m1 := by
    by_cases hneg : M.num < 0
    · simp [Script.exec, Comparison.target, assign, Atom.exec, Assignment.eval, Arithmetic.eval,
        hmN, hmZ, hneg, m1, abs_of_neg hneg]
    · simp [Script.exec, Comparison.target, assign, Atom.exec, Assignment.eval,
        hmN, hmZ, hneg, m1, abs_of_nonneg (le_of_not_gt hneg)]
  let delta := M.den - |M.num|
  let m2 := m1.put rD (.scalar delta)
  have hsub : (assign (.arithmetic .sub rD rAbs rD) : Script R 12).exec m1 = some m2 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, m1, m2, delta,
      Store.put, Function.update_of_ne hDA, hmD]
  have hm2N : m2.reg rN = .scalar M.num := by
    simp [m2, m1, Store.put, Function.update_of_ne hND, Function.update_of_ne hNA, hmN]
  have hm2D : m2.reg rD = .scalar delta := Function.update_self ..
  have hm2Z : m2.reg rZ = .scalar 0 := by
    simp [m2, m1, Store.put, Function.update_of_ne (Ne.symm hDZ), Function.update_of_ne hZA, hmZ]
  have hkeepM : ∀ r : Fin R, r ≠ rN → r ≠ rD → r ≠ rT1 → r ≠ rT2 → r ≠ rZ → r ≠ rAbs →
      m2.reg r = s.reg r := by
    intro r h1 h2 h3 h4 h5 h6
    simp [m2, m1, m, Store.put, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6]
  by_cases hpos : 0 < delta
  · refine ⟨m2, ?_, rfl, ?_, ?_, hkeepM⟩
    · exact exec_seq hmid (exec_seq hmag (exec_seq hsub (by
        simp [Script.exec, Comparison.target, hm2D, hm2Z, not_lt.mpr hpos.le, hpos.ne'])))
    · simpa [QueryPageMachine.separator, QueryPageMachine.decodedRatio, show 0 < M.den - |M.num| from hpos, M, A, B] using hm2N
    · simpa [QueryPageMachine.separator, QueryPageMachine.decodedRatio, show 0 < M.den - |M.num| from hpos, M, A, B] using hm2D
  · by_cases hneg : delta < 0
    · let u := (m2.put rN (.scalar (-M.num))).put rD (.scalar (-delta))
      refine ⟨u, ?_, rfl, ?_, ?_, ?_⟩
      · exact exec_seq hmid (exec_seq hmag (exec_seq hsub (by
          simp [Script.exec, Comparison.target, hm2D, hm2Z, hneg, ops, Atom.exec, Assignment.eval,
            Arithmetic.eval, Store.put, hm2N, Function.update_of_ne (Ne.symm hNZ),
            Function.update_of_ne (Ne.symm hND), u])))
      · simp [u, Store.put, Function.update_of_ne hND, QueryPageMachine.separator,
          QueryPageMachine.decodedRatio, show ¬ 0 < M.den - |M.num| from hpos,
          show M.den - |M.num| < 0 from hneg, M, A, B]
      · simp [u, Store.put, QueryPageMachine.separator, QueryPageMachine.decodedRatio,
          show ¬ 0 < M.den - |M.num| from hpos, show M.den - |M.num| < 0 from hneg, delta, M, A, B]
      · intro r h1 h2 h3 h4 h5 h6
        simp [u, Store.put, Function.update_of_ne h1, Function.update_of_ne h2, hkeepM r h1 h2 h3 h4 h5 h6]
    · have hzero : delta = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
      let u := (m2.put rN (.scalar 0)).put rD (.scalar 1)
      refine ⟨u, ?_, rfl, ?_, ?_, ?_⟩
      · exact exec_seq hmid (exec_seq hmag (exec_seq hsub (by
          simp [Script.exec, Comparison.target, hm2D, hm2Z, hzero, ops, Atom.exec, Assignment.eval, u])))
      · simp [u, Store.put, Function.update_of_ne hND, QueryPageMachine.separator,
          QueryPageMachine.decodedRatio, Ratio.scalar, show ¬ 0 < M.den - |M.num| from hpos,
          show ¬ M.den - |M.num| < 0 from hneg, M, A, B]
      · simp [u, Store.put, QueryPageMachine.separator, QueryPageMachine.decodedRatio, Ratio.scalar,
          show ¬ 0 < M.den - |M.num| from hpos, show ¬ M.den - |M.num| < 0 from hneg, M, A, B]
      · intro r h1 h2 h3 h4 h5 h6
        simp [u, Store.put, Function.update_of_ne h1, Function.update_of_ne h2, hkeepM r h1 h2 h3 h4 h5 h6]

/-! #### 12-Field Edge-Key & Sentinel-Key Constructors (`makeSentinelKey12`, `makeEdgeKey12`) -/

/-- Allocate a fresh sentinel key row (`.zero`, `.bottom`, or `.top`) into `dst`,
leaving field `10` `.nil`. -/
def makeSentinelKey12 {R : ℕ} (dst tmp : Fin R) (k : RecordKeys.Key) : Routine R 12 :=
  let init : Script R 12 := ops [
    .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
    .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
    .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp]
  .seq tmp (Barrier.allocReg dst) (init.code tmp)

theorem makeSentinelKey12_runs {R : ℕ} {dst tmp : Fin R} (hdt : dst ≠ tmp)
    (k : RecordKeys.Key) (hsent : match k with | .crossing .. => False | _ => True)
    (s : Store R 12) :
    let g := s.heap.keys.sup Nat.succ
    ∃ t row, (makeSentinelKey12 dst tmp k).Runs s t 16 (s.size + 1) ∧
      g ∉ s.heap.keys ∧
      t.heap = s.heap.insert g row ∧
      t.reg dst = .ptr g ∧
      row 10 = .nil ∧
      KeyOwned12 ∅ (Finmap.singleton g row) g k ∧
      (∀ r : Fin R, r ≠ dst → r ≠ tmp → t.reg r = s.reg r) := by
  dsimp only
  let g := s.heap.keys.sup Nat.succ
  have hfresh : g ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  let s1 : Store R 12 := ⟨Function.update s.reg dst (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s dst
  let row : Fin 12 → Word :=
    Function.update
      (Function.update
        (Function.update (fun _ => .nil) 0 (.scalar (Entry.tag k).val))
        4 (.scalar (QueryPageMachine.endpoint k).num))
      5 (.scalar (QueryPageMachine.endpoint k).den)
  let t : Store R 12 := ⟨Function.update s1.reg tmp (.scalar (QueryPageMachine.endpoint k).den),
    s.heap.insert g row⟩
  have hins : s1.heap.insert g row = s.heap.insert g row := by
    apply Finmap.ext_lookup; intro i
    by_cases hi : i = g
    · subst hi; simp
    · simp [s1, Finmap.lookup_insert_of_ne _ hi]
  have hev : (ops [
      .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp] : Script R 12).exec s1 = some t := by
    have h1d : s1.reg dst = .ptr g := Function.update_self ..
    have h1lk : s1.heap.lookup g = some (fun _ => .nil) := Finmap.lookup_insert _
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h1d, h1lk,
      Function.update_of_ne hdt, t, row, hins]
  have step2 := ((ops [
      .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp] : Script R 12).sound tmp hev).1
  have hcost : (ops [
      .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp] : Script R 12).cost = 12 := by
    simp [ops, Script.cost]
  have hs1Sz : s1.size = s.size + 1 := by
    change (s.heap.insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert g (fun _ => .nil)).keys = insert g s.heap.keys := by
      ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hfresh]
  refine ⟨t, row, (Routine.seq_runs tmp step1 step2).mono (by rw [hcost]; omega) (by rw [hs1Sz]; omega),
    hfresh, rfl, (Function.update_of_ne hdt ..).trans (Function.update_self ..),
    by simp [row], ?_, ?_⟩
  · refine ⟨row, by simp, by simp [row], by simp [row], by simp [row], by simp [row],
      by simp [row], by simp [row], by simp [row], by simp [row], by simp [row], ?_⟩
    cases k with
    | zero | bottom | top => simp [row]
    | crossing _ _ _ => cases hsent
  · intro r hrd hrt
    change Function.update (Function.update s.reg dst (.ptr g)) tmp _ r = s.reg r
    rw [Function.update_of_ne hrt, Function.update_of_ne hrd]

/-- Given two ticket pointers `rP, rQ` (`PointAt12` rows for `a, b`), allocate a fresh
`KeyAt12` row into `dst` representing `RecordKeys.Key.edge a b` (with `row 10 = .nil`).
Uses temporaries `rT0..rT5`. -/
def makeEdgeKey12 {R : ℕ} (rP rQ dst rT0 rT1 rT2 rT3 rT4 rT5 : Fin R) : Routine R 12 :=
  let writeCross (pLo pHi : Fin R) : Script R 12 :=
    let absDy : Script R 12 :=
      .branch (.less rT2 rT4) (assign (.arithmetic .sub rT4 rT2 rT5)) (assign (.copy rT2 rT5))
    .seq (ops [
        .read pLo 0 rT0, .read pLo 1 rT1,
        .read pHi 0 rT2, .read pHi 1 rT3,
        .assignment (.arithmetic .sub rT2 rT0 rT0), -- dx = pHi.x - pLo.x > 0
        .assignment (.arithmetic .sub rT3 rT1 rT2), -- dy = pHi.y - pLo.y
        .assignment (.constant 0 rT4)])
      (.seq absDy (ops [
        .assignment (.arithmetic .add rT0 rT5 rT0), -- den = dx + |dy|
        .assignment (.constant 3 rT1),
        .write dst 0 rT1, .write dst 1 pLo, .write dst 2 pHi,
        .write dst 4 rT2, .write dst 5 rT0]))
  let writeZero : Script R 12 := ops [
    .assignment (.constant 0 rT0), .write dst 0 rT0,
    .write dst 4 rT0,
    .assignment (.constant 1 rT0), .write dst 5 rT0]
  let body : Script R 12 :=
    .seq (ops [.read rP 0 rT0, .read rQ 0 rT1])
      (.branch (.less rT0 rT1) (writeCross rP rQ)
        (.branch (.less rT1 rT0) (writeCross rQ rP) writeZero))
  .seq rT5 (Barrier.allocReg dst) (body.code rT5)

theorem makeEdgeKey12_runs {R : ℕ} {rP rQ dst rT0 rT1 rT2 rT3 rT4 rT5 : Fin R}
    (hdist : [rP, rQ, dst, rT0, rT1, rT2, rT3, rT4, rT5].Nodup)
    (s : Store R 12) {pa pb : ℕ} {a b : RecordKeys.Row}
    (hpa : PointAt12 s.heap pa a) (hpb : PointAt12 s.heap pb b)
    (hrp : s.reg rP = .ptr pa) (hrq : s.reg rQ = .ptr pb) :
    let g := s.heap.keys.sup Nat.succ
    ∃ t row, (makeEdgeKey12 rP rQ dst rT0 rT1 rT2 rT3 rT4 rT5).Runs s t 45 (s.size + 1) ∧
      g ∉ s.heap.keys ∧
      t.heap = s.heap.insert g row ∧
      t.reg dst = .ptr g ∧
      row 10 = .nil ∧
      KeyOwned12 s.heap (Finmap.singleton g row) g (RecordKeys.Key.edge a b) ∧
      (∀ r : Fin R, r ≠ dst → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
        t.reg r = s.reg r) := by
  dsimp only
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨_, hPD, hP0, hP1, hP2, hP3, hP4, hP5⟩, ⟨hQD, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5⟩,
    ⟨hD0, hD1, hD2, hD3, hD4, hD5⟩, ⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩ := hdist
  let g := s.heap.keys.sup Nat.succ
  have hfresh : g ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have ⟨rowA, rdA, ha0, ha1, _⟩ := hpa
  have ⟨rowB, rdB, hb0, hb1, _⟩ := hpb
  have hneA : pa ≠ g := fun eq => hfresh (eq ▸ Finmap.mem_of_lookup_eq_some rdA)
  have hneB : pb ≠ g := fun eq => hfresh (eq ▸ Finmap.mem_of_lookup_eq_some rdB)
  let s1 : Store R 12 := ⟨Function.update s.reg dst (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s dst
  have hs1Sz : s1.size = s.size + 1 := by
    change (s.heap.insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert g (fun _ => .nil)).keys = insert g s.heap.keys := by
      ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hfresh]
  have hs1P : s1.reg rP = .ptr pa := (Function.update_of_ne hPD ..).trans hrp
  have hs1Q : s1.reg rQ = .ptr pb := (Function.update_of_ne hQD ..).trans hrq
  have hs1D : s1.reg dst = .ptr g := Function.update_self ..
  have hs1LkA : s1.heap.lookup pa = some rowA := (Finmap.lookup_insert_of_ne _ hneA).trans rdA
  have hs1LkB : s1.heap.lookup pb = some rowB := (Finmap.lookup_insert_of_ne _ hneB).trans rdB
  have hs1LkG : s1.heap.lookup g = some (fun _ => .nil) := Finmap.lookup_insert _
  let s2 := (s1.put rT0 (.scalar a.point.1)).put rT1 (.scalar b.point.1)
  have hevPre : (ops [.read rP 0 rT0, .read rQ 0 rT1] : Script R 12).exec s1 = some s2 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs1P, hs1Q, hs1LkA, hs1LkB, ha0, hb0,
      Function.update_of_ne hQ0, s2]
  have hs20 : s2.reg rT0 = .scalar a.point.1 := by simp [s2, Store.put, Function.update_of_ne h01]
  have hs21 : s2.reg rT1 = .scalar b.point.1 := Function.update_self ..
  have hcross : ∀ (pLo pHi : Fin R) (uLo uHi : ℕ) (xLo xHi : RecordKeys.Row) (hlt : xLo.point.1 < xHi.point.1),
      pLo ≠ rT0 → pLo ≠ rT1 → pLo ≠ rT2 → pLo ≠ rT3 → pLo ≠ rT4 → pLo ≠ rT5 →
      pHi ≠ rT0 → pHi ≠ rT1 → pHi ≠ rT2 → pHi ≠ rT3 → pHi ≠ rT4 → pHi ≠ rT5 →
      s2.reg pLo = .ptr uLo → s2.reg pHi = .ptr uHi →
      PointAt12 s.heap uLo xLo → PointAt12 s.heap uHi xHi →
      uLo ≠ g → uHi ≠ g →
      ∃ t row,
        (Script.seq (ops [
            .read pLo 0 rT0, .read pLo 1 rT1,
            .read pHi 0 rT2, .read pHi 1 rT3,
            .assignment (.arithmetic .sub rT2 rT0 rT0),
            .assignment (.arithmetic .sub rT3 rT1 rT2),
            .assignment (.constant 0 rT4)])
          (.seq (.branch (.less rT2 rT4) (assign (.arithmetic .sub rT4 rT2 rT5)) (assign (.copy rT2 rT5))) (ops [
            .assignment (.arithmetic .add rT0 rT5 rT0),
            .assignment (.constant 3 rT1),
            .write dst 0 rT1, .write dst 1 pLo, .write dst 2 pHi,
            .write dst 4 rT2, .write dst 5 rT0])) : Script R 12).exec s2 = some t ∧
        t.heap = s.heap.insert g row ∧ t.reg dst = .ptr g ∧ row 10 = .nil ∧
        KeyOwned12 s.heap (Finmap.singleton g row) g (.crossing xLo xHi hlt) ∧
        (∀ r : Fin R, r ≠ dst → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
          t.reg r = s.reg r) := by
    intro pLo pHi uLo uHi xLo xHi hlt hL0 hL1 hL2 hL3 hL4 hL5 hH0 hH1 hH2 hH3 hH4 hH5
      hpLo hpHi hptLo hptHi hneLo hneHi
    have ⟨rLo, rdLo, hl0, hl1, _⟩ := hptLo
    have ⟨rHi, rdHi, hh0, hh1, _⟩ := hptHi
    have hlkLo : s2.heap.lookup uLo = some rLo := (Finmap.lookup_insert_of_ne _ hneLo).trans rdLo
    have hlkHi : s2.heap.lookup uHi = some rHi := (Finmap.lookup_insert_of_ne _ hneHi).trans rdHi
    let dx := xHi.point.1 - xLo.point.1
    let dy := xHi.point.2 - xLo.point.2
    let m1 := (((((s2.put rT0 (.scalar dx)).put rT1 (.scalar xLo.point.2)).put
      rT2 (.scalar dy)).put rT3 (.scalar xHi.point.2)).put rT4 (.scalar 0))
    have hm1 : (ops [
        .read pLo 0 rT0, .read pLo 1 rT1,
        .read pHi 0 rT2, .read pHi 1 rT3,
        .assignment (.arithmetic .sub rT2 rT0 rT0),
        .assignment (.arithmetic .sub rT3 rT1 rT2),
        .assignment (.constant 0 rT4)] : Script R 12).exec s2 = some m1 := by
      have htmp : (((((((s2.put rT0 (.scalar xLo.point.1)).put rT1 (.scalar xLo.point.2)).put
          rT2 (.scalar xHi.point.1)).put rT3 (.scalar xHi.point.2)).put rT0 (.scalar dx)).put
          rT2 (.scalar dy)).put rT4 (.scalar 0)) = m1 := by
        simp only [m1, Store.put]
        congr 1
        funext r
        by_cases h4 : r = rT4
        · subst h4; simp
        · by_cases h3 : r = rT3
          · subst h3; simp [h34, Ne.symm h23, Ne.symm h03]
          · by_cases h2 : r = rT2
            · subst h2; simp [h24, h23]
            · by_cases h1 : r = rT1
              · subst h1; simp [h14, h13, h12, Ne.symm h01]
              · by_cases h0 : r = rT0
                · subst h0; simp [h04, h03, h02, h01]
                · simp [h0, h1, h2, h3, h4]
      rw [← htmp]
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
        hpLo, hpHi, hlkLo, hlkHi, hl0, hl1, hh0, hh1, dx, dy,
        Function.update_of_ne hL0, Function.update_of_ne hH0, Function.update_of_ne hH1,
        Function.update_of_ne hH2, Function.update_of_ne h01, Function.update_of_ne (Ne.symm h01),
        Function.update_of_ne h02, Function.update_of_ne h03, Function.update_of_ne (Ne.symm h03),
        Function.update_of_ne h12, Function.update_of_ne h13, Function.update_of_ne h23]
    let m2 := m1.put rT5 (.scalar |dy|)
    have hm2 : (Script.branch (.less rT2 rT4) (assign (.arithmetic .sub rT4 rT2 rT5))
        (assign (.copy rT2 rT5))).exec m1 = some m2 := by
      have h2m : m1.reg rT2 = .scalar dy := by
        simp [m1, Store.put, Function.update_of_ne h24, Function.update_of_ne h23]
      have h4m : m1.reg rT4 = .scalar 0 := Function.update_self ..
      by_cases hn : dy < 0
      · simp [Script.exec, Comparison.target, assign, Atom.exec, Assignment.eval, Arithmetic.eval,
          h2m, h4m, hn, m2, abs_of_neg hn]
      · simp [Script.exec, Comparison.target, assign, Atom.exec, Assignment.eval,
          h2m, h4m, hn, m2, abs_of_nonneg (le_of_not_gt hn)]
    let row : Fin 12 → Word :=
      Function.update (Function.update (Function.update (Function.update (Function.update
        (fun _ => .nil) 0 (.scalar 3)) 1 (.ptr uLo)) 2 (.ptr uHi)) 4 (.scalar dy)) 5 (.scalar (dx + |dy|))
    let t : Store R 12 := ⟨((m2.put rT0 (.scalar (dx + |dy|))).put rT1 (.scalar 3)).reg, s.heap.insert g row⟩
    have hins : m2.heap.insert g row = s.heap.insert g row := by
      apply Finmap.ext_lookup; intro i
      by_cases hi : i = g
      · subst hi; simp
      · simp [m2, m1, s2, s1, Store.put, Finmap.lookup_insert_of_ne _ hi]
    have hm2D : m2.reg dst = .ptr g := by
      simp [m2, m1, s2, Store.put, Function.update_of_ne hD5, Function.update_of_ne hD4,
        Function.update_of_ne hD3, Function.update_of_ne hD2, Function.update_of_ne hD1,
        Function.update_of_ne hD0, hs1D]
    have hm20 : m2.reg rT0 = .scalar dx := by
      simp [m2, m1, Store.put, Function.update_of_ne h05, Function.update_of_ne h04,
        Function.update_of_ne h03, Function.update_of_ne h02, Function.update_of_ne h01]
    have hm22 : m2.reg rT2 = .scalar dy := by
      simp [m2, m1, Store.put, Function.update_of_ne h25, Function.update_of_ne h24, Function.update_of_ne h23]
    have hm25 : m2.reg rT5 = .scalar |dy| := Function.update_self ..
    have hm2Lo : m2.reg pLo = .ptr uLo := by
      simp [m2, m1, Store.put, Function.update_of_ne hL5, Function.update_of_ne hL4,
        Function.update_of_ne hL3, Function.update_of_ne hL2, Function.update_of_ne hL1,
        Function.update_of_ne hL0, hpLo]
    have hm2Hi : m2.reg pHi = .ptr uHi := by
      simp [m2, m1, Store.put, Function.update_of_ne hH5, Function.update_of_ne hH4,
        Function.update_of_ne hH3, Function.update_of_ne hH2, Function.update_of_ne hH1,
        Function.update_of_ne hH0, hpHi]
    have hm2Lk : m2.heap.lookup g = some (fun _ => .nil) := hs1LkG
    have hm3 : (ops [
        .assignment (.arithmetic .add rT0 rT5 rT0),
        .assignment (.constant 3 rT1),
        .write dst 0 rT1, .write dst 1 pLo, .write dst 2 pHi,
        .write dst 4 rT2, .write dst 5 rT0] : Script R 12).exec m2 = some t := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
        hm20, hm25, hm2D, hm2Lo, hm2Hi, hm22, hm2Lk,
        Function.update_of_ne hD0, Function.update_of_ne hD1, Function.update_of_ne hL0,
        Function.update_of_ne hL1, Function.update_of_ne hH0, Function.update_of_ne hH1,
        Function.update_of_ne h01, Function.update_of_ne (Ne.symm h12), Function.update_of_ne (Ne.symm h02),
        t, row, hins]
    refine ⟨t, row, exec_seq hm1 (exec_seq hm2 hm3), rfl, ?_,
      by simp [row], ?_, ?_⟩
    · simp [t, Store.put, Function.update_of_ne hD1, Function.update_of_ne hD0, hm2D]
    · refine ⟨row, by simp, by simp [row, Entry.tag], by simp [row],
        by simp [row, QueryPageMachine.endpoint, QueryPageMachine.bounded, Ratio.contact, dy],
        by simp [row, QueryPageMachine.endpoint, QueryPageMachine.bounded, Ratio.contact, dx, dy],
        by simp [row], by simp [row], by simp [row], by simp [row], by simp [row],
        ⟨uLo, uHi, by simp [row], by simp [row], hptLo, hptHi⟩⟩
    · intro r hD h0 h1 h2 h3 h4 h5
      simp [t, m2, m1, s2, s1, Store.put, Function.update_of_ne hD, Function.update_of_ne h0,
        Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
        Function.update_of_ne h4, Function.update_of_ne h5]
  let body : Script R 12 :=
    Script.seq (ops [.read rP 0 rT0, .read rQ 0 rT1])
      (.branch (.less rT0 rT1)
        (Script.seq (ops [
            .read rP 0 rT0, .read rP 1 rT1,
            .read rQ 0 rT2, .read rQ 1 rT3,
            .assignment (.arithmetic .sub rT2 rT0 rT0),
            .assignment (.arithmetic .sub rT3 rT1 rT2),
            .assignment (.constant 0 rT4)])
          (.seq (.branch (.less rT2 rT4) (assign (.arithmetic .sub rT4 rT2 rT5)) (assign (.copy rT2 rT5))) (ops [
            .assignment (.arithmetic .add rT0 rT5 rT0),
            .assignment (.constant 3 rT1),
            .write dst 0 rT1, .write dst 1 rP, .write dst 2 rQ,
            .write dst 4 rT2, .write dst 5 rT0])))
        (.branch (.less rT1 rT0)
          (Script.seq (ops [
              .read rQ 0 rT0, .read rQ 1 rT1,
              .read rP 0 rT2, .read rP 1 rT3,
              .assignment (.arithmetic .sub rT2 rT0 rT0),
              .assignment (.arithmetic .sub rT3 rT1 rT2),
              .assignment (.constant 0 rT4)])
            (.seq (.branch (.less rT2 rT4) (assign (.arithmetic .sub rT4 rT2 rT5)) (assign (.copy rT2 rT5))) (ops [
              .assignment (.arithmetic .add rT0 rT5 rT0),
              .assignment (.constant 3 rT1),
              .write dst 0 rT1, .write dst 1 rQ, .write dst 2 rP,
              .write dst 4 rT2, .write dst 5 rT0])))
          (ops [
            .assignment (.constant 0 rT0), .write dst 0 rT0,
            .write dst 4 rT0,
            .assignment (.constant 1 rT0), .write dst 5 rT0])))
  have hcost : body.cost ≤ 43 := by simp [body, ops, assign, Script.cost]
  have hs2P : s2.reg rP = .ptr pa := by
    simp [s2, Store.put, Function.update_of_ne hP1, Function.update_of_ne hP0, hs1P]
  have hs2Q : s2.reg rQ = .ptr pb := by
    simp [s2, Store.put, Function.update_of_ne hQ1, Function.update_of_ne hQ0, hs1Q]
  by_cases hlt1 : a.point.1 < b.point.1
  · obtain ⟨t, row, hevB, hth, htD, hr10, hko, htKeep⟩ :=
      hcross rP rQ pa pb a b hlt1 hP0 hP1 hP2 hP3 hP4 hP5 hQ0 hQ1 hQ2 hQ3 hQ4 hQ5
        hs2P hs2Q hpa hpb hneA hneB
    have hev : body.exec s1 = some t :=
      exec_seq hevPre (by simp only [Script.exec, Comparison.target, hs20, hs21, decide_eq_true hlt1]; exact hevB)
    have step2 := (body.sound rT5 hev).1
    refine ⟨t, row, (Routine.seq_runs rT5 step1 step2).mono (by omega) (by rw [hs1Sz]; omega),
      hfresh, hth, htD, hr10, by simp [RecordKeys.Key.edge, hlt1]; exact hko, htKeep⟩
  · by_cases hlt2 : b.point.1 < a.point.1
    · obtain ⟨t, row, hevB, hth, htD, hr10, hko, htKeep⟩ :=
        hcross rQ rP pb pa b a hlt2 hQ0 hQ1 hQ2 hQ3 hQ4 hQ5 hP0 hP1 hP2 hP3 hP4 hP5
          hs2Q hs2P hpb hpa hneB hneA
      have hev : body.exec s1 = some t :=
        exec_seq hevPre (by simp only [Script.exec, Comparison.target, hs20, hs21, decide_eq_false hlt1, decide_eq_true hlt2]; exact hevB)
      have step2 := (body.sound rT5 hev).1
      refine ⟨t, row, (Routine.seq_runs rT5 step1 step2).mono (by omega) (by rw [hs1Sz]; omega),
        hfresh, hth, htD, hr10, by simp [RecordKeys.Key.edge, hlt1, hlt2]; exact hko, htKeep⟩
    · let row : Fin 12 → Word :=
        Function.update (Function.update (Function.update (fun _ => .nil) 0 (.scalar 0)) 4 (.scalar 0)) 5 (.scalar 1)
      let t : Store R 12 := ⟨s2.put rT0 (.scalar 1) |>.reg, s.heap.insert g row⟩
      have hins : s2.heap.insert g row = s.heap.insert g row := by
        apply Finmap.ext_lookup; intro i
        by_cases hi : i = g
        · subst hi; simp
        · simp [s2, s1, Store.put, Finmap.lookup_insert_of_ne _ hi]
      have hs2D : s2.reg dst = .ptr g := by
        simp [s2, Store.put, Function.update_of_ne hD1, Function.update_of_ne hD0, hs1D]
      have hs2LkG : s2.heap.lookup g = some (fun _ => .nil) := hs1LkG
      have hevZ : (ops [
          .assignment (.constant 0 rT0), .write dst 0 rT0,
          .write dst 4 rT0,
          .assignment (.constant 1 rT0), .write dst 5 rT0] : Script R 12).exec s2 = some t := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2D, hs2LkG,
          Function.update_of_ne hD0, t, row, hins]
      have hev : body.exec s1 = some t :=
        exec_seq hevPre (by simp only [Script.exec, Comparison.target, hs20, hs21, decide_eq_false hlt1, decide_eq_false hlt2]; exact hevZ)
      have step2 := (body.sound rT5 hev).1
      refine ⟨t, row, (Routine.seq_runs rT5 step1 step2).mono (by omega) (by rw [hs1Sz]; omega),
        hfresh, rfl, by simp [t, Store.put, Function.update_of_ne hD0, hs2D, g], by simp [row], ?_, ?_⟩
      · simp only [RecordKeys.Key.edge, hlt1, hlt2, ↓reduceDIte]
        exact ⟨row, by simp, by simp [row, Entry.tag], by simp [row],
          by simp [row, QueryPageMachine.endpoint, Ratio.scalar],
          by simp [row, QueryPageMachine.endpoint, Ratio.scalar],
          by simp [row], by simp [row], by simp [row], by simp [row], by simp [row],
          by simp [row]⟩
      · intro r hD h0 h1 _ _ _ _
        simp [t, s2, s1, Store.put, Function.update_of_ne hD, Function.update_of_ne h0, Function.update_of_ne h1]

end DCH.Unified.Bootstrap.PolyPage
