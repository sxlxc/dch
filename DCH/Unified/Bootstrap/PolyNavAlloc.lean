module

public import DCH.Unified.Bootstrap.PolyNavSplit
import Mathlib.Tactic

/-! Polymorphic 12-field line/node allocation and complete hardware-`.release`
epoch teardown (`allocLineRec`, `allocDirNode`, `polyNavClear`) over
`PolyNav.NavRep S` for ANY `S : PhysSecondary hp X`.

- `BucketRep.absorb_nonFleet` / `BucketRep.replace_nonFleet`: generic subheap
  absorption/replacement lemmas for non-fleet, non-registry rows (pages, keys,
  directory nodes).
- `allocLineRec S`: allocates a fresh line descriptor + 3 incidence lanes via
  `regAlloc12 false`, allocates permanent `loBnd`/`hiBnd` `Key.zero` cells,
  links `d[6..7]`, chains `d[10]` onto `lineArW`, and writes `tkAddr[6] := d`
  (preserving `tickets` fields `0..5, 7..11` and `PointAt12` completely).
- `allocDirNode S`: allocates directory node `r` + permanent extent keys
  `loExt`/`hiExt` (copied from `loSrc`/`hiSrc`), attaches a resident empty
  secondary via `S.create`, allocates its registry head + 3 lanes via
  `regAlloc12 true`, links `r[8] := head u`, and chains `r[10]` onto `nodeArW`.
- `polyNavClear S`: walks `nodeOrder` (`S.clear` + `Barrier.freeReg` on bridge
  header `a` + `sweepFromReg 0` on page arena `r[4]` + 7 `Barrier.freeReg` calls
  on `loExt, hiExt, 3 lanes, head, r`) and `lineOrder` (6 `Barrier.freeReg`
  calls on `loBnd, hiBnd, 3 lanes, lPtr`), releasing 100% of `owned \ tickets`
  with ZERO allocations (`peak = s.size`) in `≤ (S.clearC + 60) * (owned.keys.card + 1)`
  steps, leaving `t.heap = tickets ∪ frame` literally! -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavAlloc
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open scoped Classical

/-! ### 1. Generic Non-Fleet Heap & `BucketRep` Lemmas -/

section Helpers
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

theorem rows_keys_insert {F : ℕ} (h : Rows F) (a : ℕ) (r : Fin F → Word) :
    (h.insert a r).keys = insert a h.keys := by
  ext x; simp [Finmap.mem_keys, Finmap.mem_insert]

theorem rows_union_card {F : ℕ} {a b : Rows F} (hdis : a.Disjoint b) :
    (a ∪ b).keys.card = a.keys.card + b.keys.card := by
  rw [Finmap.keys_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro x h1 h2
  exact hdis x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)

theorem rows_disj_symm {F : ℕ} {a b : Rows F} (h : a.Disjoint b) : b.Disjoint a :=
  fun x h1 h2 => h x h2 h1

theorem finmap_eq_empty_of_keys {h : Rows 12} (hk : h.keys = ∅) : h = ∅ := by
  apply Finmap.ext_lookup; intro a
  have hnm : a ∉ h := fun hm => by
    have : a ∈ h.keys := Finmap.mem_keys.mpr hm
    rw [hk] at this; exact Finset.notMem_empty a this
  rw [Finmap.lookup_eq_none.mpr hnm, Finmap.lookup_empty]

theorem erase_union_left {p r : Rows 12} {a : ℕ}
    (haP : a ∈ p) (hdis : p.Disjoint r) :
    (p ∪ r).erase a = (p.erase a) ∪ r := by
  apply Finmap.ext_lookup; intro x
  by_cases hx : x = a
  · subst x
    have h1 : a ∉ p.erase a := fun h => (Finmap.mem_erase.mp h).1 rfl
    have h2 : a ∉ r := fun h => hdis a haP h
    rw [Finmap.lookup_erase, Finmap.lookup_union_right h1, Finmap.lookup_eq_none.mpr h2]
  · rw [Finmap.lookup_erase_ne hx]
    by_cases hxp : x ∈ p
    · rw [Finmap.lookup_union_left hxp,
        Finmap.lookup_union_left (Finmap.mem_erase.mpr ⟨hx, hxp⟩), Finmap.lookup_erase_ne hx]
    · have hxnp : x ∉ p.erase a := fun h => hxp (Finmap.mem_erase.mp h).2
      rw [Finmap.lookup_union_right hxp, Finmap.lookup_union_right hxnp]

theorem insert_union_left {p r : Rows 12} {a : ℕ} {row : Fin 12 → Word} :
    (p ∪ r).insert a row = (p.insert a row) ∪ r := by
  apply Finmap.ext_lookup; intro x
  by_cases hx : x = a
  · subst x; rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)),
      Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ hx]
    by_cases hxp : x ∈ p
    · rw [Finmap.lookup_union_left hxp,
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hxp)), Finmap.lookup_insert_of_ne _ hx]
    · have hxnp : x ∉ p.insert a row := fun h =>
        (Finmap.mem_insert.mp h).elim (fun e => hx e) hxp
      rw [Finmap.lookup_union_right hxp, Finmap.lookup_union_right hxnp]

/-- Updating a non-fleet row in `owned` preserves `BucketRep S` if it does not touch
registry addresses (`c.nodes.live`), directory `r[1..2]` (`resSet`), or `fleetKeys`,
and keeps fields `0..5` closed inside `owned.keys \ fleetKeys` (or a resident header). -/
theorem BucketRep.replace_nonFleet {S : PhysSecondary hp X}
    {c e page point owned owned' resSet slot db}
    (hb : BucketRep S c e page point owned resSet slot db)
    (hkeepReg : ∀ k ref, ref ∈ c.nodes.live →
      owned'.lookup (Registry.Native.loc c k ref) = owned.lookup (Registry.Native.loc c k ref))
    (hkeepFl : ∀ i ∈ fleetKeys resSet slot, owned'.lookup i = owned.lookup i)
    (hkeepRes : ∀ r ∈ resSet, ∀ rRow, owned.lookup r = some rRow →
      ∃ rRow', owned'.lookup r = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2)
    (hclosed' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header)) :
    BucketRep S c e page point owned' resSet slot db := by
  have hreg' : Registry.Native.At c e (Barrier.projectN 6 owned') db.links :=
    hb.reg.mono (fun k ref href => by
      rw [Barrier.projectN_lookup, hkeepReg k ref href, ← Barrier.projectN_lookup])
  have hregIn' : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c k ref ∈ owned'.keys := by
    intro k ref href
    obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (hb.regIn k ref href))
    exact Finmap.mem_of_lookup_eq_some ((hkeepReg k ref href).trans rd)
  have hfleet' : FleetRep S owned' resSet slot :=
    hb.fleet.congr_outside hkeepRes hkeepFl
  refine ⟨hreg', hb.regClosed, hregIn', hfleet', ?_, hb.pageInj, ?_, hb.pointInj,
    hb.disjRegFleet, hb.disjRegRes, hclosed'⟩
  · intro u hu
    obtain ⟨hr, ⟨hRow, hRd, h3⟩, hmod, hpts, hhist⟩ := hb.pages u hu
    exact ⟨hr, ⟨hRow, (hkeepReg none (.head u) hu).trans hRd, h3⟩, hmod, hpts, hhist⟩
  · intro i hi
    obtain ⟨lRow, lRd, l4, l5⟩ := hb.lines i hi
    exact ⟨lRow, (hkeepReg none (.line i) hi).trans lRd, l4, l5⟩

/-- Absorb a fresh disjoint non-fleet subheap `extra` into `owned`, preserving `BucketRep S`. -/
theorem BucketRep.absorb_nonFleet {S : PhysSecondary hp X}
    {c e page point owned extra resSet slot db}
    (hb : BucketRep S c e page point owned resSet slot db)
    (hdis : extra.Disjoint owned)
    (hexClosed6 : ∀ j row, extra.lookup j = some row →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ (extra ∪ owned).keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header)) :
    BucketRep S c e page point (extra ∪ owned) resSet slot db := by
  have hkeepOwn : ∀ j ∈ owned.keys, (extra ∪ owned).lookup j = owned.lookup j := fun j hj =>
    Finmap.lookup_union_right (fun hm => hdis j hm (Finmap.mem_keys.mp hj))
  refine BucketRep.replace_nonFleet hb
    (fun k ref href => hkeepOwn _ (hb.regIn k ref href))
    (fun i hi => hkeepOwn i (hb.fleet.keys_sub hi))
    (fun r hr rRow rd => ⟨rRow, (hkeepOwn r (Finmap.mem_of_lookup_eq_some rd)).trans rd, rfl, rfl⟩)
    (fun j row rd hjNF f a hf => ?_)
  by_cases hjE : j ∈ extra
  · rw [Finmap.lookup_union_left hjE] at rd
    exact hexClosed6 j row rd f a hf
  · rw [Finmap.lookup_union_right hjE] at rd
    rcases hb.closedNonFleet6 j row rd hjNF f a hf with h1 | h2
    · left
      rw [Finset.mem_sdiff] at h1 ⊢
      rw [Finmap.keys_union]
      exact ⟨Finset.mem_union_right _ h1.1, h1.2⟩
    · exact .inr h2

/-- Helper: `RegisterMap.runs` instantiated with an embedding `emb` directly
produces the updated outer `Store`. -/
theorem regMap_emb_runs {R R' F : ℕ} (P : Routine R F) (emb : Fin R ↪ Fin R')
    (s : Store R' F) {t0 : Store R F} {k p : ℕ}
    (hrun : P.Runs ⟨s.reg ∘ emb, s.heap⟩ t0 k p) :
    ∃ t : Store R' F,
      (RegisterMap.program P emb).Runs s t k p ∧
      t.heap = t0.heap ∧
      (∀ r : Fin R, t.reg (emb r) = t0.reg r) ∧
      (∀ r : Fin R', r ∉ Set.range emb → t.reg r = s.reg r) := by
  have h1 := RegisterMap.runs P emb s.reg (show P.Runs (RegisterMap.gather emb s) t0 k p from hrun)
  rw [RegisterMap.store_gather] at h1
  refine ⟨RegisterMap.store emb s.reg t0, h1, rfl,
    fun r => RegisterMap.inside emb s.reg t0.reg r,
    fun r hr => RegisterMap.outside emb s.reg t0.reg (fun j eq => hr ⟨j, eq⟩)⟩

theorem size_erase_le {R F : ℕ} (s : Store R F) (a : ℕ) :
    (Store.mk s.reg (s.heap.erase a)).size ≤ s.size := by
  change (s.heap.erase a).keys.card ≤ s.heap.keys.card
  rw [Finmap.keys_erase]
  exact Finset.card_erase_le

theorem nodup_of_toFinset_card {α : Type*} [DecidableEq α] {xs : List α}
    (h : xs.toFinset.card = xs.length) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ rest
    · have hmem : a ∈ rest.toFinset := List.mem_toFinset.mpr ha
      rw [Finset.insert_eq_of_mem hmem] at h
      have hle : rest.toFinset.card ≤ rest.length := List.toFinset_card_le rest
      omega
    · have hnot : a ∉ rest.toFinset := fun m => ha (List.mem_toFinset.mp m)
      rw [Finset.card_insert_of_notMem hnot] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

/-- Helper: executing a 1-step `Barrier.freeReg` on a live address in `s.heap`. -/
theorem freeReg_runs_of_live {R F : ℕ} (s : Store R F) (r : Fin R) {a : ℕ}
    (hr : s.reg r = .ptr a) (ha : a ∈ s.heap.keys) :
    (Barrier.freeReg (R := R) (F := F) r).Runs s ⟨s.reg, s.heap.erase a⟩ 1 s.size :=
  Barrier.freeReg_runs s r hr ha

end Helpers

/-! ### 2. Line Descriptor & Permanent Bound Allocation (`allocLineRec`) -/

section LineAlloc
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Load `(tkAddr, x, y)` into `embRegN 0..2` before calling `regAlloc12 false`. -/
def allocLinePrep (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.assignment (.copy (nR S 0) (embRegN S 0)),
       .read (nR S 0) 0 (embRegN S 1),
       .read (nR S 0) 1 (embRegN S 2)]

/-- Link `d[6] := loBnd`, `d[7] := hiBnd`, `d[10] := lineArW`, `tkAddr[6] := d`,
and advance `nR 1 := d`. -/
def allocLineLink (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.write (nR S 2) 6 (nR S 3),
       .write (nR S 2) 7 (nR S 4),
       .write (nR S 2) 10 (nR S 1),
       .write (nR S 0) 6 (nR S 2),
       .assignment (.copy (nR S 2) (nR S 1))]

/-- Allocate a fresh line descriptor + 3 incidence lanes + permanent `loBnd`/`hiBnd`
`Key.zero` rows, chain `d[10]` onto `lineArW`, and link `tkAddr[6] := d`.
- Inputs: `nR 0 = .ptr (tkAddr i)`, `nR 1 = lineArW`, `nR 19 = .nil`.
- Outputs: `nR 1 = .ptr d` (new `lineArW`), `nR 2 = .ptr d` (line descriptor),
  `nR 0` unchanged; `nR 5..16, 18, 19` preserved. -/
def allocLineRec (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) ((allocLinePrep S).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program (regAlloc12 false) (embRegN S))
  (.seq (nR S 17) ((assign (.copy (embRegN S 3) (nR S 2)) : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (Barrier.allocReg (nR S 3))
  (.seq (nR S 17) ((writeZeroKey S (nR S 3) (nR S 17)).code (nR S 17))
  (.seq (nR S 17) (Barrier.allocReg (nR S 4))
  (.seq (nR S 17) ((writeZeroKey S (nR S 4) (nR S 17)).code (nR S 17))
    ((allocLineLink S).code (nR S 17))))))))

theorem allocLineRec_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m}
    {i : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hiFresh : i ∉ lineSet)
    (hbnd0 : m.bounds i = (.zero, .zero))
    (hptFresh : ∀ j ∈ lineSet, point j ≠ point i)
    (hptTk : PointAt12 tickets (tkAddr i) (RecordKeys.Row.ofPoint tag (point i)))
    (r0 : s.reg (nR S 0) = .ptr (tkAddr i))
    (r1 : s.reg (nR S 1) = lineArW) :
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory)
      (aLo aHi : ℕ) (tickets' owned' : Rows 12) (tkRow0 : Fin 12 → Word),
      (allocLineRec S).Runs s t 150 (s.size + 6) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      tickets.lookup (tkAddr i) = some tkRow0 ∧
      tickets' = tickets.insert (tkAddr i) (Function.update tkRow0 6 (.ptr (c'.nodes.address (.line i)))) ∧
      c'.nodes.live = insert (.line i) c.nodes.live ∧
      (∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c' k ref = Registry.Native.loc c k ref) ∧
      NavRep S c' (Registry.Native.moreExtra e (.line i)) addr loExt hiExt
        (Function.update loBnd i aLo) (Function.update hiBnd i aHi) tkAddr pgSlot point tag
        tickets' owned' resSet (insert i lineSet) slot
        rootW nodeArW (.ptr (c'.nodes.address (.line i))) nodeOrder (i :: lineOrder) m ∧
      nonFleet owned' resSet slot = nonFleet owned resSet slot + 6 ∧
      (∀ j ∈ owned.keys, j ≠ tkAddr i → owned'.lookup j = owned.lookup j) ∧
      t.reg (nR S 0) = .ptr (tkAddr i) ∧
      t.reg (nR S 1) = .ptr (c'.nodes.address (.line i)) ∧
      t.reg (nR S 2) = .ptr (c'.nodes.address (.line i)) ∧
      (∀ k : Fin 20, 5 ≤ k.val → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) ∧
      (∀ j ∉ owned.keys, ∀ row, owned'.lookup j = some row →
        ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∉ owned.keys ∨ a = tkAddr i) := by
  obtain ⟨tkRow0, htkRd, htk0, htk1, htk3⟩ := hptTk
  have htkInTk : tkAddr i ∈ tickets.keys := Finmap.mem_of_lookup_eq_some htkRd
  have htkOwnRd : owned.lookup (tkAddr i) = some tkRow0 := hn.ticketsSub (tkAddr i) tkRow0 htkRd
  have htkInOwn : tkAddr i ∈ owned.keys := Finmap.mem_of_lookup_eq_some htkOwnRd
  have htkHeapRd : s.heap.lookup (tkAddr i) = some tkRow0 := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp htkInOwn), htkOwnRd]
  -- Step 1: `allocLinePrep`
  let s1 := ((s.put (embRegN S 0) (.ptr (tkAddr i))).put
    (embRegN S 1) (.scalar (point i).1)).put (embRegN S 2) (.scalar (point i).2)
  have hne_0_1 : embRegN S 0 ≠ embRegN S 1 := (embRegN S).injective.ne (by decide)
  have hne_0_2 : embRegN S 0 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hne_1_2 : embRegN S 1 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hev1 : (allocLinePrep S).exec s = some s1 := by
    simp only [allocLinePrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      r0, htkHeapRd, htk0, htk1, RecordKeys.Row.ofPoint,
      Function.update_of_ne (nR_ne_embRegN S 0 0), Function.update_of_ne (nR_ne_embRegN S 0 1),
      Option.bind_some, Pure.pure, Bind.bind]
    rfl
  have step1 := ((allocLinePrep S).sound (nR S 17) hev1).1
  have hs1_emb0 : s1.reg (embRegN S 0) = .ptr (tkAddr i) := by
    simp [s1, Store.put, hne_0_2, hne_0_1]
  have hs1_emb1 : s1.reg (embRegN S 1) = .scalar (point i).1 := by
    simp [s1, Store.put, hne_1_2]
  have hs1_emb2 : s1.reg (embRegN S 2) = .scalar (point i).2 := by
    simp [s1, Store.put]
  have hs1_nR : ∀ k : Fin 20, s1.reg (nR S k) = s.reg (nR S k) := fun k => by
    simp [s1, Store.put, nR_ne_embRegN S k 2, nR_ne_embRegN S k 1, nR_ne_embRegN S k 0]
  -- Step 2: `regAlloc12 false` via `embRegN S`
  have hiNotLive : Incidence.Ref.line i ∉ c.nodes.live := fun h => hiFresh ((hn.liveLines i).mp h)
  obtain ⟨t2Sub, regRows, d, f, run2Sub, ht2SubH, hregDisO, hregDisF, hbuilt, hregKeys, hregExt, ht2Sub3, _⟩ :=
    regAlloc12_runs (.line i) (tkAddr i) ⟨s1.reg ∘ embRegN S, s1.heap⟩ hheap hdisOF
      hn.bkt.closed6 htkInOwn hs1_emb0
      (fun a eq => by change s1.reg (embRegN S 1) = .ptr a at eq; rw [hs1_emb1] at eq; cases eq)
      (fun a eq => by change s1.reg (embRegN S 2) = .ptr a at eq; rw [hs1_emb2] at eq; cases eq)
  obtain ⟨s2, step2, hs2h, hs2Emb, hs2Out⟩ := regMap_emb_runs (regAlloc12 false) (embRegN S) s1 run2Sub
  have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k =>
    (hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embRegN S k j hj.symm)).trans (hs1_nR k)
  have hs2_emb3 : s2.reg (embRegN S 3) = .ptr d := (hs2Emb 3).trans ht2Sub3
  -- Step 3: copy `embRegN S 3` → `nR S 2`
  let s3 := s2.put (nR S 2) (.ptr d)
  have hev3 : (assign (.copy (embRegN S 3) (nR S 2)) : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, hs2_emb3, s3]
  have step3 := ((assign (.copy (embRegN S 3) (nR S 2)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
  -- Step 4: `allocReg (nR S 3)` + `writeZeroKey` for `loBnd`
  let aLo := s3.heap.keys.sup Nat.succ
  have haLoFresh : aLo ∉ s3.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  let s4a : Store (NavRegs S) 12 := ⟨Function.update s3.reg (nR S 3) (.ptr aLo), s3.heap.insert aLo (fun _ => .nil)⟩
  have step4a : (Barrier.allocReg (nR S 3)).Runs s3 s4a 1 (s3.size + 1) := Barrier.allocReg_runs s3 (nR S 3)
  obtain ⟨rowLo, hev4b, hkeyLo4b, hlo10, hloKeep⟩ := writeZeroKey_exec S (nR S 3) (nR S 17)
    (nR_ne (by decide : (3 : Fin 20) ≠ 17)) s4a (tickets := tickets)
    (Function.update_self ..) (Finmap.lookup_insert ..) rfl rfl rfl rfl rfl rfl
  let s4b : Store (NavRegs S) 12 := ⟨Function.update s4a.reg (nR S 17) (.scalar 1), s4a.heap.insert aLo rowLo⟩
  have step4b := ((writeZeroKey S (nR S 3) (nR S 17)).sound (nR S 17) hev4b).1
  -- Step 5: `allocReg (nR S 4)` + `writeZeroKey` for `hiBnd`
  let aHi := s4b.heap.keys.sup Nat.succ
  have haHiFresh : aHi ∉ s4b.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  have haHiNeLo : aHi ≠ aLo := fun eq => haHiFresh (eq ▸ Finmap.mem_of_lookup_eq_some (Finmap.lookup_insert ..))
  let s5a : Store (NavRegs S) 12 := ⟨Function.update s4b.reg (nR S 4) (.ptr aHi), s4b.heap.insert aHi (fun _ => .nil)⟩
  have step5a : (Barrier.allocReg (nR S 4)).Runs s4b s5a 1 (s4b.size + 1) := Barrier.allocReg_runs s4b (nR S 4)
  obtain ⟨rowHi, hev5b, hkeyHi5b, hhi10, hhiKeep⟩ := writeZeroKey_exec S (nR S 4) (nR S 17)
    (nR_ne (by decide : (4 : Fin 20) ≠ 17)) s5a (tickets := tickets)
    (Function.update_self ..) (Finmap.lookup_insert ..) rfl rfl rfl rfl rfl rfl
  let s5b : Store (NavRegs S) 12 := ⟨Function.update s5a.reg (nR S 17) (.scalar 1), s5a.heap.insert aHi rowHi⟩
  have step5b := ((writeZeroKey S (nR S 4) (nR S 17)).sound (nR S 17) hev5b).1
  -- Establish addresses and distinctness before Step 6 (`allocLineLink`)
  have hs3h : s3.heap = regRows ∪ (owned ∪ frame) := hs2h.trans ht2SubH
  have haLoNotReg : aLo ∉ regRows.keys := fun hm =>
    haLoFresh (by rw [hs3h, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have haLoNotOwn : aLo ∉ owned.keys := fun hm =>
    haLoFresh (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hm))
  have haLoNotFrame : aLo ∉ frame.keys := fun hm =>
    haLoFresh (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hm))
  have hs4bKeys : s4b.heap.keys = insert aLo s3.heap.keys := by
    change (s4a.heap.insert aLo rowLo).keys = _
    rw [rows_keys_insert]; change insert aLo (s3.heap.insert aLo _).keys = _
    rw [rows_keys_insert, Finset.insert_idem]
  have haHiNotS3 : aHi ∉ s3.heap.keys := fun hm => haHiFresh (hs4bKeys ▸ Finset.mem_insert_of_mem hm)
  have haHiNotReg : aHi ∉ regRows.keys := fun hm =>
    haHiNotS3 (by rw [hs3h, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have haHiNotOwn : aHi ∉ owned.keys := fun hm =>
    haHiNotS3 (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hm))
  have haHiNotFrame : aHi ∉ frame.keys := fun hm =>
    haHiNotS3 (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hm))
  have hdInReg : d ∈ regRows.keys := by
    rw [hregKeys]; exact List.mem_toFinset.mpr (List.mem_cons_self)
  have hdNotOwn : d ∉ owned.keys := fun hm => hregDisO d (Finmap.mem_keys.mp hdInReg) (Finmap.mem_keys.mp hm)
  have hdNeTk : d ≠ tkAddr i := fun eq => hdNotOwn (eq ▸ htkInOwn)
  have hdNeLo : d ≠ aLo := fun eq => haLoNotReg (eq ▸ hdInReg)
  have hdNeHi : d ≠ aHi := fun eq => haHiNotReg (eq ▸ hdInReg)
  have htkNeLo : tkAddr i ≠ aLo := fun eq => haLoNotOwn (eq ▸ htkInOwn)
  have htkNeHi : tkAddr i ≠ aHi := fun eq => haHiNotOwn (eq ▸ htkInOwn)
  have hs5bHeap : s5b.heap = (s3.heap.insert aLo rowLo).insert aHi rowHi := by
    apply Finmap.ext_lookup; intro x
    change (((s4a.heap.insert aLo rowLo).insert aHi (fun _ => .nil)).insert aHi rowHi).lookup x = _
    by_cases hxHi : x = aHi
    · subst hxHi; simp
    · rw [Finmap.lookup_insert_of_ne _ hxHi, Finmap.lookup_insert_of_ne _ hxHi, Finmap.lookup_insert_of_ne _ hxHi]
      by_cases hxLo : x = aLo
      · subst hxLo; simp
      · rw [Finmap.lookup_insert_of_ne _ hxLo, Finmap.lookup_insert_of_ne _ hxLo]
        exact (Finmap.lookup_insert_of_ne _ hxLo).symm
  obtain ⟨dRow0, hdRow0Rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hdInReg)
  have hd5bRd : s5b.heap.lookup d = some dRow0 := by
    rw [hs5bHeap, Finmap.lookup_insert_of_ne _ hdNeHi, Finmap.lookup_insert_of_ne _ hdNeLo,
      hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]
  have htk5bRd : s5b.heap.lookup (tkAddr i) = some tkRow0 := by
    have hnotReg : tkAddr i ∉ regRows := fun hm => hregDisO _ hm (Finmap.mem_keys.mp htkInOwn)
    rw [hs5bHeap, Finmap.lookup_insert_of_ne _ htkNeHi, Finmap.lookup_insert_of_ne _ htkNeLo,
      hs3h, Finmap.lookup_union_right hnotReg, Finmap.lookup_union_left (Finmap.mem_keys.mp htkInOwn), htkOwnRd]
  have hs5b_nR : ∀ k : Fin 20, k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 17 → s5b.reg (nR S k) = s.reg (nR S k) := by
    intro k h2 h3 h4 h17
    change Function.update (Function.update (Function.update (Function.update (Function.update s2.reg
      (nR S 2) (.ptr d)) (nR S 3) (.ptr aLo)) (nR S 17) (.scalar 1)) (nR S 4) (.ptr aHi))
      (nR S 17) (.scalar 1) (nR S k) = _
    rw [Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h4),
      Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h3),
      Function.update_of_ne (nR_ne h2)]
    exact hs2_nR k
  have hs5b_0 : s5b.reg (nR S 0) = .ptr (tkAddr i) := (hs5b_nR 0 (by decide) (by decide) (by decide) (by decide)).trans r0
  have hs5b_1 : s5b.reg (nR S 1) = lineArW := (hs5b_nR 1 (by decide) (by decide) (by decide) (by decide)).trans r1
  have hs5b_2 : s5b.reg (nR S 2) = .ptr d := by
    simp [s5b, s5a, s4b, s4a, s3, Store.put, nR_ne (by decide : (2 : Fin 20) ≠ 17),
      nR_ne (by decide : (2 : Fin 20) ≠ 4), nR_ne (by decide : (2 : Fin 20) ≠ 3)]
  have hs5b_3 : s5b.reg (nR S 3) = .ptr aLo := by
    simp [s5b, s5a, s4b, s4a, nR_ne (by decide : (3 : Fin 20) ≠ 17),
      nR_ne (by decide : (3 : Fin 20) ≠ 4)]
  have hs5b_4 : s5b.reg (nR S 4) = .ptr aHi := by
    simp [s5b, s5a, nR_ne (by decide : (4 : Fin 20) ≠ 17)]
  -- Step 6: `allocLineLink S`
  let dRowNew : Fin 12 → Word :=
    Function.update (Function.update (Function.update dRow0 6 (.ptr aLo)) 7 (.ptr aHi)) 10 lineArW
  let tkRowNew : Fin 12 → Word := Function.update tkRow0 6 (.ptr d)
  let tHeap : Rows 12 := (s5b.heap.insert d dRowNew).insert (tkAddr i) tkRowNew
  let t : Store (NavRegs S) 12 := ⟨Function.update s5b.reg (nR S 1) (.ptr d), tHeap⟩
  have hev6 : (allocLineLink S).exec s5b = some t := by
    simp only [allocLineLink, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs5b_0, hs5b_1, hs5b_2, hs5b_3, hs5b_4, hd5bRd, htk5bRd,
      Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ hdNeTk.symm,
      Option.bind_some, Pure.pure, Bind.bind]
    congr 1
    refine PointerMachine.Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    apply Finmap.ext_lookup; intro x
    by_cases hxTk : x = tkAddr i
    · subst hxTk; simp [tHeap, tkRowNew]
    · by_cases hxD : x = d
      · subst hxD; simp [tHeap, dRowNew, hdNeTk]
      · simp [tHeap, Finmap.lookup_insert_of_ne _ hxTk, Finmap.lookup_insert_of_ne _ hxD]
  have step6 := ((allocLineLink S).sound (nR S 17) hev6).1
  -- Assemble full `Runs`
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) step4a
    (Routine.seq_runs (nR S 17) step4b
    (Routine.seq_runs (nR S 17) step5a
    (Routine.seq_runs (nR S 17) step5b step6))))))
  -- Sizes
  have hs3Sz : s3.size = s.size + 4 := by
    change s3.heap.keys.card = s.heap.keys.card + 4
    have hdisRF : regRows.Disjoint (owned ∪ frame) := fun x h1 h2 =>
      (Finmap.mem_union.mp h2).elim (hregDisO x h1) (hregDisF x h1)
    rw [hs3h, rows_union_card hdisRF, hheap, hregKeys, List.toFinset_card_of_nodup hbuilt.distinct]
    simp only [Registry.Native.addresses, Registry.Native.lanes, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil]
    omega
  have hs4aSz : s4a.size = s.size + 5 := by
    change (s3.heap.insert aLo _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem haLoFresh]; exact congrArg (· + 1) hs3Sz
  have hs4bSz : s4b.size = s.size + 5 := by
    change s4b.heap.keys.card = _
    rw [hs4bKeys, Finset.card_insert_of_notMem haLoFresh]; exact congrArg (· + 1) hs3Sz
  have hs5aSz : s5a.size = s.size + 6 := by
    change (s4b.heap.insert aHi _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem haHiFresh]; exact congrArg (· + 1) hs4bSz
  have hs5bSz : s5b.size = s.size + 6 := by
    have h5bK : s5b.heap.keys = insert aHi s4b.heap.keys := by
      rw [hs5bHeap, rows_keys_insert, rows_keys_insert, hs4bKeys]
    change s5b.heap.keys.card = _
    rw [h5bK, Finset.card_insert_of_notMem haHiFresh]; exact congrArg (· + 1) hs4bSz
  -- Build `tickets'`, `owned'`, `c'`
  let c' := Registry.Native.extendedDirectory c (.line i) (Registry.Native.index d f)
    (hbuilt.fresh_for hn.bkt.reg) hbuilt.injective
  have hc'Live : c'.nodes.live = insert (.line i) c.nodes.live := rfl
  have hc'Loc : ∀ k ref, Registry.Native.loc c' k ref =
      if ref = .line i then Registry.Native.index d f k else Registry.Native.loc c k ref := by
    intro k ref; cases k <;> exact Function.update_apply ..
  have hc'Stable : ∀ k ref, ref ∈ c.nodes.live →
      Registry.Native.loc c' k ref = Registry.Native.loc c k ref := by
    intro k ref href
    rw [hc'Loc, ite_eq_right (fun eq => hiNotLive (by rw [← eq]; exact href))]
  have hc'LineD : c'.nodes.address (.line i) = d := (hc'Loc none (.line i)).trans (by simp [Registry.Native.index])
  let tickets' : Rows 12 := tickets.insert (tkAddr i) tkRowNew
  let ownedMid : Rows 12 := regRows ∪ owned
  let owned' : Rows 12 := ((((ownedMid.insert aLo rowLo).insert aHi rowHi).insert d dRowNew).insert (tkAddr i) tkRowNew)
  have hownMidDisF : ownedMid.Disjoint frame := fun x h1 h2 =>
    (Finmap.mem_union.mp h1).elim (fun h => hregDisF x h h2) (fun h => hdisOF x h h2)
  have hown'DisF : owned'.Disjoint frame := by
    intro x h1 h2
    have h2k : x ∈ frame.keys := Finmap.mem_keys.mpr h2
    have h1k : x ∈ owned'.keys := Finmap.mem_keys.mpr h1
    simp only [owned', rows_keys_insert, Finset.mem_insert] at h1k
    rcases h1k with rfl | rfl | rfl | rfl | hm
    · exact hdisOF _ (Finmap.mem_keys.mp htkInOwn) h2
    · exact hregDisF _ (Finmap.mem_keys.mp hdInReg) h2
    · exact haHiNotFrame h2k
    · exact haLoNotFrame h2k
    · exact hownMidDisF x (Finmap.mem_keys.mp hm) h2
  have htHeapEq : t.heap = owned' ∪ frame := by
    change tHeap = _
    simp only [tHeap, hs5bHeap, hs3h, owned', ownedMid, ← Finmap.union_assoc, insert_union_left]
  -- Exact keys of `owned'`
  have hown'Keys : owned'.keys = insert aHi (insert aLo (regRows.keys ∪ owned.keys)) := by
    have hdM : d ∈ insert aHi (insert aLo (regRows.keys ∪ owned.keys)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hdInReg))
    have htkM : tkAddr i ∈ insert aHi (insert aLo (regRows.keys ∪ owned.keys)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ htkInOwn))
    simp only [owned', ownedMid, rows_keys_insert, Finmap.keys_union]
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htkM), Finset.insert_eq_of_mem hdM]
  -- Lookup agreement on `owned'`
  have hown'LookupOld : ∀ j ∈ owned.keys, j ≠ tkAddr i → owned'.lookup j = owned.lookup j := by
    intro j hj hneTk
    have hneD : j ≠ d := fun eq => hdNotOwn (eq ▸ hj)
    have hneHi : j ≠ aHi := fun eq => haHiNotOwn (eq ▸ hj)
    have hneLo : j ≠ aLo := fun eq => haLoNotOwn (eq ▸ hj)
    have hnotReg : j ∉ regRows := fun hm => hregDisO j hm (Finmap.mem_keys.mp hj)
    simp only [owned', ownedMid]
    rw [Finmap.lookup_insert_of_ne _ hneTk, Finmap.lookup_insert_of_ne _ hneD,
      Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_union_right hnotReg]
  have hown'LookupReg : ∀ j ∈ regRows.keys, j ≠ d → owned'.lookup j = regRows.lookup j := by
    intro j hj hneD
    have hneTk : j ≠ tkAddr i := fun eq => hregDisO j (Finmap.mem_keys.mp hj) (Finmap.mem_keys.mp (eq ▸ htkInOwn))
    have hneHi : j ≠ aHi := fun eq => haHiNotReg (eq ▸ hj)
    have hneLo : j ≠ aLo := fun eq => haLoNotReg (eq ▸ hj)
    simp only [owned', ownedMid]
    rw [Finmap.lookup_insert_of_ne _ hneTk, Finmap.lookup_insert_of_ne _ hneD,
      Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hj)]
  -- 6-field projection of `owned'` agrees with `regRows ∪ owned` on every address in `regRows ∪ owned`!
  have hproj6_eq : ∀ j ∈ (regRows ∪ owned).keys,
      (Barrier.projectN 6 owned').lookup j = (Barrier.projectN 6 (regRows ∪ owned)).lookup j := by
    intro j hj
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    by_cases hjTk : j = tkAddr i
    · subst hjTk
      have hnotReg : tkAddr i ∉ regRows := fun hm => hregDisO _ hm (Finmap.mem_keys.mp htkInOwn)
      rw [Finmap.lookup_union_right hnotReg, htkOwnRd]
      have hlk : owned'.lookup (tkAddr i) = some tkRowNew := Finmap.lookup_insert ..
      rw [hlk, Option.map_some, Option.map_some]; congr 1
      funext k
      have hne6 : Fin.castAdd 6 k ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      simp [Barrier.projectRow, tkRowNew, Function.update_of_ne hne6]
    · by_cases hjD : j = d
      · subst j
        rw [Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]
        have hlk : owned'.lookup d = some dRowNew := by
          simp only [owned']
          rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
        rw [hlk, Option.map_some, Option.map_some]; congr 1
        funext k
        have h1 : Fin.castAdd 6 k ≠ (10 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        have h2 : Fin.castAdd 6 k ≠ (7 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        have h3 : Fin.castAdd 6 k ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        simp [Barrier.projectRow, dRowNew, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
      · rw [Finmap.keys_union, Finset.mem_union] at hj
        rcases hj with hjR | hjO
        · rw [hown'LookupReg j hjR hjD, Finmap.lookup_union_left (Finmap.mem_keys.mp hjR)]
        · have hnotReg : j ∉ regRows := fun hm => hregDisO j hm (Finmap.mem_keys.mp hjO)
          rw [hown'LookupOld j hjO hjTk, Finmap.lookup_union_right hnotReg]
  -- Enrol `c'` in `Registry.Native.At` and `Closed`
  obtain ⟨hregEnrol, hclosedEnrol⟩ := hbuilt.enrol hn.bkt.reg hn.bkt.regClosed hiNotLive
  have hreg' : Registry.Native.At c' (Registry.Native.moreExtra e (.line i)) (Barrier.projectN 6 owned') m.db.links := by
    refine hregEnrol.mono (fun k ref href => ?_)
    have hmem : Registry.Native.loc c' k ref ∈ (regRows ∪ owned).keys := by
      have := hregEnrol.loc_live k href
      rwa [Barrier.projectN_keys] at this
    exact hproj6_eq _ hmem
  -- `tickets'` preserves `PointAt12` and `tickets'.keys = tickets.keys`
  have htk'Keys : tickets'.keys = tickets.keys := by
    rw [rows_keys_insert, Finset.insert_eq_of_mem htkInTk]
  have htk'Pt : ∀ a r, PointAt12 tickets a r → PointAt12 tickets' a r := by
    intro a r ⟨row, rd, r0p, r1p, r3p⟩
    by_cases ha : a = tkAddr i
    · subst ha
      have heq : row = tkRow0 := Option.some.inj (rd.symm.trans htkRd)
      subst heq
      exact ⟨tkRowNew, Finmap.lookup_insert ..,
        by simp [tkRowNew, r0p], by simp [tkRowNew, r1p], by simp [tkRowNew, r3p]⟩
    · exact ⟨row, (Finmap.lookup_insert_of_ne _ ha).trans rd, r0p, r1p, r3p⟩
  have htk'KeyOwned : ∀ pg a k, KeyOwned12 tickets pg a k → KeyOwned12 tickets' pg a k := by
    intro pg a k hk
    obtain ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩ := hk
    refine ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, ?_⟩
    cases k with
    | zero | bottom | top => exact hrest
    | crossing x y _ =>
      obtain ⟨pa, pb, r1, r2, hpa, hpb⟩ := hrest
      exact ⟨pa, pb, r1, r2, htk'Pt pa x hpa, htk'Pt pb y hpb⟩
  -- `tkAddr i` is outside `fleetKeys`, `resSet`, `navStructKeys`
  have htkNotFl : tkAddr i ∉ fleetKeys resSet slot := Finset.disjoint_left.mp hn.ticketsDisjFleet htkInTk
  have htkNotStruct : tkAddr i ∉ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
    Finset.disjoint_left.mp hn.ticketsDisjStruct htkInTk
  have hregDisFl : Disjoint regRows.keys (fleetKeys resSet slot) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hregDisO x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (hn.bkt.fleet.keys_sub h2))
  have haLoNotFl : aLo ∉ fleetKeys resSet slot := fun h => haLoNotOwn (hn.bkt.fleet.keys_sub h)
  have haHiNotFl : aHi ∉ fleetKeys resSet slot := fun h => haHiNotOwn (hn.bkt.fleet.keys_sub h)
  -- `BucketRep S` for `owned'`
  have hregIn' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∈ owned'.keys := by
    intro k ref href
    have h1 := hreg'.loc_live k href
    rwa [Barrier.projectN_keys] at h1
  have hdisjRegFl' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ fleetKeys resSet slot := by
    intro k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc]; simp only [ite_true]
      exact Finset.disjoint_left.mp hregDisFl (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k))
    · rw [hc'Stable k ref hold]; exact hn.bkt.disjRegFleet k ref hold
  have hdisjRegRes' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ resSet := by
    intro k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc]; simp only [ite_true]
      intro hm
      obtain ⟨_, _, ⟨rRow, rRd, _⟩, _⟩ := S.header_mem (hn.bkt.fleet.slots _ hm)
      exact hregDisO _ (Finmap.mem_keys.mp (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)))
        (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd))
    · rw [hc'Stable k ref hold]; exact hn.bkt.disjRegRes k ref hold
  have hfleet' : FleetRep S owned' resSet slot := by
    refine hn.bkt.fleet.congr_outside (fun r hr rRow rRd => ?_) (fun j hj => ?_)
    · have hrNeTk : r ≠ tkAddr i := by
        intro eq; subst eq
        rw [hn.resEq] at hr
        obtain ⟨u, hu, huAddr⟩ := Finset.mem_image.mp hr
        have hm : addr u ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, hu, by simp [nodeOwnKeys]⟩))
        exact htkNotStruct (huAddr ▸ hm)
      exact ⟨rRow, (hown'LookupOld r (Finmap.mem_of_lookup_eq_some rRd) hrNeTk).trans rRd, rfl, rfl⟩
    · exact hown'LookupOld j (hn.bkt.fleet.keys_sub hj) (fun eq => htkNotFl (eq ▸ hj))
  have hnewCl6 : ∀ j ∉ owned.keys, ∀ row, owned'.lookup j = some row →
      ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ regRows.keys ∪ {tkAddr i} := by
    intro j hjNotOwn row rd fk a hf
    by_cases hjD : j = d
    · subst j
      have hlk : owned'.lookup d = some dRowNew := by
        simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
      have hreq : row = dRowNew := Option.some.inj (rd.symm.trans hlk)
      subst row
      have h1 : Fin.castAdd 6 fk ≠ (10 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      have h2 : Fin.castAdd 6 fk ≠ (7 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      have h3 : Fin.castAdd 6 fk ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      simp only [dRowNew, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3] at hf
      obtain ⟨r6, rd6, h3p, h4p, h5p, hslots⟩ := hbuilt.header
      have hprojD : Barrier.projectRow 6 dRow0 = r6 := by
        have : (Barrier.projectN 6 (regRows ∪ owned)).lookup d = some (Barrier.projectRow 6 dRow0) := by
          rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]; rfl
        exact Option.some.inj (this.symm.trans rd6)
      have hrf : r6 fk = .ptr a := by
        have := congrFun hprojD fk; simp only [Barrier.projectRow] at this; exact this.symm.trans hf
      fin_cases fk
      · have hslot : r6 0 = .ptr (f .actual) := hslots .actual (f .actual) (by simp [Registry.Native.lanes])
        change r6 0 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .actual)))
      · have hslot : r6 1 = .ptr (f .canonical) := hslots .canonical (f .canonical) (by simp [Registry.Native.lanes])
        change r6 1 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .canonical)))
      · have hslot : r6 2 = .ptr (f .settled) := hslots .settled (f .settled) (by simp [Registry.Native.lanes])
        change r6 2 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .settled)))
      · change r6 3 = .ptr a at hrf; rw [h3p] at hrf; cases hrf; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · change r6 4 = .ptr a at hrf; change r6 4 = s1.reg (embRegN S 1) at h4p; rw [h4p, hs1_emb1] at hrf; cases hrf
      · change r6 5 = .ptr a at hrf; change r6 5 = s1.reg (embRegN S 2) at h5p; rw [h5p, hs1_emb2] at hrf; cases hrf
    · by_cases hjHi : j = aHi
      · subst j
        have hlk : owned'.lookup aHi = some rowHi := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeHi.symm,
            Finmap.lookup_insert_of_ne _ hdNeHi.symm, Finmap.lookup_insert]
        have hreq : row = rowHi := Option.some.inj (rd.symm.trans hlk)
        subst row
        obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyHi5b
        have heq : rowHi = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
        subst heq
        fin_cases fk
        · change rowHi 0 = .ptr a at hf; rw [z0] at hf; cases hf
        · change rowHi 1 = .ptr a at hf; rw [z1] at hf; cases hf
        · change rowHi 2 = .ptr a at hf; rw [z2] at hf; cases hf
        · change rowHi 3 = .ptr a at hf; rw [z3] at hf; cases hf
        · change rowHi 4 = .ptr a at hf; rw [z4] at hf; cases hf
        · change rowHi 5 = .ptr a at hf; rw [z5] at hf; cases hf
      · by_cases hjLo : j = aLo
        · subst j
          have hlk : owned'.lookup aLo = some rowLo := by
            simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeLo.symm,
              Finmap.lookup_insert_of_ne _ hdNeLo.symm, Finmap.lookup_insert_of_ne _ haHiNeLo.symm,
              Finmap.lookup_insert]
          have hreq : row = rowLo := Option.some.inj (rd.symm.trans hlk)
          subst row
          obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyLo4b
          have heq : rowLo = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
          subst heq
          fin_cases fk
          · change rowLo 0 = .ptr a at hf; rw [z0] at hf; cases hf
          · change rowLo 1 = .ptr a at hf; rw [z1] at hf; cases hf
          · change rowLo 2 = .ptr a at hf; rw [z2] at hf; cases hf
          · change rowLo 3 = .ptr a at hf; rw [z3] at hf; cases hf
          · change rowLo 4 = .ptr a at hf; rw [z4] at hf; cases hf
          · change rowLo 5 = .ptr a at hf; rw [z5] at hf; cases hf
        · have hjR : j ∈ regRows.keys := by
            have hm : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
            rw [hown'Keys] at hm; simp [hjHi, hjLo, hjNotOwn] at hm; exact hm
          rw [hown'LookupReg j hjR hjD] at rd
          have hjAddrs : j ∈ Registry.Native.addresses d (Registry.Native.lanes f) :=
            List.mem_toFinset.mp (hregKeys ▸ hjR)
          have hmemLane : ∃ k : Registry.Native.Lane, j = f k := by
            simp only [Registry.Native.addresses, Registry.Native.lanes, List.mem_cons,
              List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hjAddrs
            rcases hjAddrs with rfl | rfl | rfl | rfl
            · exact (hjD rfl).elim
            · exact ⟨.settled, rfl⟩
            · exact ⟨.canonical, rfl⟩
            · exact ⟨.actual, rfl⟩
          obtain ⟨k, rfl⟩ := hmemLane
          have hlk6 := hbuilt.links k (f k) (by cases k <;> simp [Registry.Native.lanes])
          have hproj : Barrier.projectRow 6 row = Registry.Native.blankLink (f k) d (Registry.Native.tagValue (.line i)) := by
            have : (Barrier.projectN 6 (regRows ∪ owned)).lookup (f k) = some (Barrier.projectRow 6 row) := by
              rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjR), rd]; rfl
            exact Option.some.inj (this.symm.trans hlk6)
          have hrf := (congrFun hproj fk).symm.trans hf
          fin_cases fk <;> simp [Registry.Native.blankLink, Registry.Native.tagValue] at hrf
          · subst hrf; exact Finset.mem_union_left _ hjR
          · subst hrf; exact Finset.mem_union_left _ hjR
          · subst hrf; exact Finset.mem_union_left _ hdInReg
  have hbkt' : BucketRep S c' (Registry.Native.moreExtra e (.line i)) addr point owned' resSet slot m.db := by
    refine ⟨hreg', hclosedEnrol, hregIn', hfleet', ?_, ?_, ?_, ?_, hdisjRegFl', hdisjRegRes', ?_⟩
    · intro u hu
      have huOld : Incidence.Ref.head u ∈ c.nodes.live := (Finset.mem_insert.mp hu).resolve_left (by simp)
      obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmod, hpts, hhist⟩ := hn.bkt.pages u huOld
      have hneTk : c.nodes.address (.head u) ≠ tkAddr i := fun eq =>
        htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.head u, huOld, by simp⟩))
      refine ⟨hrIn, ⟨hRow, ?_, h3⟩, hmod, hpts, hhist⟩
      have hloc := hc'Stable none (.head u) huOld
      change c'.nodes.address (.head u) = c.nodes.address (.head u) at hloc
      rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some hRd) hneTk, hRd]
    · intro u v hu hv eq
      exact hn.bkt.pageInj u v ((Finset.mem_insert.mp hu).resolve_left (by simp))
        ((Finset.mem_insert.mp hv).resolve_left (by simp)) eq
    · intro j hj
      rw [hc'Live, Finset.mem_insert] at hj
      rcases hj with heq | hold
      · cases heq
        rw [hc'LineD]
        have hlkD : owned'.lookup d = some dRowNew := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
        obtain ⟨r6, rd6, _, h4, h5, _⟩ := hbuilt.header
        have hprojD : Barrier.projectRow 6 dRow0 = r6 := by
          have : (Barrier.projectN 6 (regRows ∪ owned)).lookup d = some (Barrier.projectRow 6 dRow0) := by
            rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]; rfl
          exact Option.some.inj (this.symm.trans rd6)
        refine ⟨dRowNew, hlkD, ?_, ?_⟩
        · have : dRow0 4 = .scalar (point i).1 := by
            have := congrFun hprojD 4; simpa [Barrier.projectRow, hs1_emb1] using this.trans h4
          simp [dRowNew, this]
        · have : dRow0 5 = .scalar (point i).2 := by
            have := congrFun hprojD 5; simpa [Barrier.projectRow, hs1_emb2] using this.trans h5
          simp [dRowNew, this]
      · obtain ⟨lRow, lRd, l4, l5⟩ := hn.bkt.lines j hold
        have hneTk : c.nodes.address (.line j) ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.line j, hold, by simp⟩))
        have hloc := hc'Stable none (.line j) hold
        change c'.nodes.address (.line j) = c.nodes.address (.line j) at hloc
        exact ⟨lRow, by rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some lRd) hneTk, lRd], l4, l5⟩
    · intro j1 j2 hj1 hj2 heq
      rw [hc'Live, Finset.mem_insert] at hj1 hj2
      rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1; exact (hptFresh j2 ((hn.liveLines j2).mp h2) heq.symm).elim
      · cases h2; exact (hptFresh j1 ((hn.liveLines j1).mp h1) heq).elim
      · exact hn.bkt.pointInj j1 j2 h1 h2 heq
    · intro j row rd hjNF fk a hf
      have hsub : owned.keys \ fleetKeys resSet slot ⊆ owned'.keys \ fleetKeys resSet slot := by
        intro x hx; rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hown'Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx.1)), hx.2⟩
      by_cases hjTk : j = tkAddr i
      · subst hjTk
        have hlk : owned'.lookup (tkAddr i) = some tkRowNew := Finmap.lookup_insert ..
        have hreq : row = tkRowNew := Option.some.inj (rd.symm.trans hlk)
        subst hreq
        have hne6 : Fin.castAdd 6 fk ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        simp only [tkRowNew, Function.update_of_ne hne6] at hf
        rcases hn.bkt.closedNonFleet6 (tkAddr i) tkRow0 htkOwnRd htkNotFl fk a hf with h1 | h2
        · exact .inl (hsub h1)
        · exact .inr h2
      · by_cases hjD : j = d
        · subst j
          have hlk : owned'.lookup d = some dRowNew := by
            simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
          have hreq : row = dRowNew := Option.some.inj (rd.symm.trans hlk)
          subst row
          have h1 : Fin.castAdd 6 fk ≠ (10 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
          have h2 : Fin.castAdd 6 fk ≠ (7 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
          have h3 : Fin.castAdd 6 fk ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
          simp only [dRowNew, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3] at hf
          obtain ⟨r6, rd6, h3p, h4p, h5p, hslots⟩ := hbuilt.header
          have hprojD : Barrier.projectRow 6 dRow0 = r6 := by
            have : (Barrier.projectN 6 (regRows ∪ owned)).lookup d = some (Barrier.projectRow 6 dRow0) := by
              rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]; rfl
            exact Option.some.inj (this.symm.trans rd6)
          have hrf : r6 fk = .ptr a := by
            have := congrFun hprojD fk; simp only [Barrier.projectRow] at this; exact this.symm.trans hf
          have haMem : a ∈ regRows.keys ∪ {tkAddr i} := by
            fin_cases fk
            · have hslot : r6 0 = .ptr (f .actual) := hslots .actual (f .actual) (by simp [Registry.Native.lanes])
              change r6 0 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
              exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .actual)))
            · have hslot : r6 1 = .ptr (f .canonical) := hslots .canonical (f .canonical) (by simp [Registry.Native.lanes])
              change r6 1 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
              exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .canonical)))
            · have hslot : r6 2 = .ptr (f .settled) := hslots .settled (f .settled) (by simp [Registry.Native.lanes])
              change r6 2 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
              exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .settled)))
            · change r6 3 = .ptr a at hrf; rw [h3p] at hrf; cases hrf; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · change r6 4 = .ptr a at hrf; change r6 4 = s1.reg (embRegN S 1) at h4p; rw [h4p, hs1_emb1] at hrf; cases hrf
            · change r6 5 = .ptr a at hrf; change r6 5 = s1.reg (embRegN S 2) at h5p; rw [h5p, hs1_emb2] at hrf; cases hrf
          left
          rw [Finset.mem_sdiff, hown'Keys]
          rcases Finset.mem_union.mp haMem with haR | haTk
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haR)),
              Finset.disjoint_left.mp hregDisFl haR⟩
          · rw [Finset.mem_singleton.mp haTk]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ htkInOwn)), htkNotFl⟩
        · by_cases hjHi : j = aHi
          · subst j
            have hlk : owned'.lookup aHi = some rowHi := by
              simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeHi.symm,
                Finmap.lookup_insert_of_ne _ hdNeHi.symm, Finmap.lookup_insert]
            have hreq : row = rowHi := Option.some.inj (rd.symm.trans hlk)
            subst row
            obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyHi5b
            have heq : rowHi = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
            subst heq
            fin_cases fk
            · change rowHi 0 = .ptr a at hf; rw [z0] at hf; cases hf
            · change rowHi 1 = .ptr a at hf; rw [z1] at hf; cases hf
            · change rowHi 2 = .ptr a at hf; rw [z2] at hf; cases hf
            · change rowHi 3 = .ptr a at hf; rw [z3] at hf; cases hf
            · change rowHi 4 = .ptr a at hf; rw [z4] at hf; cases hf
            · change rowHi 5 = .ptr a at hf; rw [z5] at hf; cases hf
          · by_cases hjLo : j = aLo
            · subst j
              have hlk : owned'.lookup aLo = some rowLo := by
                simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeLo.symm,
                  Finmap.lookup_insert_of_ne _ hdNeLo.symm, Finmap.lookup_insert_of_ne _ haHiNeLo.symm,
                  Finmap.lookup_insert]
              have hreq : row = rowLo := Option.some.inj (rd.symm.trans hlk)
              subst row
              obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyLo4b
              have heq : rowLo = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
              subst heq
              fin_cases fk
              · change rowLo 0 = .ptr a at hf; rw [z0] at hf; cases hf
              · change rowLo 1 = .ptr a at hf; rw [z1] at hf; cases hf
              · change rowLo 2 = .ptr a at hf; rw [z2] at hf; cases hf
              · change rowLo 3 = .ptr a at hf; rw [z3] at hf; cases hf
              · change rowLo 4 = .ptr a at hf; rw [z4] at hf; cases hf
              · change rowLo 5 = .ptr a at hf; rw [z5] at hf; cases hf
            · by_cases hjR : j ∈ regRows.keys
              · rw [hown'LookupReg j hjR hjD] at rd
                have hjAddrs : j ∈ Registry.Native.addresses d (Registry.Native.lanes f) :=
                  List.mem_toFinset.mp (hregKeys ▸ hjR)
                have hmemLane : ∃ k : Registry.Native.Lane, j = f k := by
                  simp only [Registry.Native.addresses, Registry.Native.lanes, List.mem_cons,
                    List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hjAddrs
                  rcases hjAddrs with rfl | rfl | rfl | rfl
                  · exact (hjD rfl).elim
                  · exact ⟨.settled, rfl⟩
                  · exact ⟨.canonical, rfl⟩
                  · exact ⟨.actual, rfl⟩
                obtain ⟨k, rfl⟩ := hmemLane
                have hlk6 := hbuilt.links k (f k) (by cases k <;> simp [Registry.Native.lanes])
                have hproj : Barrier.projectRow 6 row = Registry.Native.blankLink (f k) d (Registry.Native.tagValue (.line i)) := by
                  have : (Barrier.projectN 6 (regRows ∪ owned)).lookup (f k) = some (Barrier.projectRow 6 row) := by
                    rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjR), rd]; rfl
                  exact Option.some.inj (this.symm.trans hlk6)
                have hrf := (congrFun hproj fk).symm.trans hf
                have haMem : a ∈ regRows.keys := by
                  fin_cases fk <;> simp [Registry.Native.blankLink, Registry.Native.tagValue] at hrf
                  · subst hrf; exact hjR
                  · subst hrf; exact hjR
                  · subst hrf; exact hdInReg
                left
                rw [Finset.mem_sdiff, hown'Keys]
                exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haMem)),
                  Finset.disjoint_left.mp hregDisFl haMem⟩
              · have hjO : j ∈ owned.keys := by
                  have hm : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
                  rw [hown'Keys] at hm
                  simp [hjHi, hjLo, hjR] at hm; exact hm
                rw [hown'LookupOld j hjO hjTk] at rd
                rcases hn.bkt.closedNonFleet6 j row rd hjNF fk a hf with h1 | h2
                · exact .inl (hsub h1)
                · exact .inr h2
  -- Key structure set for `NavRep`
  let loBnd' := Function.update loBnd i aLo
  let hiBnd' := Function.update hiBnd i aHi
  have hregCellsEq :
      ({c'.nodes.address (.line i), c'.link .actual (.line i),
        c'.link .canonical (.line i), c'.link .settled (.line i)} : Finset ℕ) = regRows.keys := by
    rw [hregKeys]
    have ha : c'.nodes.address (.line i) = d := hc'LineD
    have h1 : c'.link .actual (.line i) = f .actual := (hc'Loc (some .actual) (.line i)).trans (by simp [Registry.Native.index])
    have h2 : c'.link .canonical (.line i) = f .canonical := (hc'Loc (some .canonical) (.line i)).trans (by simp [Registry.Native.index])
    have h3 : c'.link .settled (.line i) = f .settled := (hc'Loc (some .settled) (.line i)).trans (by simp [Registry.Native.index])
    rw [ha, h1, h2, h3]
    ext x; simp only [Registry.Native.addresses, Registry.Native.lanes, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hstruct' :
      navStructKeys c' addr loExt hiExt loBnd' hiBnd' pgSlot (rootNodes m.tree.root) (insert i lineSet) =
        insert aHi (insert aLo (regRows.keys ∪
          navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet)) := by
    unfold navStructKeys
    have hbndBi : (insert i lineSet).biUnion (fun j => ({loBnd' j, hiBnd' j} : Finset ℕ)) =
        {aLo, aHi} ∪ lineSet.biUnion (fun j => {loBnd j, hiBnd j}) := by
      rw [Finset.biUnion_insert]
      have hsame : lineSet.biUnion (fun j => ({loBnd' j, hiBnd' j} : Finset ℕ)) =
          lineSet.biUnion (fun j => {loBnd j, hiBnd j}) := by
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun eq => hiFresh (eq ▸ hj)
        simp [loBnd', hiBnd', Function.update_of_ne hne]
      rw [hsame]; simp [loBnd', hiBnd']
    have hregBi : c'.nodes.live.biUnion (fun ref =>
          ({c'.nodes.address ref, c'.link .actual ref, c'.link .canonical ref, c'.link .settled ref} : Finset ℕ)) =
        regRows.keys ∪ c.nodes.live.biUnion (fun ref =>
          {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref}) := by
      rw [hc'Live, Finset.biUnion_insert, hregCellsEq]
      congr 1
      refine Finset.biUnion_congr rfl fun ref href => ?_
      have h0 := hc'Stable none ref href
      have h1 := hc'Stable (some .actual) ref href
      have h2 := hc'Stable (some .canonical) ref href
      have h3 := hc'Stable (some .settled) ref href
      change c'.nodes.address ref = c.nodes.address ref at h0
      change c'.link .actual ref = c.link .actual ref at h1
      change c'.link .canonical ref = c.link .canonical ref at h2
      change c'.link .settled ref = c.link .settled ref at h3
      rw [h0, h1, h2, h3]
    rw [hbndBi, hregBi]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((hN | ((rfl | rfl) | hB)) | (hR | hC))
      · exact .inr (.inr (.inr (.inl (.inl hN))))
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inl (.inr hB))))
      · exact .inr (.inr (.inl hR))
      · exact .inr (.inr (.inr (.inr hC)))
    · rintro (rfl | rfl | hR | ((hN | hB) | hC))
      · exact .inl (.inr (.inl (.inr rfl)))
      · exact .inl (.inr (.inl (.inl rfl)))
      · exact .inr (.inl hR)
      · exact .inl (.inl hN)
      · exact .inl (.inr (.inr hB))
      · exact .inr (.inr hC)
  -- Prove `NavRep S` for `owned'`
  have htree' : RootAt12 c' addr loExt hiExt pgSlot tickets' owned' m.tree.extents rootW m.tree.root := by
    cases hrt : m.tree.root with
    | empty => have := hn.tree; rw [hrt] at this; exact this
    | live h tr =>
      have ht := hn.tree; rw [hrt] at ht
      refine ⟨ht.1, ?_⟩
      -- Every node `u` in `tr` has `NodeAt12` with `c'` because `c'.nodes.address (.head u) = c.nodes.address (.head u)`
      have aux : ∀ {h0 : ℕ} {t0 : RecordKeys.Tree h0},
          (∀ u ∈ treeNodes h0 t0, u ∈ rootNodes m.tree.root) →
          TreeAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents h0 t0 →
          TreeAt12 c' addr loExt hiExt pgSlot tickets' owned' m.tree.extents h0 t0 := by
        intro h0 t0
        induction h0 with
        | zero =>
          intro hsub ⟨hn0, hpg0, hext0⟩
          have huR : t0.1 ∈ rootNodes m.tree.root := hsub t0.1 (.head _)
          have hmemOwn : ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot t0.1, x ∈ owned.keys ∧ x ≠ tkAddr i := by
            intro x hx
            have hst : x ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t0.1, List.mem_toFinset.mpr huR, hx⟩))
            exact ⟨(Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _ hst)).1,
              fun eq => htkNotStruct (eq ▸ hst)⟩
          have hheadEq : c'.nodes.address (.head t0.1) = c.nodes.address (.head t0.1) :=
            hc'Stable none (.head t0.1) ((hn.liveHeads t0.1).mpr huR)
          obtain ⟨row, rd, r0n, r3n, r4n, r5n, r6n, r7n, r8n, r9n, r11n⟩ := hn0.hdr
          have hA := hmemOwn (addr t0.1) (by simp [nodeOwnKeys])
          have hL := hmemOwn (loExt t0.1) (by simp [nodeOwnKeys])
          have hH := hmemOwn (hiExt t0.1) (by simp [nodeOwnKeys])
          refine ⟨⟨⟨row, (hown'LookupOld _ hA.1 hA.2).trans rd,
            r0n, r3n, r4n, r5n, r6n, r7n, hheadEq.symm ▸ r8n, r9n, r11n⟩,
            htk'KeyOwned _ _ _ (hn0.loKey.mono (hown'LookupOld _ hL.1 hL.2)),
            htk'KeyOwned _ _ _ (hn0.hiKey.mono (hown'LookupOld _ hH.1 hH.2)),
            hn0.loNeHi, hn0.loNeAddr, hn0.hiNeAddr⟩, hpg0, hext0⟩
        | succ h0 ih0 =>
          intro hsub ⟨hn0, har0, hext0, hpgAt0, hpgSub0, hch0⟩
          have huR : t0.1 ∈ rootNodes m.tree.root := hsub t0.1 (.head _)
          have hmemOwn : ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot t0.1, x ∈ owned.keys ∧ x ≠ tkAddr i := by
            intro x hx
            have hst : x ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t0.1, List.mem_toFinset.mpr huR, hx⟩))
            exact ⟨(Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _ hst)).1,
              fun eq => htkNotStruct (eq ▸ hst)⟩
          have hheadEq : c'.nodes.address (.head t0.1) = c.nodes.address (.head t0.1) :=
            hc'Stable none (.head t0.1) ((hn.liveHeads t0.1).mpr huR)
          obtain ⟨row, rd, r0n, r3n, r4n, r5n, r6n, r7n, r8n, r9n, r11n⟩ := hn0.hdr
          have hA := hmemOwn (addr t0.1) (by simp [nodeOwnKeys])
          have hL := hmemOwn (loExt t0.1) (by simp [nodeOwnKeys])
          have hH := hmemOwn (hiExt t0.1) (by simp [nodeOwnKeys])
          refine ⟨⟨⟨row, (hown'LookupOld _ hA.1 hA.2).trans rd,
            r0n, r3n, r4n, r5n, r6n, r7n, hheadEq.symm ▸ r8n, r9n, r11n⟩,
            htk'KeyOwned _ _ _ (hn0.loKey.mono (hown'LookupOld _ hL.1 hL.2)),
            htk'KeyOwned _ _ _ (hn0.hiKey.mono (hown'LookupOld _ hH.1 hH.2)),
            hn0.loNeHi, hn0.loNeAddr, hn0.hiNeAddr⟩, har0, hext0,
            ⟨?_, hpgAt0.keys, hpgAt0.nodup, hpgAt0.spine, hpgAt0.head⟩,
            fun x r rdX => by
              have hX := hmemOwn x (Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some rdX))
              exact (hown'LookupOld x hX.1 hX.2).trans (hpgSub0 x r rdX),
            fun ch hchM => ⟨(hch0 ch hchM).1, (hch0 ch hchM).2.1,
              ih0 (fun u hu => hsub u (.tail _ (List.mem_flatMap.mpr ⟨ch, hchM, hu⟩))) (hch0 ch hchM).2.2⟩⟩
          -- `PageTree` with `tickets'`
          have hptTree : ∀ {α} {ca : α → ℕ} {pg : Rows 12} {p : RecordKeys.Page α} {rt : ℕ} {ks : Finset ℕ},
              PageTree ca tickets pg p rt ks → PageTree ca tickets' pg p rt ks := by
            intro α ca pg p rt ks hpt
            induction hpt with
            | tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi hneLH hneNL hneNH =>
              exact .tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
                (htk'KeyOwned _ _ _ hlo) (htk'KeyOwned _ _ _ hhi) hneLH hneNL hneNH
            | fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb _ _ hdisLR hcard5 hdisTop ihl ihr =>
              exact .fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
                (htk'KeyOwned _ _ _ hlo) (htk'KeyOwned _ _ _ hhi)
                (htk'KeyOwned _ _ _ ha) (htk'KeyOwned _ _ _ hb) ihl ihr hdisLR hcard5 hdisTop
          exact hptTree hpgAt0.tree
      exact aux (fun u hu => by rw [hrt]; exact hu) ht.2
  have hpart' : owned'.keys \ fleetKeys resSet slot =
      tickets'.keys ∪ navStructKeys c' addr loExt hiExt loBnd' hiBnd' pgSlot (rootNodes m.tree.root) (insert i lineSet) := by
    rw [hown'Keys, htk'Keys, hstruct']
    have hdis2 : ∀ x, x ∈ insert aHi (insert aLo regRows.keys) → x ∉ fleetKeys resSet slot := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact haHiNotFl
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact haLoNotFl
        · exact Finset.disjoint_left.mp hregDisFl hx2
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    have hold := Finset.ext_iff.mp hn.ownedPartition x
    simp only [Finset.mem_sdiff, Finset.mem_union] at hold
    constructor
    · rintro ⟨rfl | rfl | hR | hO, hnf⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl hR)))
      · rcases hold.mp ⟨hO, hnf⟩ with hT | hS
        · exact .inl hT
        · exact .inr (.inr (.inr (.inr hS)))
    · rintro (hT | rfl | rfl | hR | hS)
      · have := hold.mpr (.inl hT); exact ⟨.inr (.inr (.inr this.1)), this.2⟩
      · exact ⟨.inl rfl, haHiNotFl⟩
      · exact ⟨.inr (.inl rfl), haLoNotFl⟩
      · exact ⟨.inr (.inr (.inl hR)), Finset.disjoint_left.mp hregDisFl hR⟩
      · have := hold.mpr (.inr hS); exact ⟨.inr (.inr (.inr this.1)), this.2⟩
  have hnf' : nonFleet owned' resSet slot = nonFleet owned resSet slot + 6 := by
    unfold nonFleet
    have heq : owned'.keys \ fleetKeys resSet slot =
        insert aHi (insert aLo (regRows.keys ∪ (owned.keys \ fleetKeys resSet slot))) := by
      rw [hpart', hn.ownedPartition, htk'Keys, hstruct']
      ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (hT | rfl | rfl | hR | hS)
        · exact .inr (.inr (.inr (.inl hT)))
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl hR))
        · exact .inr (.inr (.inr (.inr hS)))
      · rintro (rfl | rfl | hR | hT | hS)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl hR)))
        · exact .inl hT
        · exact .inr (.inr (.inr (.inr hS)))
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
      hregKeys, List.toFinset_card_of_nodup hbuilt.distinct]
    · simp [Registry.Native.addresses, Registry.Native.lanes]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hregDisO x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp hx2).1)
    · intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact haLoNotReg h1
      · exact haLoNotOwn (Finset.mem_sdiff.mp h2).1
    · intro hm
      rcases Finset.mem_insert.mp hm with h1 | hm2
      · exact haHiNeLo h1
      · rcases Finset.mem_union.mp hm2 with h2 | h3
        · exact haHiNotReg h2
        · exact haHiNotOwn (Finset.mem_sdiff.mp h3).1
  have hnav' : NavRep S c' (Registry.Native.moreExtra e (.line i)) addr loExt hiExt loBnd' hiBnd'
      tkAddr pgSlot point tag tickets' owned' resSet (insert i lineSet) slot
      rootW nodeArW (.ptr d) nodeOrder (i :: lineOrder) m := by
    refine ⟨hbkt', htree', hn.nodesNd, hn.nodesFresh, hn.resEq, ?_, ?_, ?_, ?_, ?_, ?_, hpart',
      hn.nodeOwnDisj, hn.nodePageDisjHdr, ?_, ?_, ?_, ?_, ?_, ?_,
      hn.nodeOrderPerm, ?_, hn.nodeArHead, ?_, ?_, ?_, hn.freshEmpty⟩
    · intro u; rw [hc'Live, Finset.mem_insert]; simp [hn.liveHeads u]
    · intro j; rw [hc'Live, Finset.mem_insert, Finset.mem_insert]; simp [hn.liveLines j]
    · intro x row rd
      by_cases hx : x = tkAddr i
      · subst hx
        have heq : row = tkRowNew := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
        subst row; exact Finmap.lookup_insert ..
      · rw [Finmap.lookup_insert_of_ne _ hx] at rd
        exact (hown'LookupOld x (Finmap.mem_of_lookup_eq_some (hn.ticketsSub x row rd)) hx).trans (hn.ticketsSub x row rd)
    · rw [htk'Keys]; exact hn.ticketsDisjFleet
    · rw [htk'Keys, hstruct', Finset.disjoint_right]
      intro x hx hxtk
      have hxO : x ∈ owned.keys := Finmap.mem_of_lookup_eq_some (hn.ticketsSub x _ (Finmap.mem_iff.mp (Finmap.mem_keys.mp hxtk)).choose_spec)
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact haHiNotOwn hxO
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact haLoNotOwn hxO
        · rcases Finset.mem_union.mp hx2 with hxR | hxS
          · exact hregDisO x (Finmap.mem_keys.mp hxR) (Finmap.mem_keys.mp hxO)
          · exact Finset.disjoint_left.mp hn.ticketsDisjStruct hxtk hxS
    · rw [hstruct', Finset.disjoint_left]
      intro x hx hfl
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact haHiNotFl hfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact haLoNotFl hfl
        · rcases Finset.mem_union.mp hx2 with hxR | hxS
          · exact Finset.disjoint_left.mp hregDisFl hxR hfl
          · exact Finset.disjoint_left.mp hn.structDisjFleet hxS hfl
    · intro u hu j hj
      have huInO : ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot u, x ∈ owned.keys := fun x hx =>
        (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, hx⟩))))).1
      rcases Finset.mem_insert.mp hj with rfl | hjOld
      · simp only [loBnd', hiBnd', Function.update_self]
        rw [Finset.disjoint_right]; intro x hx hm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact haLoNotOwn (huInO aLo hm)
        · have hxEq := Finset.mem_singleton.mp hx1; subst x; exact haHiNotOwn (huInO aHi hm)
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        simp only [loBnd', hiBnd', Function.update_of_ne hne]
        exact hn.nodeDisjBnd u hu j hjOld
    · intro j1 hj1 j2 hj2 hne
      have hOldInO : ∀ j ∈ lineSet, ∀ x ∈ ({loBnd j, hiBnd j} : Finset ℕ), x ∈ owned.keys := fun j hj x hx =>
        (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))))).1
      rcases Finset.mem_insert.mp hj1 with rfl | h1 <;> rcases Finset.mem_insert.mp hj2 with rfl | h2
      · exact (hne rfl).elim
      · have hne2 : j2 ≠ j1 := hne.symm
        simp only [loBnd', hiBnd', Function.update_self, Function.update_of_ne hne2]
        rw [Finset.disjoint_left]; intro x hx hm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact haLoNotOwn (hOldInO j2 h2 aLo hm)
        · have hxEq := Finset.mem_singleton.mp hx1; subst x; exact haHiNotOwn (hOldInO j2 h2 aHi hm)
      · simp only [loBnd', hiBnd', Function.update_self, Function.update_of_ne hne]
        rw [Finset.disjoint_right]; intro x hx hm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact haLoNotOwn (hOldInO j1 h1 aLo hm)
        · have hxEq := Finset.mem_singleton.mp hx1; subst x; exact haHiNotOwn (hOldInO j1 h1 aHi hm)
      · have hne1 : j1 ≠ i := fun eq => hiFresh (eq ▸ h1)
        have hne2 : j2 ≠ i := fun eq => hiFresh (eq ▸ h2)
        simp only [loBnd', hiBnd', Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hn.bndDisj j1 h1 j2 h2 hne
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjOld
      · simp [loBnd', hiBnd', haHiNeLo.symm]
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        simp [loBnd', hiBnd', Function.update_of_ne hne, hn.bndDistinct j hjOld]
    · intro u hu k ref href hm
      have hxO : Registry.Native.loc c' k ref ∈ owned.keys :=
        (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, hm⟩))))).1
      rw [hc'Live, Finset.mem_insert] at href
      rcases href with rfl | hold
      · rw [hc'Loc] at hxO; simp only [ite_true] at hxO
        exact hregDisO _ (Finmap.mem_keys.mp (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k))) (Finmap.mem_keys.mp hxO)
      · rw [hc'Stable k ref hold] at hm; exact hn.nodeDisjReg u hu k ref hold hm
    · intro j hj k ref href hm
      rcases Finset.mem_insert.mp hj with rfl | hjOld
      · simp only [loBnd', hiBnd', Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hm
        rw [hc'Live, Finset.mem_insert] at href
        rcases href with rfl | hold
        · rw [hc'Loc] at hm; simp only [ite_true] at hm
          have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
          rcases hm with h1 | h2
          · exact haLoNotReg (h1 ▸ hmemR)
          · exact haHiNotReg (h2 ▸ hmemR)
        · rw [hc'Stable k ref hold] at hm
          have hmemO := hn.bkt.regIn k ref hold
          rcases hm with h1 | h2
          · exact haLoNotOwn (h1 ▸ hmemO)
          · exact haHiNotOwn (h2 ▸ hmemO)
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        simp only [loBnd', hiBnd', Function.update_of_ne hne] at hm
        rw [hc'Live, Finset.mem_insert] at href
        rcases href with rfl | hold
        · rw [hc'Loc] at hm; simp only [ite_true] at hm
          have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
          have hmemO : Registry.Native.index d f k ∈ owned.keys :=
            (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjOld, hm⟩))))).1
          exact hregDisO _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp hmemO)
        · rw [hc'Stable k ref hold] at hm; exact hn.bndDisjReg j hjOld k ref hold hm
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjOld
      · subst j
        simp only [loBnd', hiBnd', Function.update_self, hbnd0]
        have hlkD : owned'.lookup d = some dRowNew := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
        have hlkLo : owned'.lookup aLo = some rowLo := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeLo.symm,
            Finmap.lookup_insert_of_ne _ hdNeLo.symm, Finmap.lookup_insert_of_ne _ haHiNeLo.symm, Finmap.lookup_insert]
        have hlkHi : owned'.lookup aHi = some rowHi := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeHi.symm,
            Finmap.lookup_insert_of_ne _ hdNeHi.symm, Finmap.lookup_insert]
        have hInsLo : (s4a.heap.insert aLo rowLo).lookup aLo = some rowLo := Finmap.lookup_insert ..
        have hInsHi : (s5a.heap.insert aHi rowHi).lookup aHi = some rowHi := Finmap.lookup_insert ..
        refine ⟨⟨dRowNew, by rw [hc'LineD]; exact hlkD, by simp [dRowNew], by simp [dRowNew]⟩,
          htk'KeyOwned _ _ _ (hkeyLo4b.mono (hlkLo.trans hInsLo.symm)),
          htk'KeyOwned _ _ _ (hkeyHi5b.mono (hlkHi.trans hInsHi.symm)),
          htk'Pt _ _ ⟨tkRow0, htkRd, htk0, htk1, htk3⟩,
          ⟨tkRowNew, Finmap.lookup_insert .., by rw [hc'LineD]; simp [tkRowNew]⟩⟩
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        have hloc : c'.nodes.address (.line j) = c.nodes.address (.line j) :=
          hc'Stable none (.line j) ((hn.liveLines j).mpr hjOld)
        simp only [loBnd', hiBnd', Function.update_of_ne hne]
        obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hptJ, ⟨tkRowJ, tkRdJ, tk6J⟩⟩ := hn.lineBounds j hjOld
        have hlNeTk : c.nodes.address (.line j) ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.line j, (hn.liveLines j).mpr hjOld, by simp⟩))
        have hloNeTk : loBnd j ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjOld, by simp⟩)))
        have hhiNeTk : hiBnd j ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjOld, by simp⟩)))
        have hloInO : loBnd j ∈ owned.keys := by obtain ⟨_, rd, _⟩ := hloB; exact Finmap.mem_of_lookup_eq_some rd
        have hhiInO : hiBnd j ∈ owned.keys := by obtain ⟨_, rd, _⟩ := hhiB; exact Finmap.mem_of_lookup_eq_some rd
        have htkJNe : tkAddr j ≠ tkAddr i := by
          intro eq
          obtain ⟨rJ, rdJ, rJ0, rJ1, _⟩ := hptJ
          have heqR : rJ = tkRow0 := Option.some.inj ((eq ▸ rdJ).symm.trans htkRd)
          subst heqR
          have hx : (point j).1 = (point i).1 := Word.scalar.inj (rJ0.symm.trans htk0)
          have hy : (point j).2 = (point i).2 := Word.scalar.inj (rJ1.symm.trans htk1)
          exact hptFresh j hjOld (Prod.ext hx hy)
        exact ⟨⟨lRow, by rw [hloc]; exact (hown'LookupOld _ (Finmap.mem_of_lookup_eq_some lRd) hlNeTk).trans lRd, l6, l7⟩,
          htk'KeyOwned _ _ _ (hloB.mono (hown'LookupOld _ hloInO hloNeTk)),
          htk'KeyOwned _ _ _ (hhiB.mono (hown'LookupOld _ hhiInO hhiNeTk)),
          htk'Pt _ _ hptJ,
          ⟨tkRowJ, (hown'LookupOld _ (Finmap.mem_of_lookup_eq_some tkRdJ) htkJNe).trans tkRdJ, by rw [hloc]; exact tk6J⟩⟩
    · have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ owned.keys ∧ x ≠ tkAddr i) →
          Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
        intro xs
        induction xs with
        | nil => intro _ _; trivial
        | cons x rest ih =>
          intro hm ⟨⟨r, rd, r10⟩, tail⟩
          exact ⟨⟨r, (hown'LookupOld x (hm x (.head _)).1 (hm x (.head _)).2).trans rd, r10⟩,
            ih (fun y hy => hm y (.tail _ hy)) tail⟩
      refine hsp _ (fun x hx => ?_) hn.nodeSpine
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have huR : u ∈ rootNodes m.tree.root := List.mem_toFinset.mp (hn.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hu)
      have hst : addr u ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huR, by simp [nodeOwnKeys]⟩))
      exact ⟨(Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _ hst)).1,
        fun eq => htkNotStruct (eq ▸ hst)⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun hm => hiFresh (hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hm), hn.lineOrderPerm.1⟩, ?_⟩
      simp [hn.lineOrderPerm.2]
    · have hmapEq : lineOrder.map (fun j => c'.nodes.address (.line j)) =
          lineOrder.map (fun j => c.nodes.address (.line j)) := by
        refine List.map_congr_left fun j hj => ?_
        have hjL : j ∈ lineSet := hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hj
        exact hc'Stable none (.line j) ((hn.liveLines j).mpr hjL)
      rw [List.map_cons, hc'LineD, hmapEq]
      have hlkD : owned'.lookup d = some dRowNew := by
        simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
      refine ⟨⟨dRowNew, hlkD, by rw [← hn.lineArHead]; simp [dRowNew]⟩, ?_⟩
      have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ owned.keys ∧ x ≠ tkAddr i) →
          Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
        intro xs
        induction xs with
        | nil => intro _ _; trivial
        | cons x rest ih =>
          intro hm ⟨⟨r, rd, r10⟩, tail⟩
          exact ⟨⟨r, (hown'LookupOld x (hm x (.head _)).1 (hm x (.head _)).2).trans rd, r10⟩,
            ih (fun y hy => hm y (.tail _ hy)) tail⟩
      refine hsp _ (fun x hx => ?_) hn.lineSpine
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hjL : j ∈ lineSet := hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hj
      have hjLive := (hn.liveLines j).mpr hjL
      exact ⟨hn.bkt.regIn none (.line j) hjLive,
        fun eq => htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.line j, hjLive, by simp⟩))⟩
    · simp [hc'LineD, Arena.front]
  have hcostPrep : (allocLinePrep S).cost ≤ 6 := by simp [allocLinePrep, ops, Script.cost]
  have hcostCopy : (assign (.copy (embRegN S 3) (nR S 2)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
  have hcostZeroLo : (writeZeroKey S (nR S 3) (nR S 17)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
  have hcostZeroHi : (writeZeroKey S (nR S 4) (nR S 17)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
  have hcostLink : (allocLineLink S).cost ≤ 10 := by simp [allocLineLink, ops, Script.cost]
  have hs1Sz : s1.size = s.size := rfl
  have hs1SubSz : (Store.mk (s1.reg ∘ embRegN S) s1.heap).size = s.size := rfl
  have hs2Sz : s2.size = s3.size := rfl
  refine ⟨t, c', aLo, aHi, tickets', owned', tkRow0,
    hfull.mono (by omega) (by omega),
    htHeapEq, hown'DisF, htkRd, by rw [hc'LineD], hc'Live, hc'Stable,
    by rw [hc'LineD]; exact hnav', hnf', hown'LookupOld,
    (Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 1)) ..).trans hs5b_0,
    by rw [hc'LineD]; exact Function.update_self ..,
    by rw [hc'LineD]; exact (Function.update_of_ne (nR_ne (by decide : (2 : Fin 20) ≠ 1)) ..).trans hs5b_2,
    (fun k hk5 hk17 => by
      have hk1 : k ≠ 1 := fun eq => by subst eq; omega
      have hk2 : k ≠ 2 := fun eq => by subst eq; omega
      have hk3 : k ≠ 3 := fun eq => by subst eq; omega
      have hk4 : k ≠ 4 := fun eq => by subst eq; omega
      exact (Function.update_of_ne (nR_ne hk1) ..).trans (hs5b_nR k hk2 hk3 hk4 hk17)),
    fun j hjNotOwn row rd fk a hf => by
      rcases Finset.mem_union.mp (hnewCl6 j hjNotOwn row rd fk a hf) with haR | haTk
      · exact .inl (fun hm => hregDisO a (Finmap.mem_keys.mp haR) (Finmap.mem_keys.mp hm))
      · exact .inr (Finset.mem_singleton.mp haTk)⟩

end LineAlloc

/-! ### 3. Directory Node + Resident Secondary + Registry Head Allocation (`allocDirNode`) -/

section DirNodeAlloc
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Initialize directory node `r` (`nR 6`) with `dirW, pgArW, loE, hiE, arityW, nodeArW`
and copy `r` into `embSec 0` before calling `S.create`. -/
def allocDirInit (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.write (nR S 6) 0 (nR S 2),
       .write (nR S 6) 4 (nR S 3),
       .write (nR S 6) 5 (nR S 7),
       .write (nR S 6) 6 (nR S 8),
       .write (nR S 6) 7 (nR S 4),
       .write (nR S 6) 10 (nR S 5),
       .assignment (.copy (nR S 6) (embSec S ⟨0, by have := S.hregs; omega⟩))]

/-- Prepare `embRegN 0..2 = (r, nil, nil)` before calling `regAlloc12 true`. -/
def allocDirPrepReg (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.assignment (.copy (nR S 6) (embRegN S 0)),
       .assignment (.clear (embRegN S 1)),
       .assignment (.clear (embRegN S 2))]

/-- Write `r[8] := head u` (`embRegN 3`) and advance `nR 5 := r`. -/
def allocDirFinish (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.write (nR S 6) 8 (embRegN S 3),
       .assignment (.copy (nR S 6) (nR S 5))]

/-- Allocate a fresh directory node `r` + permanent extent keys `loE`/`hiE` (copied from
`nR 0`/`nR 1`), attach an empty resident secondary via `S.create`, allocate its registry head
+ 3 lanes via `regAlloc12 true`, link `r[8] := head u`, and chain `r[10] := nodeArW`.
- Inputs: `nR 0 = ptr aLoSrc`, `nR 1 = ptr aHiSrc`, `nR 2 = dirW`, `nR 3 = pgArW`,
  `nR 4 = .scalar arity`, `nR 5 = nodeArW`, `nR 19 = .nil`.
- Outputs: `nR 5 = .ptr r` (new `nodeArW`), `nR 6 = .ptr r`, `nR 7 = .ptr loE`, `nR 8 = .ptr hiE`;
  `nR 0..4, 9..16, 18, 19` preserved! -/
def allocDirNode (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (Barrier.allocReg (nR S 6))
  (.seq (nR S 17) (Barrier.allocReg (nR S 7))
  (.seq (nR S 17) ((copyKeyFields S (nR S 0) (nR S 7) (nR S 17)).code (nR S 17))
  (.seq (nR S 17) (Barrier.allocReg (nR S 8))
  (.seq (nR S 17) ((copyKeyFields S (nR S 1) (nR S 8) (nR S 17)).code (nR S 17))
  (.seq (nR S 17) ((allocDirInit S).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program S.create (embSec S))
  (.seq (nR S 17) ((allocDirPrepReg S).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program (regAlloc12 true) (embRegN S))
    ((allocDirFinish S).code (nR S 17))))))))))

theorem allocDirNode_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt point tickets owned frame resSet slot db}
    {u aLoSrc aHiSrc arity : ℕ} {dirW pgArW nodeArW : Word} {lo hi : RecordKeys.Key}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hb : BucketRep S c e addr point owned resSet slot db)
    (htkSub : ∀ j row, tickets.lookup j = some row → owned.lookup j = some row)
    (htkDisFl : Disjoint tickets.keys (fleetKeys resSet slot))
    (huFresh : Incidence.Ref.head u ∉ c.nodes.live)
    (huEmpty : db.heaps u = SecondaryStore.empty hp.toVerticalHeap)
    (hloSrc : KeyOwned12 tickets s.heap aLoSrc lo)
    (hhiSrc : KeyOwned12 tickets s.heap aHiSrc hi)
    (hdirW : ∀ a, dirW = .ptr a → a ∈ owned.keys \ fleetKeys resSet slot)
    (hpgArW : ∀ a, pgArW = .ptr a → a ∈ owned.keys \ fleetKeys resSet slot)
    (r0 : s.reg (nR S 0) = .ptr aLoSrc)
    (r1 : s.reg (nR S 1) = .ptr aHiSrc)
    (r2 : s.reg (nR S 2) = dirW)
    (r3 : s.reg (nR S 3) = pgArW)
    (r4 : s.reg (nR S 4) = .scalar (arity : ℝ))
    (r5 : s.reg (nR S 5) = nodeArW) :
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory)
      (r loE hiE aHdr : ℕ) (ownedR regRows owned' : Rows 12) (work : ℕ),
      (allocDirNode S).Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + 185 ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      r ∉ owned.keys ∧ loE ∉ owned.keys ∧ hiE ∉ owned.keys ∧
      r ≠ loE ∧ r ≠ hiE ∧ loE ≠ hiE ∧
      ownedR.keys = {aHdr} ∧ ownedR.Disjoint owned ∧
      aHdr ≠ r ∧ aHdr ≠ loE ∧ aHdr ≠ hiE ∧
      regRows.Disjoint owned ∧ regRows.Disjoint ownedR ∧
      r ∉ regRows.keys ∧ loE ∉ regRows.keys ∧ hiE ∉ regRows.keys ∧
      c'.nodes.live = insert (.head u) c.nodes.live ∧
      (∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c' k ref = Registry.Native.loc c k ref) ∧
      regRows.keys = ({c'.nodes.address (.head u), c'.link .actual (.head u),
        c'.link .canonical (.head u), c'.link .settled (.head u)} : Finset ℕ) ∧
      owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ owned.keys)))) ∧
      (∀ j ∈ owned.keys, owned'.lookup j = owned.lookup j) ∧
      NodeAt12 c' (Function.update addr u r) (Function.update loExt u loE) (Function.update hiExt u hiE)
        tickets owned' u dirW pgArW arity lo hi ∧
      (∃ rRow, owned'.lookup r = some rRow ∧ rRow 10 = nodeArW) ∧
      BucketRep S c' (Registry.Native.moreExtra e (.head u)) (Function.update addr u r) point
        owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) db ∧
      nonFleet owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) =
        nonFleet owned resSet slot + 7 ∧
      fleetCap (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) =
        fleetCap resSet slot + S.spaceC ∧
      fleetCredit (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) =
        fleetCredit resSet slot ∧
      t.reg (nR S 5) = .ptr r ∧ t.reg (nR S 6) = .ptr r ∧
      t.reg (nR S 7) = .ptr loE ∧ t.reg (nR S 8) = .ptr hiE ∧
      (∀ k : Fin 20, (k.val ≤ 4 ∨ 9 ≤ k.val) → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) ∧
      (∀ j ∈ regRows.keys, ∀ row, owned'.lookup j = some row →
        ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ regRows.keys ∪ {r}) := by
  -- Step 1: allocate blank `r` (`nR 6`)
  let r := s.heap.keys.sup Nat.succ
  have hrFresh : r ∉ s.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  let s1 : Store (NavRegs S) 12 := ⟨Function.update s.reg (nR S 6) (.ptr r), s.heap.insert r (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg (nR S 6)).Runs s s1 1 (s.size + 1) := Barrier.allocReg_runs s (nR S 6)
  have hs1Keys : s1.heap.keys = insert r s.heap.keys := rows_keys_insert s.heap r _
  -- Step 2: allocate blank `loE` (`nR 7`) + `copyKeyFields`
  let loE := s1.heap.keys.sup Nat.succ
  have hloEFresh : loE ∉ s1.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  have hloENeR : loE ≠ r := fun eq => hloEFresh (by rw [eq, hs1Keys]; exact Finset.mem_insert_self r _)
  let s2a : Store (NavRegs S) 12 := ⟨Function.update s1.reg (nR S 7) (.ptr loE), s1.heap.insert loE (fun _ => .nil)⟩
  have step2a : (Barrier.allocReg (nR S 7)).Runs s1 s2a 1 (s1.size + 1) := Barrier.allocReg_runs s1 (nR S 7)
  have haLoSrcIn : aLoSrc ∈ s.heap.keys := by obtain ⟨_, rd, _⟩ := hloSrc; exact Finmap.mem_of_lookup_eq_some rd
  have haLoSrcNeR : aLoSrc ≠ r := fun eq => hrFresh (eq ▸ haLoSrcIn)
  have haLoSrcNeLoE : aLoSrc ≠ loE := fun eq => hloEFresh (hs1Keys ▸ Finset.mem_insert_of_mem (eq ▸ haLoSrcIn))
  have hloSrc2a : KeyOwned12 tickets s2a.heap aLoSrc lo :=
    hloSrc.mono ((Finmap.lookup_insert_of_ne _ haLoSrcNeLoE).trans (Finmap.lookup_insert_of_ne _ haLoSrcNeR))
  obtain ⟨rowLoE, hev2b, hkeyLo2b, _, hloEKeep⟩ := copyKeyFields_owned_exec S (nR S 0) (nR S 7) (nR S 17)
    (nR_ne (by decide : (0 : Fin 20) ≠ 17)) (nR_ne (by decide : (7 : Fin 20) ≠ 17)) s2a
    ((Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 7)) ..).trans
      ((Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 6)) ..).trans r0))
    (Function.update_self ..) hloSrc2a (Finmap.lookup_insert ..)
    rfl rfl rfl rfl rfl rfl haLoSrcNeLoE
  let s2b : Store (NavRegs S) 12 := ⟨Function.update s2a.reg (nR S 17) (rowLoE 5), s2a.heap.insert loE rowLoE⟩
  have step2b := ((copyKeyFields S (nR S 0) (nR S 7) (nR S 17)).sound (nR S 17) hev2b).1
  have hs2bKeys : s2b.heap.keys = insert loE (insert r s.heap.keys) := by
    change (s2a.heap.insert loE rowLoE).keys = _
    rw [rows_keys_insert]; change insert loE (s1.heap.insert loE _).keys = _
    rw [rows_keys_insert, Finset.insert_idem, hs1Keys]
  -- Step 3: allocate blank `hiE` (`nR 8`) + `copyKeyFields`
  let hiE := s2b.heap.keys.sup Nat.succ
  have hhiEFresh : hiE ∉ s2b.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  have hhiENeLoE : hiE ≠ loE := fun eq => hhiEFresh (by rw [eq, hs2bKeys]; exact Finset.mem_insert_self loE _)
  have hhiENeR : hiE ≠ r := fun eq => hhiEFresh (by rw [eq, hs2bKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self r _))
  let s3a : Store (NavRegs S) 12 := ⟨Function.update s2b.reg (nR S 8) (.ptr hiE), s2b.heap.insert hiE (fun _ => .nil)⟩
  have step3a : (Barrier.allocReg (nR S 8)).Runs s2b s3a 1 (s2b.size + 1) := Barrier.allocReg_runs s2b (nR S 8)
  have haHiSrcIn : aHiSrc ∈ s.heap.keys := by obtain ⟨_, rd, _⟩ := hhiSrc; exact Finmap.mem_of_lookup_eq_some rd
  have haHiSrcNeR : aHiSrc ≠ r := fun eq => hrFresh (eq ▸ haHiSrcIn)
  have haHiSrcNeLoE : aHiSrc ≠ loE := fun eq => hloEFresh (hs1Keys ▸ Finset.mem_insert_of_mem (eq ▸ haHiSrcIn))
  have haHiSrcNeHiE : aHiSrc ≠ hiE := fun eq => hhiEFresh (hs2bKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (eq ▸ haHiSrcIn)))
  have hhiSrc3a : KeyOwned12 tickets s3a.heap aHiSrc hi :=
    hhiSrc.mono ((Finmap.lookup_insert_of_ne _ haHiSrcNeHiE).trans
      ((Finmap.lookup_insert_of_ne _ haHiSrcNeLoE).trans
        ((Finmap.lookup_insert_of_ne _ haHiSrcNeLoE).trans (Finmap.lookup_insert_of_ne _ haHiSrcNeR))))
  obtain ⟨rowHiE, hev3b, hkeyHi3b, _, hhiEKeep⟩ := copyKeyFields_owned_exec S (nR S 1) (nR S 8) (nR S 17)
    (nR_ne (by decide : (1 : Fin 20) ≠ 17)) (nR_ne (by decide : (8 : Fin 20) ≠ 17)) s3a
    ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 8)) ..).trans
      ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 17)) ..).trans
        ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 7)) ..).trans
          ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 6)) ..).trans r1))))
    (Function.update_self ..) hhiSrc3a (Finmap.lookup_insert ..)
    rfl rfl rfl rfl rfl rfl haHiSrcNeHiE
  let s3b : Store (NavRegs S) 12 := ⟨Function.update s3a.reg (nR S 17) (rowHiE 5), s3a.heap.insert hiE rowHiE⟩
  have step3b := ((copyKeyFields S (nR S 1) (nR S 8) (nR S 17)).sound (nR S 17) hev3b).1
  have hs3bHeap : s3b.heap = ((s.heap.insert r (fun _ => .nil)).insert loE rowLoE).insert hiE rowHiE := by
    apply Finmap.ext_lookup; intro x
    change (((s2a.heap.insert loE rowLoE).insert hiE (fun _ => .nil)).insert hiE rowHiE).lookup x = _
    by_cases hxH : x = hiE
    · subst hxH; simp
    · rw [Finmap.lookup_insert_of_ne _ hxH, Finmap.lookup_insert_of_ne _ hxH, Finmap.lookup_insert_of_ne _ hxH]
      by_cases hxL : x = loE
      · subst hxL; simp
      · rw [Finmap.lookup_insert_of_ne _ hxL, Finmap.lookup_insert_of_ne _ hxL]
        exact (Finmap.lookup_insert_of_ne _ hxL).symm
  -- Freshness facts vs `owned` and `frame`
  have hrNotOwn : r ∉ owned.keys := fun hm => hrFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have hrNotFrame : r ∉ frame.keys := fun hm => hrFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hm)
  have hloENotS : loE ∉ s.heap.keys := fun hm => hloEFresh (hs1Keys ▸ Finset.mem_insert_of_mem hm)
  have hloENotOwn : loE ∉ owned.keys := fun hm => hloENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have hloENotFrame : loE ∉ frame.keys := fun hm => hloENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hm)
  have hhiENotS : hiE ∉ s.heap.keys := fun hm => hhiEFresh (hs2bKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hhiENotOwn : hiE ∉ owned.keys := fun hm => hhiENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have hhiENotFrame : hiE ∉ frame.keys := fun hm => hhiENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hm)
  -- Register values at `s3b`
  have hs3b_nR : ∀ k : Fin 20, k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 17 → s3b.reg (nR S k) = s.reg (nR S k) := by
    intro k h6 h7 h8 h17
    change Function.update (Function.update (Function.update (Function.update (Function.update s.reg
      (nR S 6) (.ptr r)) (nR S 7) (.ptr loE)) (nR S 17) (rowLoE 5)) (nR S 8) (.ptr hiE))
      (nR S 17) (rowHiE 5) (nR S k) = _
    rw [Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h8),
      Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h7),
      Function.update_of_ne (nR_ne h6)]
  have hs3b_2 : s3b.reg (nR S 2) = dirW := (hs3b_nR 2 (by decide) (by decide) (by decide) (by decide)).trans r2
  have hs3b_3 : s3b.reg (nR S 3) = pgArW := (hs3b_nR 3 (by decide) (by decide) (by decide) (by decide)).trans r3
  have hs3b_4 : s3b.reg (nR S 4) = .scalar (arity : ℝ) := (hs3b_nR 4 (by decide) (by decide) (by decide) (by decide)).trans r4
  have hs3b_5 : s3b.reg (nR S 5) = nodeArW := (hs3b_nR 5 (by decide) (by decide) (by decide) (by decide)).trans r5
  have hs3b_6 : s3b.reg (nR S 6) = .ptr r := by
    simp [s3b, s3a, s2b, s2a, s1, nR_ne (by decide : (6 : Fin 20) ≠ 17),
      nR_ne (by decide : (6 : Fin 20) ≠ 8), nR_ne (by decide : (6 : Fin 20) ≠ 7)]
  have hs3b_7 : s3b.reg (nR S 7) = .ptr loE := by
    simp [s3b, s3a, s2b, s2a, nR_ne (by decide : (7 : Fin 20) ≠ 17), nR_ne (by decide : (7 : Fin 20) ≠ 8)]
  have hs3b_8 : s3b.reg (nR S 8) = .ptr hiE := by
    simp [s3b, s3a, nR_ne (by decide : (8 : Fin 20) ≠ 17)]
  -- Step 4: `allocDirInit S`
  let rRowInit : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 12 => Word.nil) 0 dirW) 4 pgArW) 5 (.ptr loE)) 6 (.ptr hiE))
      7 (.scalar (arity : ℝ))) 10 nodeArW
  have hr3bRd : s3b.heap.lookup r = some (fun _ => .nil) := by
    rw [hs3bHeap, Finmap.lookup_insert_of_ne _ hhiENeR.symm, Finmap.lookup_insert_of_ne _ hloENeR.symm,
      Finmap.lookup_insert]
  let s4 : Store (NavRegs S) 12 :=
    ⟨Function.update s3b.reg (embSec S ⟨0, by have := S.hregs; omega⟩) (.ptr r), s3b.heap.insert r rRowInit⟩
  have hev4 : (allocDirInit S).exec s3b = some s4 := by
    simp only [allocDirInit, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs3b_2, hs3b_3, hs3b_4, hs3b_5, hs3b_6, hs3b_7, hs3b_8, hr3bRd, Finmap.lookup_insert,
      Option.bind_some, Pure.pure, Bind.bind]
    congr 1
    refine PointerMachine.Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    apply Finmap.ext_lookup; intro x
    by_cases hx : x = r
    · subst hx; simp [rRowInit]
    · simp [Finmap.lookup_insert_of_ne _ hx]
  have step4 := ((allocDirInit S).sound (nR S 17) hev4).1
  have hs4_nR : ∀ k : Fin 20, s4.reg (nR S k) = s3b.reg (nR S k) := fun k =>
    Function.update_of_ne (nR_ne_embSec S k _) ..
  -- Step 5: `S.create` via `embSec S`
  have hs4_rRd : s4.heap.lookup r = some rRowInit := Finmap.lookup_insert ..
  obtain ⟨t5Sub, aHdr, ownedR, wCre, run5Sub, ht5SubH, hownRDisS4, hatR, ⟨aRow0, haRow0Rd, ha3, ha5, ha10, ha11⟩, _, hwCre⟩ :=
    S.create_runs ⟨s4.reg ∘ embSec S, s4.heap⟩ s4.heap r rRowInit rfl hs4_rRd (by simp [s4])
  obtain ⟨s5, step5, hs5h, _, hs5Out⟩ := regMap_emb_runs S.create (embSec S) s4 run5Sub
  have hs5_nR : ∀ k : Fin 20, s5.reg (nR S k) = s3b.reg (nR S k) := fun k =>
    (hs5Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embSec S k j hj.symm)).trans (hs4_nR k)
  -- `ownedR` properties
  have hownRKeys : ownedR.keys = {aHdr} := S.empty_keys hatR
  have haHdrInR : aHdr ∈ ownedR.keys := hownRKeys ▸ Finset.mem_singleton_self aHdr
  have hownRNotS4 : ∀ x ∈ ownedR.keys, x ∉ s4.heap.keys := fun x hx hm =>
    hownRDisS4 x (Finmap.mem_keys.mp hx) (Finmap.mem_keys.mp hm)
  have hs4Keys : s4.heap.keys = insert hiE (insert loE (insert r s.heap.keys)) := by
    change (s3b.heap.insert r rRowInit).keys = _
    rw [rows_keys_insert, hs3bHeap, rows_keys_insert, rows_keys_insert, rows_keys_insert]
    ext x; simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | rfl | rfl | rfl | h)
      · exact .inr (.inr (.inl rfl))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr h))
    · rintro (rfl | rfl | rfl | h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr h)))
  have hownRDisOwn : ownedR.Disjoint owned := fun x h1 h2 =>
    hownRNotS4 x (Finmap.mem_keys.mpr h1) (hs4Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr h2)))))
  have hownRDisFrame : ownedR.Disjoint frame := fun x h1 h2 =>
    hownRNotS4 x (Finmap.mem_keys.mpr h1) (hs4Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ (Finmap.mem_keys.mpr h2)))))
  have haHdrNeR : aHdr ≠ r := fun eq => hownRNotS4 aHdr haHdrInR (by rw [eq, hs4Keys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self r _)))
  have haHdrNeLoE : aHdr ≠ loE := fun eq => hownRNotS4 aHdr haHdrInR (by rw [eq, hs4Keys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self loE _))
  have haHdrNeHiE : aHdr ≠ hiE := fun eq => hownRNotS4 aHdr haHdrInR (by rw [eq, hs4Keys]; exact Finset.mem_insert_self hiE _)
  -- Step 6: `allocDirPrepReg S`
  let s6 := ((s5.put (embRegN S 0) (.ptr r)).put (embRegN S 1) .nil).put (embRegN S 2) .nil
  have hne_0_1 : embRegN S 0 ≠ embRegN S 1 := (embRegN S).injective.ne (by decide)
  have hne_0_2 : embRegN S 0 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hne_1_2 : embRegN S 1 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hev6 : (allocDirPrepReg S).exec s5 = some s6 := by
    simp only [allocDirPrepReg, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs5_nR 6, hs3b_6, Option.bind_some]
    rfl
  have step6 := ((allocDirPrepReg S).sound (nR S 17) hev6).1
  have hs6_emb0 : s6.reg (embRegN S 0) = .ptr r := by simp [s6, Store.put, hne_0_2, hne_0_1]
  have hs6_emb1 : s6.reg (embRegN S 1) = .nil := by simp [s6, Store.put, hne_1_2]
  have hs6_emb2 : s6.reg (embRegN S 2) = .nil := by simp [s6, Store.put]
  have hs6_nR : ∀ k : Fin 20, s6.reg (nR S k) = s3b.reg (nR S k) := fun k => by
    simp [s6, Store.put, nR_ne_embRegN S k 2, nR_ne_embRegN S k 1, nR_ne_embRegN S k 0, hs5_nR k]
  -- Decompose `s6.heap = ownedPre ∪ frame` (disjoint) for `regAlloc12 true`
  let rRowSec : Fin 12 → Word := Function.update (Function.update rRowInit 1 (.ptr aHdr)) 2 (.ptr aHdr)
  let ownedBase3 : Rows 12 := ((owned.insert r rRowSec).insert loE rowLoE).insert hiE rowHiE
  let ownedPre : Rows 12 := ownedR ∪ ownedBase3
  have hbase3DisF : ownedBase3.Disjoint frame := by
    intro x h1 h2
    have h1k : x ∈ ownedBase3.keys := Finmap.mem_keys.mpr h1
    simp only [ownedBase3, rows_keys_insert, Finset.mem_insert] at h1k
    rcases h1k with rfl | rfl | rfl | hm
    · exact hhiENotFrame (Finmap.mem_keys.mpr h2)
    · exact hloENotFrame (Finmap.mem_keys.mpr h2)
    · exact hrNotFrame (Finmap.mem_keys.mpr h2)
    · exact hdisOF x (Finmap.mem_keys.mp hm) h2
  have hownPreDisF : ownedPre.Disjoint frame := fun x h1 h2 =>
    (Finmap.mem_union.mp h1).elim (fun h => hownRDisFrame x h h2) (fun h => hbase3DisF x h h2)
  have hownRDisBase3 : ownedR.Disjoint ownedBase3 := by
    intro x h1 h2
    have h1k : x ∈ ownedR.keys := Finmap.mem_keys.mpr h1
    have h2k : x ∈ ownedBase3.keys := Finmap.mem_keys.mpr h2
    rw [hownRKeys, Finset.mem_singleton] at h1k; subst x
    simp only [ownedBase3, rows_keys_insert, Finset.mem_insert] at h2k
    rcases h2k with h | h | h | hm
    · exact haHdrNeHiE h
    · exact haHdrNeLoE h
    · exact haHdrNeR h
    · exact hownRDisOwn aHdr (Finmap.mem_keys.mp haHdrInR) (Finmap.mem_keys.mp hm)
  have hs6HeapEq : s6.heap = ownedPre ∪ frame := by
    change s5.heap = _
    rw [hs5h, ht5SubH]
    apply Finmap.ext_lookup; intro x
    by_cases hxR : x ∈ ownedR
    · rw [Finmap.lookup_union_left hxR, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hxR)),
        Finmap.lookup_union_left hxR]
    · rw [Finmap.lookup_union_right hxR]
      by_cases hxF : x ∈ frame
      · have hneR : x ≠ r := fun eq => hrNotFrame (eq ▸ Finmap.mem_keys.mpr hxF)
        have hneLo : x ≠ loE := fun eq => hloENotFrame (eq ▸ Finmap.mem_keys.mpr hxF)
        have hneHi : x ≠ hiE := fun eq => hhiENotFrame (eq ▸ Finmap.mem_keys.mpr hxF)
        have hnotPre : x ∉ ownedPre := fun hm => hownPreDisF x hm hxF
        have hnotOwn : x ∉ owned := fun hm => hdisOF x hm hxF
        rw [Finmap.lookup_union_right hnotPre, Finmap.lookup_insert_of_ne _ hneR]
        change (s3b.heap.insert r rRowInit).lookup x = _
        rw [Finmap.lookup_insert_of_ne _ hneR, hs3bHeap, Finmap.lookup_insert_of_ne _ hneHi,
          Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR, hheap,
          Finmap.lookup_union_right hnotOwn]
      · have hxBase : x ∈ ownedPre ↔ x ∈ ownedBase3 := by
          simp [ownedPre, Finmap.mem_union, hxR]
        by_cases hxB : x ∈ ownedBase3
        · rw [Finmap.lookup_union_left (hxBase.mpr hxB), Finmap.lookup_union_right hxR]
          by_cases hxr : x = r
          · subst hxr
            rw [Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ hhiENeR.symm,
              Finmap.lookup_insert_of_ne _ hloENeR.symm, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ hxr]
            change (s3b.heap.insert r rRowInit).lookup x = _
            rw [Finmap.lookup_insert_of_ne _ hxr, hs3bHeap]
            by_cases hxH : x = hiE
            · subst hxH; simp [ownedBase3]
            · rw [Finmap.lookup_insert_of_ne _ hxH, Finmap.lookup_insert_of_ne _ hxH]
              by_cases hxL : x = loE
              · subst hxL; simp
              · rw [Finmap.lookup_insert_of_ne _ hxL, Finmap.lookup_insert_of_ne _ hxL,
                  Finmap.lookup_insert_of_ne _ hxr, Finmap.lookup_insert_of_ne _ hxr, hheap]
                by_cases hxO : x ∈ owned
                · rw [Finmap.lookup_union_left hxO]
                · rw [Finmap.lookup_union_right hxO, Finmap.lookup_eq_none.mpr hxF, Finmap.lookup_eq_none.mpr hxO]
        · have hnotPre : x ∉ ownedPre := fun hm => hxB (hxBase.mp hm)
          rw [Finmap.lookup_union_right hnotPre, Finmap.lookup_eq_none.mpr hxF]
          have hneR : x ≠ r := fun eq => hxB (by subst eq; simp [ownedBase3])
          have hneLo : x ≠ loE := fun eq => hxB (by subst eq; simp [ownedBase3])
          have hneHi : x ≠ hiE := fun eq => hxB (by subst eq; simp [ownedBase3])
          have hnotOwn : x ∉ owned := fun hm => hxB (by simp [ownedBase3, hm])
          rw [Finmap.lookup_insert_of_ne _ hneR]
          change (s3b.heap.insert r rRowInit).lookup x = none
          rw [Finmap.lookup_insert_of_ne _ hneR, hs3bHeap, Finmap.lookup_insert_of_ne _ hneHi,
            Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR, hheap,
            Finmap.lookup_union_right hnotOwn, Finmap.lookup_eq_none.mpr hxF]
  -- `ownedPre` satisfies `hown6` (6-field pointer closure!)
  have hownPreKeys : ownedPre.keys = insert hiE (insert loE (insert r (ownedR.keys ∪ owned.keys))) := by
    simp only [ownedPre, ownedBase3, Finmap.keys_union, rows_keys_insert]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hR | rfl | rfl | rfl | hO)
      · exact .inr (.inr (.inr (.inl hR)))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr hO)))
    · rintro (rfl | rfl | rfl | hR | hO)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inl hR
      · exact .inr (.inr (.inr (.inr hO)))
  have hownPre6 : ∀ j row, ownedPre.lookup j = some row →
      ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ ownedPre.keys := by
    intro j row rd fk a hf
    by_cases hjR : j ∈ ownedR
    · rw [Finmap.lookup_union_left hjR] at rd
      have hcl := S.closed_ptrs hatR j row rd (Fin.castAdd 4 fk)
      have hnot35 : j = aHdr → Fin.castAdd 4 fk ≠ 3 ∧ Fin.castAdd 4 fk ≠ 5 := by
        intro eq; subst eq
        have hreq : row = aRow0 := Option.some.inj (rd.symm.trans haRow0Rd)
        subst hreq
        constructor
        · intro h3
          have h3' : Fin.castAdd 6 fk = (3 : Fin 12) := Fin.ext (by have := congrArg Fin.val h3; simpa using this)
          rw [h3', ha3] at hf; cases hf
        · intro h5
          have h5' : Fin.castAdd 6 fk = (5 : Fin 12) := Fin.ext (by have := congrArg Fin.val h5; simpa using this)
          rw [h5', ha5] at hf; cases hf
      have hcast : Fin.castAdd 2 (Fin.castAdd 4 fk) = Fin.castAdd 6 fk := Fin.ext rfl
      have haInR := (hcl hnot35 a (hcast.symm ▸ hf)).1
      rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haInR)))
    · rw [Finmap.lookup_union_right hjR] at rd
      by_cases hjHi : j = hiE
      · subst j
        have heq : row = rowHiE := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
        subst row
        have htkA := hkeyHi3b.ptrs rowHiE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
        have haO : a ∈ owned.keys := by
          obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
          exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
        rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
      · rw [Finmap.lookup_insert_of_ne _ hjHi] at rd
        by_cases hjLo : j = loE
        · subst j
          have heq : row = rowLoE := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
          subst row
          have htkA := hkeyLo2b.ptrs rowLoE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
          have haO : a ∈ owned.keys := by
            obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
            exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
          rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
        · rw [Finmap.lookup_insert_of_ne _ hjLo] at rd
          by_cases hjr : j = r
          · subst j
            have heq : row = rRowSec := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
            subst row
            fin_cases fk <;> simp [rRowSec, rRowInit] at hf
            · have haO := (Finset.mem_sdiff.mp (hdirW a hf)).1
              rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
            · subst hf; rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haHdrInR)))
            · subst hf; rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haHdrInR)))
            · have haO := (Finset.mem_sdiff.mp (hpgArW a hf)).1
              rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
            · subst hf; rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self loE _)
          · rw [Finmap.lookup_insert_of_ne _ hjr] at rd
            have haO := hb.closed6 j row rd fk a hf
            rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
  -- Step 7: `regAlloc12 true` via `embRegN S`
  have hrInPre : r ∈ ownedPre.keys := hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self r _))
  obtain ⟨t7Sub, regRows, d, f, run7Sub, ht7SubH, hregDisPre, hregDisF, hbuilt, hregKeys, hregExt, ht7Sub3, _⟩ :=
    regAlloc12_runs (.head u) r ⟨s6.reg ∘ embRegN S, s6.heap⟩ hs6HeapEq hownPreDisF
      hownPre6 hrInPre hs6_emb0
      (fun a eq => by change s6.reg (embRegN S 1) = .ptr a at eq; rw [hs6_emb1] at eq; cases eq)
      (fun a eq => by change s6.reg (embRegN S 2) = .ptr a at eq; rw [hs6_emb2] at eq; cases eq)
  obtain ⟨s7, step7, hs7h, hs7Emb, hs7Out⟩ := regMap_emb_runs (regAlloc12 true) (embRegN S) s6 run7Sub
  have hs7_nR : ∀ k : Fin 20, s7.reg (nR S k) = s3b.reg (nR S k) := fun k =>
    (hs7Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embRegN S k j hj.symm)).trans (hs6_nR k)
  have hs7_emb3 : s7.reg (embRegN S 3) = .ptr d := (hs7Emb 3).trans ht7Sub3
  -- Step 8: `allocDirFinish S` (`r[8] := d`, `nR 5 := r`)
  have hrNotReg : r ∉ regRows := fun hm => hregDisPre r hm (Finmap.mem_keys.mp hrInPre)
  have hloENotReg : loE ∉ regRows.keys := fun hm =>
    hregDisPre loE (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self loE _)))
  have hhiENotReg : hiE ∉ regRows.keys := fun hm =>
    hregDisPre hiE (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_self hiE _))
  have hrPreRd : ownedPre.lookup r = some rRowSec := by
    have hrNotOwnR : r ∉ ownedR := fun hm => haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ Finmap.mem_keys.mpr hm)).symm
    rw [Finmap.lookup_union_right hrNotOwnR, Finmap.lookup_insert_of_ne _ hhiENeR.symm,
      Finmap.lookup_insert_of_ne _ hloENeR.symm, Finmap.lookup_insert]
  have hr7Rd : s7.heap.lookup r = some rRowSec := by
    rw [hs7h, ht7SubH, Finmap.lookup_union_right hrNotReg,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hrInPre), hrPreRd]
  let rRowFinal : Fin 12 → Word := Function.update rRowSec 8 (.ptr d)
  let t : Store (NavRegs S) 12 := ⟨Function.update s7.reg (nR S 5) (.ptr r), s7.heap.insert r rRowFinal⟩
  have hev8 : (allocDirFinish S).exec s7 = some t := by
    simp only [allocDirFinish, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs7_nR 6, hs3b_6, hs7_emb3, hr7Rd, Option.bind_some, Pure.pure, Bind.bind]
    rfl
  have step8 := ((allocDirFinish S).sound (nR S 17) hev8).1
  -- Assemble full `Runs`
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2a
    (Routine.seq_runs (nR S 17) step2b
    (Routine.seq_runs (nR S 17) step3a
    (Routine.seq_runs (nR S 17) step3b
    (Routine.seq_runs (nR S 17) step4
    (Routine.seq_runs (nR S 17) step5
    (Routine.seq_runs (nR S 17) step6
    (Routine.seq_runs (nR S 17) step7 step8))))))))
  -- Sizes
  have hs1Sz : s1.size = s.size + 1 := by
    change s1.heap.keys.card = s.heap.keys.card + 1; rw [hs1Keys, Finset.card_insert_of_notMem hrFresh]
  have hs2aSz : s2a.size = s.size + 2 := by
    change (s1.heap.insert loE _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem hloEFresh]; exact congrArg (· + 1) hs1Sz
  have hs2bSz : s2b.size = s.size + 2 := by
    change s2b.heap.keys.card = s.heap.keys.card + 2
    rw [hs2bKeys, Finset.card_insert_of_notMem (by rw [← hs1Keys]; exact hloEFresh),
      Finset.card_insert_of_notMem hrFresh]
  have hs3aSz : s3a.size = s.size + 3 := by
    change (s2b.heap.insert hiE _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem hhiEFresh]; exact congrArg (· + 1) hs2bSz
  have hs3bSz : s3b.size = s.size + 3 := by
    have h3bK : s3b.heap.keys = insert hiE s2b.heap.keys := by
      rw [hs3bHeap, rows_keys_insert, rows_keys_insert, rows_keys_insert, hs2bKeys]
    change s3b.heap.keys.card = _
    rw [h3bK, Finset.card_insert_of_notMem hhiEFresh]; exact congrArg (· + 1) hs2bSz
  have hs4Sz : s4.size = s.size + 3 := by
    change s4.heap.keys.card = _
    rw [hs4Keys, ← hs2bKeys, Finset.card_insert_of_notMem hhiEFresh]; exact congrArg (· + 1) hs2bSz
  have hs5Sz : s5.size = s.size + 4 := by
    change s5.heap.keys.card = _
    rw [hs5h, ht5SubH, rows_union_card (by
      intro x h1 h2
      have h2k : x ∈ s4.heap.keys := by
        have hm := Finmap.mem_keys.mpr h2
        rw [rows_keys_insert] at hm
        rcases Finset.mem_insert.mp hm with rfl | h
        · exact Finmap.mem_of_lookup_eq_some hs4_rRd
        · exact h
      exact hownRDisS4 x h1 (Finmap.mem_keys.mp h2k)), hownRKeys, Finset.card_singleton]
    have hcardIns : (s4.heap.insert r rRowSec).keys.card = s4.heap.keys.card := by
      rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hs4_rRd)]
    rw [hcardIns]; change 1 + s4.size = _; omega
  have hs6Sz : s6.size = s.size + 4 := hs5Sz
  have hs7Sz : s7.size = s.size + 8 := by
    have hdisRF : regRows.Disjoint (ownedPre ∪ frame) := fun x h1 h2 =>
      (Finmap.mem_union.mp h2).elim (hregDisPre x h1) (hregDisF x h1)
    change s7.heap.keys.card = _
    rw [hs7h, ht7SubH, rows_union_card hdisRF, ← hs6HeapEq, hregKeys,
      List.toFinset_card_of_nodup hbuilt.distinct]
    simp only [Registry.Native.addresses, Registry.Native.lanes, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil]
    change 4 + s6.size = _; omega
  -- Construct `owned'`, `c'`, and prove all postconditions
  let owned' : Rows 12 := (regRows ∪ ownedPre).insert r rRowFinal
  have hown'DisF : owned'.Disjoint frame := by
    intro x h1 h2
    have h1k := Finmap.mem_keys.mpr h1
    rw [rows_keys_insert, Finset.mem_insert] at h1k
    rcases h1k with rfl | hm
    · exact hrNotFrame (Finmap.mem_keys.mpr h2)
    · exact (Finmap.mem_union.mp (Finmap.mem_keys.mp hm)).elim (fun h => hregDisF x h h2) (fun h => hownPreDisF x h h2)
  have htHeapEq : t.heap = owned' ∪ frame := by
    change s7.heap.insert r rRowFinal = _
    rw [hs7h, ht7SubH, ← Finmap.union_assoc, insert_union_left]
  have hregDisOwn : regRows.Disjoint owned := fun x h1 h2 =>
    hregDisPre x h1 (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finmap.mem_keys.mpr h2))))))
  have hregDisOwnR : regRows.Disjoint ownedR := fun x h1 h2 =>
    hregDisPre x h1 (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finmap.mem_keys.mpr h2))))))
  have hown'Keys : owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ owned.keys)))) := by
    simp only [owned', rows_keys_insert, Finmap.keys_union, hownPreKeys]
    ext x; simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (rfl | hReg | rfl | rfl | rfl | hOR | hO)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr (.inl hReg))))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inl hOR)))
      · exact .inr (.inr (.inr (.inr (.inr hO))))
    · rintro (rfl | rfl | rfl | hOR | hReg | hO)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hOR)))))
      · exact .inr (.inl hReg)
      · exact .inr (.inr (.inr (.inr (.inr (.inr hO)))))
  have hown'LookupOld : ∀ j ∈ owned.keys, owned'.lookup j = owned.lookup j := by
    intro j hj
    have hneR : j ≠ r := fun eq => hrNotOwn (eq ▸ hj)
    have hneLo : j ≠ loE := fun eq => hloENotOwn (eq ▸ hj)
    have hneHi : j ≠ hiE := fun eq => hhiENotOwn (eq ▸ hj)
    have hnotReg : j ∉ regRows := fun hm => hregDisOwn j hm (Finmap.mem_keys.mp hj)
    have hnotOwnR : j ∉ ownedR := fun hm => hownRDisOwn j hm (Finmap.mem_keys.mp hj)
    simp only [owned', ownedPre, ownedBase3]
    rw [Finmap.lookup_insert_of_ne _ hneR, Finmap.lookup_union_right hnotReg,
      Finmap.lookup_union_right hnotOwnR, Finmap.lookup_insert_of_ne _ hneHi,
      Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR]
  -- `Registry.Native.At` on `ownedPre` (for `hbuilt.enrol`)
  have hregPre : Registry.Native.At c e (Barrier.projectN 6 ownedPre) db.links := by
    refine hb.reg.mono (fun k ref href => ?_)
    have hmemO := hb.regIn k ref href
    have hneR : Registry.Native.loc c k ref ≠ r := fun eq => hrNotOwn (eq ▸ hmemO)
    have hneLo : Registry.Native.loc c k ref ≠ loE := fun eq => hloENotOwn (eq ▸ hmemO)
    have hneHi : Registry.Native.loc c k ref ≠ hiE := fun eq => hhiENotOwn (eq ▸ hmemO)
    have hnotOwnR : Registry.Native.loc c k ref ∉ ownedR := fun hm => hownRDisOwn _ hm (Finmap.mem_keys.mp hmemO)
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    simp only [ownedPre, ownedBase3]
    rw [Finmap.lookup_union_right hnotOwnR, Finmap.lookup_insert_of_ne _ hneHi,
      Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR]
  let c' := Registry.Native.extendedDirectory c (.head u) (Registry.Native.index d f)
    (hbuilt.fresh_for hregPre) hbuilt.injective
  have hc'Live : c'.nodes.live = insert (.head u) c.nodes.live := rfl
  have hc'Loc : ∀ k ref, Registry.Native.loc c' k ref =
      if ref = .head u then Registry.Native.index d f k else Registry.Native.loc c k ref := by
    intro k ref; cases k <;> exact Function.update_apply ..
  have hc'Stable : ∀ k ref, ref ∈ c.nodes.live →
      Registry.Native.loc c' k ref = Registry.Native.loc c k ref := fun k ref href => by
    rw [hc'Loc, ite_eq_right (fun eq => huFresh (by rw [← eq]; exact href))]
  have hc'HeadD : c'.nodes.address (.head u) = d := (hc'Loc none (.head u)).trans (by simp [Registry.Native.index])
  have hregCellsEq : regRows.keys =
      ({c'.nodes.address (.head u), c'.link .actual (.head u),
        c'.link .canonical (.head u), c'.link .settled (.head u)} : Finset ℕ) := by
    rw [hregKeys, hc'HeadD,
      show c'.link .actual (.head u) = f .actual from (hc'Loc (some .actual) (.head u)).trans (by simp [Registry.Native.index]),
      show c'.link .canonical (.head u) = f .canonical from (hc'Loc (some .canonical) (.head u)).trans (by simp [Registry.Native.index]),
      show c'.link .settled (.head u) = f .settled from (hc'Loc (some .settled) (.head u)).trans (by simp [Registry.Native.index])]
    ext x; simp only [Registry.Native.addresses, Registry.Native.lanes, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  obtain ⟨hregEnrol, hclosedEnrol⟩ := hbuilt.enrol hregPre hb.regClosed huFresh
  -- `owned'` agrees with `regRows ∪ ownedPre` on fields `0..5` everywhere (only `r[8]` changed!)
  have hreg' : Registry.Native.At c' (Registry.Native.moreExtra e (.head u)) (Barrier.projectN 6 owned') db.links := by
    refine hregEnrol.mono (fun k ref href => ?_)
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    have hneR : Registry.Native.loc c' k ref ≠ r := by
      rw [hc'Live, Finset.mem_insert] at href
      rcases href with rfl | hold
      · rw [hc'Loc]; simp only [ite_true]
        intro eq; exact hrNotReg (Finmap.mem_keys.mp (hregKeys ▸ eq ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)))
      · rw [hc'Stable k ref hold]; exact fun eq => hrNotOwn (eq ▸ hb.regIn k ref hold)
    rw [Finmap.lookup_insert_of_ne _ hneR]
  -- `FleetRep S owned' (insert r resSet) slot'` via `FleetRep.add_slot`!
  let slot' := Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩
  have hrNotRes : r ∉ resSet := fun hm => by
    obtain ⟨_, _, ⟨rRow, rRd, _⟩, _⟩ := S.header_mem (hb.fleet.slots r hm)
    exact hrNotOwn (Finmap.mem_of_lookup_eq_some rRd)
  have hrNotFl : r ∉ fleetKeys resSet slot := fun hm => hrNotOwn (hb.fleet.keys_sub hm)
  have hatR' : S.At owned' r aHdr S.emptyState ownedR := by
    refine S.at_congr hatR ⟨rRowFinal, Finmap.lookup_insert ..,
      by simp [rRowFinal, rRowSec], by simp [rRowFinal, rRowSec]⟩
      (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
  have hown'LookupOwnR : ∀ j ∈ ownedR.keys, owned'.lookup j = ownedR.lookup j := by
    intro j hj
    have hneR : j ≠ r := fun eq => haHdrNeR ((Finset.mem_singleton.mp (hownRKeys ▸ hj)).symm.trans eq)
    have hnotReg : j ∉ regRows := fun hm => hregDisOwnR j hm (Finmap.mem_keys.mp hj)
    simp only [owned', ownedPre]
    rw [Finmap.lookup_insert_of_ne _ hneR, Finmap.lookup_union_right hnotReg,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hj)]
  have hfleet' : FleetRep S owned' (insert r resSet) slot' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s0 hs0
      rcases Finset.mem_insert.mp hs0 with rfl | hsOld
      · simpa [slot'] using hatR'
      · have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hsOld)
        simp only [slot', Function.update_of_ne hne]
        obtain ⟨_, _, ⟨sRow, sRd, s1p, s2p⟩, _⟩ := S.header_mem (hb.fleet.slots s0 hsOld)
        exact S.at_congr (hb.fleet.slots s0 hsOld)
          ⟨sRow, (hown'LookupOld s0 (Finmap.mem_of_lookup_eq_some sRd)).trans sRd, s1p, s2p⟩
          (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    · intro s0 hs0 j row rd
      rcases Finset.mem_insert.mp hs0 with rfl | hsOld
      · simp only [slot', Function.update_self] at rd
        exact (hown'LookupOwnR j (Finmap.mem_of_lookup_eq_some rd)).trans rd
      · have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hsOld)
        simp only [slot', Function.update_of_ne hne] at rd
        have hhi := hb.fleet.sub s0 hsOld j row rd
        exact (hown'LookupOld j (Finmap.mem_of_lookup_eq_some hhi)).trans hhi
    · intro q1 hq1 q2 hq2 hne
      rcases Finset.mem_insert.mp hq1 with rfl | h1 <;> rcases Finset.mem_insert.mp hq2 with rfl | h2
      · exact (hne rfl).elim
      · have hne2 : q2 ≠ r := hne.symm
        simp only [slot', Function.update_self, Function.update_of_ne hne2]
        intro j hj1 hj2
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hj2
        exact hownRDisOwn j hj1 (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (hb.fleet.sub q2 h2 j row rd)))
      · simp only [slot', Function.update_self, Function.update_of_ne hne]
        intro j hj1 hj2
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hj1
        exact hownRDisOwn j hj2 (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (hb.fleet.sub q1 h1 j row rd)))
      · have hne1 : q1 ≠ r := fun eq => hrNotRes (eq ▸ h1)
        have hne2 : q2 ≠ r := fun eq => hrNotRes (eq ▸ h2)
        simp only [slot', Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hb.fleet.disj q1 h1 q2 h2 hne
    · intro q1 hq1 q2 hq2
      rcases Finset.mem_insert.mp hq1 with rfl | h1
      · simp only [slot', Function.update_self]
        rcases Finset.mem_insert.mp hq2 with rfl | h2
        · intro hm; exact haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ hm)).symm
        · intro hm
          obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (hb.fleet.slots q2 h2)
          exact hownRDisOwn q2 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some sRd))
      · have hne1 : q1 ≠ r := fun eq => hrNotRes (eq ▸ h1)
        simp only [slot', Function.update_of_ne hne1]
        rcases Finset.mem_insert.mp hq2 with rfl | h2
        · intro hm; exact hrNotFl (Finset.mem_biUnion.mpr ⟨q1, h1, hm⟩)
        · exact hb.fleet.noDir q1 h1 q2 h2
    · intro q0 hq0 aRow rd
      rcases Finset.mem_insert.mp hq0 with rfl | h0
      · have rd' : ownedR.lookup aHdr = some aRow := by
          dsimp only [slot'] at rd; rw [Function.update_self] at rd; exact rd
        have heq : aRow = aRow0 := Option.some.inj (rd'.symm.trans haRow0Rd)
        subst heq; exact ⟨ha3, ha5, ha10, ha11⟩
      · have hne : q0 ≠ r := fun eq => hrNotRes (eq ▸ h0)
        have rd' : (slot q0).owned.lookup (slot q0).header = some aRow := by
          dsimp only [slot'] at rd; rw [Function.update_of_ne hne] at rd; exact rd
        exact hb.fleet.blankOuter q0 h0 aRow rd'
  have hflKeys' : fleetKeys (insert r resSet) slot' = ownedR.keys ∪ fleetKeys resSet slot := by
    unfold fleetKeys
    rw [Finset.biUnion_insert]; simp only [slot', Function.update_self]
    congr 1; refine Finset.biUnion_congr rfl fun s0 hs0 => ?_
    have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
    simp [Function.update_of_ne hne]
  -- `BucketRep S` for `owned'`
  have hregIn' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∈ owned'.keys := fun k ref href => by
    have := hreg'.loc_live k href; rwa [Barrier.projectN_keys] at this
  have hdisjRegFl' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ fleetKeys (insert r resSet) slot' := by
    intro k ref href hm
    rw [hflKeys', Finset.mem_union] at hm
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc] at hm; simp only [ite_true] at hm
      have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
      rcases hm with h1 | h2
      · exact hregDisOwnR _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp h1)
      · exact hregDisOwn _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp (hb.fleet.keys_sub h2))
    · rw [hc'Stable k ref hold] at hm
      rcases hm with h1 | h2
      · exact hownRDisOwn _ (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (hb.regIn k ref hold))
      · exact hb.disjRegFleet k ref hold h2
  have hdisjRegRes' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ insert r resSet := by
    intro k ref href hm
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc] at hm; simp only [ite_true] at hm
      have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hrNotReg (Finmap.mem_keys.mp (h1 ▸ hmemR))
      · obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (hb.fleet.slots _ h2)
        exact hregDisOwn _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some sRd))
    · rw [hc'Stable k ref hold] at hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hrNotOwn (h1 ▸ hb.regIn k ref hold)
      · exact hb.disjRegRes k ref hold h2
  have hown'LookupReg : ∀ j ∈ regRows.keys, owned'.lookup j = regRows.lookup j := fun j hj => by
    have hneR : j ≠ r := fun eq => hrNotReg (Finmap.mem_keys.mp (eq ▸ hj))
    simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hneR, Finmap.lookup_union_left (Finmap.mem_keys.mp hj)]
  have hregCl6 : ∀ j ∈ regRows.keys, ∀ row, owned'.lookup j = some row →
      ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ regRows.keys ∪ {r} := by
    intro j hjReg row rd fk a hf
    rw [hown'LookupReg j hjReg] at rd
    have hjAddrs := List.mem_toFinset.mp (hregKeys ▸ hjReg)
    by_cases hjD : j = d
    · subst j
      obtain ⟨r6, rd6, h3p, h4p, h5p, hslots⟩ := hbuilt.header
      have hprojD : Barrier.projectRow 6 row = r6 := by
        have : (Barrier.projectN 6 (regRows ∪ ownedPre)).lookup d = some (Barrier.projectRow 6 row) := by
          rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjReg), rd]; rfl
        exact Option.some.inj (this.symm.trans rd6)
      have hrf : r6 fk = .ptr a := by
        have := congrFun hprojD fk; simp only [Barrier.projectRow] at this; exact this.symm.trans hf
      fin_cases fk
      · have hslot : r6 0 = .ptr (f .actual) := hslots .actual (f .actual) (by simp [Registry.Native.lanes])
        change r6 0 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .actual)))
      · have hslot : r6 1 = .ptr (f .canonical) := hslots .canonical (f .canonical) (by simp [Registry.Native.lanes])
        change r6 1 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .canonical)))
      · have hslot : r6 2 = .ptr (f .settled) := hslots .settled (f .settled) (by simp [Registry.Native.lanes])
        change r6 2 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .settled)))
      · change r6 3 = .ptr a at hrf; rw [h3p] at hrf; cases hrf; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · change r6 4 = .ptr a at hrf; change r6 4 = s6.reg (embRegN S 1) at h4p; rw [h4p, hs6_emb1] at hrf; cases hrf
      · change r6 5 = .ptr a at hrf; change r6 5 = s6.reg (embRegN S 2) at h5p; rw [h5p, hs6_emb2] at hrf; cases hrf
    · have hmemLane : ∃ k : Registry.Native.Lane, j = f k := by
        simp only [Registry.Native.addresses, Registry.Native.lanes, List.mem_cons,
          List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hjAddrs
        rcases hjAddrs with rfl | rfl | rfl | rfl
        · exact (hjD rfl).elim
        · exact ⟨.settled, rfl⟩
        · exact ⟨.canonical, rfl⟩
        · exact ⟨.actual, rfl⟩
      obtain ⟨k, rfl⟩ := hmemLane
      have hlk6 := hbuilt.links k (f k) (by cases k <;> simp [Registry.Native.lanes])
      have hproj : Barrier.projectRow 6 row = Registry.Native.blankLink (f k) d (Registry.Native.tagValue (.head u)) := by
        have : (Barrier.projectN 6 (regRows ∪ ownedPre)).lookup (f k) = some (Barrier.projectRow 6 row) := by
          rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjReg), rd]; rfl
        exact Option.some.inj (this.symm.trans hlk6)
      have hrf := (congrFun hproj fk).symm.trans hf
      fin_cases fk <;> simp [Registry.Native.blankLink, Registry.Native.tagValue] at hrf
      · subst hrf; exact Finset.mem_union_left _ hjReg
      · subst hrf; exact Finset.mem_union_left _ hjReg
      · subst hrf; exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr List.mem_cons_self)
  have hbkt' : BucketRep S c' (Registry.Native.moreExtra e (.head u)) (Function.update addr u r) point
      owned' (insert r resSet) slot' db := by
    refine ⟨hreg', hclosedEnrol, hregIn', hfleet', ?_, ?_, ?_, ?_, hdisjRegFl', hdisjRegRes', ?_⟩
    · intro v hv
      rw [hc'Live, Finset.mem_insert] at hv
      rcases hv with heq | hold
      · cases heq
        simp only [Function.update_self]
        have hdInReg : d ∈ regRows.keys := hregKeys ▸ List.mem_toFinset.mpr List.mem_cons_self
        obtain ⟨dRow, hdRd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hdInReg)
        obtain ⟨r6, rd6, h3p, _, _, _⟩ := hbuilt.header
        have hprojD : Barrier.projectRow 6 dRow = r6 := by
          have : (Barrier.projectN 6 (regRows ∪ ownedPre)).lookup d = some (Barrier.projectRow 6 dRow) := by
            rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRd]; rfl
          exact Option.some.inj (this.symm.trans rd6)
        have hd3 : dRow 3 = .ptr r := by
          have := congrFun hprojD 3; simpa [Barrier.projectRow] using this.trans h3p
        refine ⟨Finset.mem_insert_self r _, ⟨dRow, by rw [hc'HeadD]; exact (hown'LookupReg d hdInReg).trans hdRd, hd3⟩, ?_, ?_, ?_⟩
        · simp only [slot', Function.update_self, S.empty_spec.1, huEmpty, SecondaryStore.empty]
        · simp only [slot', Function.update_self, S.empty_spec.2.1, huEmpty,
            BucketMemory.contents, SecondaryStore.empty, Columns.Dictionary.contents]; rfl
        · simp only [slot', Function.update_self, S.empty_spec.2.2.1, huEmpty, SecondaryStore.empty]
      · have hne : v ≠ u := fun eq => huFresh (eq ▸ hold)
        simp only [Function.update_of_ne hne]
        obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmod, hpts, hhist⟩ := hb.pages v hold
        have hloc := hc'Stable none (.head v) hold
        change c'.nodes.address (.head v) = c.nodes.address (.head v) at hloc
        have hneR : addr v ≠ r := fun eq => hrNotRes (eq ▸ hrIn)
        refine ⟨Finset.mem_insert_of_mem hrIn,
          ⟨hRow, by rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some hRd), hRd], h3⟩,
          by simpa [slot', hneR] using hmod, by simpa [slot', hneR] using hpts,
          by simpa [slot', hneR] using hhist⟩
    · intro v1 v2 hv1 hv2 eq
      rw [hc'Live, Finset.mem_insert] at hv1 hv2
      rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1
        have hne2 : v2 ≠ u := fun e => huFresh (e ▸ h2)
        simp only [Function.update_self, Function.update_of_ne hne2] at eq
        exact (hrNotRes (eq ▸ (hb.pages v2 h2).1)).elim
      · cases h2
        have hne1 : v1 ≠ u := fun e => huFresh (e ▸ h1)
        simp only [Function.update_self, Function.update_of_ne hne1] at eq
        exact (hrNotRes (eq.symm ▸ (hb.pages v1 h1).1)).elim
      · have hne1 : v1 ≠ u := fun e => huFresh (e ▸ h1)
        have hne2 : v2 ≠ u := fun e => huFresh (e ▸ h2)
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2] at eq
        exact hb.pageInj v1 v2 h1 h2 eq
    · intro j hj
      have hjOld : Incidence.Ref.line j ∈ c.nodes.live := (Finset.mem_insert.mp hj).resolve_left (by simp)
      obtain ⟨lRow, lRd, l4, l5⟩ := hb.lines j hjOld
      have hloc := hc'Stable none (.line j) hjOld
      change c'.nodes.address (.line j) = c.nodes.address (.line j) at hloc
      exact ⟨lRow, by rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some lRd), lRd], l4, l5⟩
    · intro j1 j2 hj1 hj2 eq
      exact hb.pointInj j1 j2 ((Finset.mem_insert.mp hj1).resolve_left (by simp))
        ((Finset.mem_insert.mp hj2).resolve_left (by simp)) eq
    · intro j row rd hjNF fk a hf
      have hsub : owned.keys \ fleetKeys resSet slot ⊆ owned'.keys \ fleetKeys (insert r resSet) slot' := by
        intro x hx; rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hown'Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_right _ hx.1)))), ?_⟩
        rw [hflKeys', Finset.mem_union]; rintro (h1 | h2)
        · exact hownRDisOwn x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp hx.1)
        · exact hx.2 h2
      have hnotOwnR : j ∉ ownedR.keys := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_left _ hm)
      by_cases hjr : j = r
      · subst hjr
        have heq : row = rRowFinal := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
        subst heq
        fin_cases fk <;> simp [rRowFinal, rRowSec, rRowInit] at hf
        · exact .inl (hsub (hdirW a hf))
        · exact .inr ⟨r, Finset.mem_insert_self r _, by simp [slot', hf]⟩
        · exact .inr ⟨r, Finset.mem_insert_self r _, by simp [slot', hf]⟩
        · exact .inl (hsub (hpgArW a hf))
        · subst hf; left
          rw [Finset.mem_sdiff, hown'Keys, hflKeys', Finset.mem_union]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self loE _), fun h =>
            h.elim (fun h1 => haHdrNeLoE (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm)
              (fun h2 => hloENotOwn (hb.fleet.keys_sub h2))⟩
      · by_cases hjReg : j ∈ regRows.keys
        · have haIn := hregCl6 j hjReg row rd fk a hf
          left; rw [Finset.mem_sdiff, hown'Keys, hflKeys', Finset.mem_union]
          rcases Finset.mem_union.mp haIn with haR | haSelf
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_union_left _ haR)))),
              fun h => h.elim (fun h1 => hregDisOwnR a (Finmap.mem_keys.mp haR) (Finmap.mem_keys.mp h1))
                (fun h2 => hregDisOwn a (Finmap.mem_keys.mp haR) (Finmap.mem_keys.mp (hb.fleet.keys_sub h2)))⟩
          · rw [Finset.mem_singleton.mp haSelf]
            exact ⟨Finset.mem_insert_self r _, fun h =>
              h.elim (fun h1 => haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) hrNotFl⟩
        · by_cases hjHi : j = hiE
          · subst j
            have hlk : owned'.lookup hiE = some rowHiE := by
              simp only [owned', ownedPre, ownedBase3]
              rw [Finmap.lookup_insert_of_ne _ hhiENeR, Finmap.lookup_union_right (fun hm => hhiENotReg (Finmap.mem_keys.mpr hm)),
                Finmap.lookup_union_right (fun hm => hnotOwnR (Finmap.mem_keys.mpr hm)), Finmap.lookup_insert]
            have heq : row = rowHiE := Option.some.inj (rd.symm.trans hlk)
            subst row
            have htkA := hkeyHi3b.ptrs rowHiE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
            have haO : a ∈ owned.keys := by
              obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
              exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
            exact .inl (hsub (Finset.mem_sdiff.mpr ⟨haO, Finset.disjoint_left.mp htkDisFl htkA⟩))
          · by_cases hjLo : j = loE
            · subst j
              have hlk : owned'.lookup loE = some rowLoE := by
                simp only [owned', ownedPre, ownedBase3]
                rw [Finmap.lookup_insert_of_ne _ hloENeR, Finmap.lookup_union_right (fun hm => hloENotReg (Finmap.mem_keys.mpr hm)),
                  Finmap.lookup_union_right (fun hm => hnotOwnR (Finmap.mem_keys.mpr hm)),
                  Finmap.lookup_insert_of_ne _ hhiENeLoE.symm, Finmap.lookup_insert]
              have heq : row = rowLoE := Option.some.inj (rd.symm.trans hlk)
              subst row
              have htkA := hkeyLo2b.ptrs rowLoE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
              have haO : a ∈ owned.keys := by
                obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
                exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
              exact .inl (hsub (Finset.mem_sdiff.mpr ⟨haO, Finset.disjoint_left.mp htkDisFl htkA⟩))
            · have hjO : j ∈ owned.keys := by
                have hm : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
                rw [hown'Keys] at hm; simp [hjr, hjLo, hjHi, hnotOwnR, hjReg] at hm; exact hm
              rw [hown'LookupOld j hjO] at rd
              have hjNFOld : j ∉ fleetKeys resSet slot := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_right _ hm)
              rcases hb.closedNonFleet6 j row rd hjNFOld fk a hf with h1 | h2
              · exact .inl (hsub h1)
              · obtain ⟨s0, hs0, rfl⟩ := h2
                have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
                exact .inr ⟨s0, Finset.mem_insert_of_mem hs0, by simp [slot', hne]⟩
  -- `NodeAt12` for `u`
  have hloELk : owned'.lookup loE = some rowLoE := by
    simp only [owned', ownedPre, ownedBase3]
    rw [Finmap.lookup_insert_of_ne _ hloENeR,
      Finmap.lookup_union_right (fun hm => hloENotReg (Finmap.mem_keys.mpr hm)),
      Finmap.lookup_union_right (fun hm => haHdrNeLoE (Finset.mem_singleton.mp (hownRKeys ▸ Finmap.mem_keys.mpr hm)).symm),
      Finmap.lookup_insert_of_ne _ hhiENeLoE.symm, Finmap.lookup_insert]
  have hhiELk : owned'.lookup hiE = some rowHiE := by
    simp only [owned', ownedPre, ownedBase3]
    rw [Finmap.lookup_insert_of_ne _ hhiENeR,
      Finmap.lookup_union_right (fun hm => hhiENotReg (Finmap.mem_keys.mpr hm)),
      Finmap.lookup_union_right (fun hm => haHdrNeHiE (Finset.mem_singleton.mp (hownRKeys ▸ Finmap.mem_keys.mpr hm)).symm),
      Finmap.lookup_insert]
  have hnodeU : NodeAt12 c' (Function.update addr u r) (Function.update loExt u loE) (Function.update hiExt u hiE)
      tickets owned' u dirW pgArW arity lo hi := by
    have hInsLo : (s2a.heap.insert loE rowLoE).lookup loE = some rowLoE := Finmap.lookup_insert ..
    have hInsHi : (s3a.heap.insert hiE rowHiE).lookup hiE = some rowHiE := Finmap.lookup_insert ..
    refine ⟨⟨rRowFinal, by rw [Function.update_self]; exact Finmap.lookup_insert ..,
      by simp [rRowFinal, rRowSec, rRowInit], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, rRowSec, rRowInit], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, rRowSec, rRowInit], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, hc'HeadD], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, rRowSec, rRowInit]⟩,
      by rw [Function.update_self]; exact hkeyLo2b.mono (hloELk.trans hInsLo.symm),
      by rw [Function.update_self]; exact hkeyHi3b.mono (hhiELk.trans hInsHi.symm),
      by simp [hhiENeLoE.symm], by simp [hloENeR], by simp [hhiENeR]⟩
  -- `nonFleet`, `fleetCap`, `fleetCredit`
  have hnf' : nonFleet owned' (insert r resSet) slot' = nonFleet owned resSet slot + 7 := by
    unfold nonFleet
    have heq : owned'.keys \ fleetKeys (insert r resSet) slot' =
        insert r (insert loE (insert hiE (regRows.keys ∪ (owned.keys \ fleetKeys resSet slot)))) := by
      rw [hown'Keys, hflKeys']
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | rfl | hOR | hReg | hO, hnf⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact (hnf (.inl hOR)).elim
        · exact .inr (.inr (.inr (.inl hReg)))
        · exact .inr (.inr (.inr (.inr ⟨hO, fun h => hnf (.inr h)⟩)))
      · rintro (rfl | rfl | rfl | hReg | ⟨hO, hnf⟩)
        · exact ⟨.inl rfl, fun h => h.elim (fun h1 => haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) hrNotFl⟩
        · exact ⟨.inr (.inl rfl), fun h => h.elim (fun h1 => haHdrNeLoE (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) (fun h2 => hloENotOwn (hb.fleet.keys_sub h2))⟩
        · exact ⟨.inr (.inr (.inl rfl)), fun h => h.elim (fun h1 => haHdrNeHiE (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) (fun h2 => hhiENotOwn (hb.fleet.keys_sub h2))⟩
        · exact ⟨.inr (.inr (.inr (.inr (.inl hReg)))), fun h => h.elim (fun h1 => hregDisOwnR x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp h1)) (fun h2 => hregDisOwn x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp (hb.fleet.keys_sub h2)))⟩
        · exact ⟨.inr (.inr (.inr (.inr (.inr hO)))), fun h => h.elim (fun h1 => hownRDisOwn x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp hO)) hnf⟩
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_union_of_disjoint, hregKeys, List.toFinset_card_of_nodup hbuilt.distinct]
    · simp [Registry.Native.addresses, Registry.Native.lanes]; omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      exact hregDisOwn x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp h2).1)
    · intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact hhiENotReg h1
      · exact hhiENotOwn (Finset.mem_sdiff.mp h2).1
    · intro hm; rcases Finset.mem_insert.mp hm with h1 | hm2
      · exact hhiENeLoE h1.symm
      · rcases Finset.mem_union.mp hm2 with h2 | h3
        · exact hloENotReg h2
        · exact hloENotOwn (Finset.mem_sdiff.mp h3).1
    · intro hm; rcases Finset.mem_insert.mp hm with h1 | hm2
      · exact hloENeR h1.symm
      · rcases Finset.mem_insert.mp hm2 with h2 | hm3
        · exact hhiENeR h2.symm
        · rcases Finset.mem_union.mp hm3 with h3 | h4
          · exact hrNotReg (Finmap.mem_keys.mp h3)
          · exact hrNotOwn (Finset.mem_sdiff.mp h4).1
  have hcap' : fleetCap (insert r resSet) slot' = fleetCap resSet slot + S.spaceC := by
    unfold fleetCap
    rw [Finset.sum_insert hrNotRes]
    simp only [slot', Function.update_self, S.empty_spec.2.2.1, Nat.add_zero, Nat.mul_one]
    have hsame : ∑ s0 ∈ resSet, S.spaceC * (1 + S.history (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩ s0).state) =
        ∑ s0 ∈ resSet, S.spaceC * (1 + S.history (slot s0).state) :=
      Finset.sum_congr rfl fun s0 hs0 => by
        have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
        rw [Function.update_of_ne hne]
    rw [hsame]; omega
  have hcred' : fleetCredit (insert r resSet) slot' = fleetCredit resSet slot := by
    unfold fleetCredit
    rw [Finset.sum_insert hrNotRes]
    simp only [slot', Function.update_self, S.empty_spec.2.2.2, Nat.zero_add]
    exact Finset.sum_congr rfl fun s0 hs0 => by
      have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
      rw [Function.update_of_ne hne]
  have hcostCopyLo : (copyKeyFields S (nR S 0) (nR S 7) (nR S 17)).cost ≤ 22 := by simp [copyKeyFields, ops, Script.cost]
  have hcostCopyHi : (copyKeyFields S (nR S 1) (nR S 8) (nR S 17)).cost ≤ 22 := by simp [copyKeyFields, ops, Script.cost]
  have hcostInit : (allocDirInit S).cost ≤ 16 := by simp [allocDirInit, ops, Script.cost]
  have hcostPrepR : (allocDirPrepReg S).cost ≤ 6 := by simp [allocDirPrepReg, ops, Script.cost]
  have hcostFin : (allocDirFinish S).cost ≤ 4 := by simp [allocDirFinish, ops, Script.cost]
  have hs4SzEq : s4.heap.keys.card = s.size + 3 := hs4Sz
  have hs6SubSz : (Store.mk (s6.reg ∘ embRegN S) s6.heap).size = s.size + 4 := hs6Sz
  have hpeakDir : max (s.size + 1) (max (s1.size + 1) (max s2a.size (max (s2b.size + 1)
      (max s3a.size (max s3b.size (max (S.spaceC + s4.heap.keys.card) (max s5.size
      (max ((Store.mk (s6.reg ∘ embRegN S) s6.heap).size + 5) s7.size)))))))) ≤ s.size + S.spaceC + 9 := by
    simp only [max_le_iff]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, c', r, loE, hiE, aHdr, ownedR, regRows, owned', _,
    hfull.mono le_rfl hpeakDir,
    by omega, htHeapEq, hown'DisF, hrNotOwn, hloENotOwn, hhiENotOwn,
    hloENeR.symm, hhiENeR.symm, hhiENeLoE.symm,
    hownRKeys, hownRDisOwn, haHdrNeR, haHdrNeLoE, haHdrNeHiE,
    hregDisOwn, hregDisOwnR, fun hm => hrNotReg (Finmap.mem_keys.mp hm), hloENotReg, hhiENotReg,
    hc'Live, hc'Stable, hregCellsEq, hown'Keys, hown'LookupOld, hnodeU,
    ⟨rRowFinal, Finmap.lookup_insert .., by simp [rRowFinal, rRowSec, rRowInit]⟩,
    hbkt', hnf', hcap', hcred',
    Function.update_self ..,
    (Function.update_of_ne (nR_ne (by decide : (6 : Fin 20) ≠ 5)) ..).trans ((hs7_nR 6).trans hs3b_6),
    (Function.update_of_ne (nR_ne (by decide : (7 : Fin 20) ≠ 5)) ..).trans ((hs7_nR 7).trans hs3b_7),
    (Function.update_of_ne (nR_ne (by decide : (8 : Fin 20) ≠ 5)) ..).trans ((hs7_nR 8).trans hs3b_8),
    (fun k hk hk17 => by
      have hk5 : k ≠ 5 := fun eq => by subst eq; omega
      have hk6 : k ≠ 6 := fun eq => by subst eq; omega
      have hk7 : k ≠ 7 := fun eq => by subst eq; omega
      have hk8 : k ≠ 8 := fun eq => by subst eq; omega
      exact (Function.update_of_ne (nR_ne hk5) ..).trans ((hs7_nR k).trans (hs3b_nR k hk6 hk7 hk8 hk17))),
    hregCl6⟩

end DirNodeAlloc

/-! ### 4. Complete Leak-Free Hardware-`.release` Epoch Teardown (`polyNavClear`) -/

section NavClear
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Stage 1a: read node `r` (`nR 0`) fields (`next, pgArW, loExt, hiExt, head, aHdr`)
and load `embSec 0 := r`. -/
def clearNodeRead (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.read (nR S 0) 10 (nR S 1),
       .read (nR S 0) 4 (nR S 2),
       .read (nR S 0) 5 (nR S 3),
       .read (nR S 0) 6 (nR S 4),
       .read (nR S 0) 8 (nR S 5),
       .read (nR S 0) 1 (nR S 6),
       .assignment (.copy (nR S 0) (embSec S ⟨0, by have := S.hregs; omega⟩))]

/-- Stage 1b: copy `pgArW` (`nR 2`) to `embRep (sR 0)` for `sweepFromReg 0`. -/
def clearNodePrepPg (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  assign (.copy (nR S 2) (embRep S (sR 0)))

/-- Stage 1c: read the 3 lane pointers of `head u` (`nR 5`). -/
def clearNodeReadLanes (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.read (nR S 5) (Fin.castAdd 6 Registry.Native.Lane.actual.slot) (nR S 7),
       .read (nR S 5) (Fin.castAdd 6 Registry.Native.Lane.canonical.slot) (nR S 8),
       .read (nR S 5) (Fin.castAdd 6 Registry.Native.Lane.settled.slot) (nR S 9)]

/-- Release one directory node `u`: `S.clear` + free bridge header `aHdr` + `sweepFromReg 0`
on page arena `r[4]` + free `loExt, hiExt, 3 lanes, head, r` + advance `nR 0 := next`. -/
def clearNodeBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) ((clearNodeRead S).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program S.clear (embSec S))
  (.seq (nR S 17) (Barrier.freeReg (nR S 6))
  (.seq (nR S 17) ((clearNodePrepPg S).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program (sweepFromReg 0) (embRep S))
  (.seq (nR S 17) ((clearNodeReadLanes S).code (nR S 17))
  (.seq (nR S 17) (Barrier.freeReg (nR S 3))
  (.seq (nR S 17) (Barrier.freeReg (nR S 4))
  (.seq (nR S 17) (Barrier.freeReg (nR S 7))
  (.seq (nR S 17) (Barrier.freeReg (nR S 8))
  (.seq (nR S 17) (Barrier.freeReg (nR S 9))
  (.seq (nR S 17) (Barrier.freeReg (nR S 5))
  (.seq (nR S 17) (Barrier.freeReg (nR S 0))
  (.seq (nR S 17) ((assign (.copy (nR S 1) (nR S 0)) : Script (NavRegs S) 12).code (nR S 17))
    (setFlag S (nR S 0) (nR S 19) (nR S 10)))))))))))))))

/-- Stage 2a: read line descriptor `lPtr` (`nR 11`) fields (`next, loBnd, hiBnd, 3 lanes`). -/
def clearLineRead (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.read (nR S 11) 10 (nR S 1),
       .read (nR S 11) 6 (nR S 3),
       .read (nR S 11) 7 (nR S 4),
       .read (nR S 11) (Fin.castAdd 6 Registry.Native.Lane.actual.slot) (nR S 7),
       .read (nR S 11) (Fin.castAdd 6 Registry.Native.Lane.canonical.slot) (nR S 8),
       .read (nR S 11) (Fin.castAdd 6 Registry.Native.Lane.settled.slot) (nR S 9)]

/-- Release one line descriptor `i`: free `loBnd, hiBnd, 3 lanes, lPtr` + advance `nR 11 := next`. -/
def clearLineBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) ((clearLineRead S).code (nR S 17))
  (.seq (nR S 17) (Barrier.freeReg (nR S 3))
  (.seq (nR S 17) (Barrier.freeReg (nR S 4))
  (.seq (nR S 17) (Barrier.freeReg (nR S 7))
  (.seq (nR S 17) (Barrier.freeReg (nR S 8))
  (.seq (nR S 17) (Barrier.freeReg (nR S 9))
  (.seq (nR S 17) (Barrier.freeReg (nR S 11))
  (.seq (nR S 17) ((assign (.copy (nR S 1) (nR S 11)) : Script (NavRegs S) 12).code (nR S 17))
    (setFlag S (nR S 11) (nR S 19) (nR S 10)))))))))

/-- Complete leak-free hardware-`.release` epoch teardown (`polyNavClear S`):
- Inputs: `nR 0 = nodeArW`, `nR 11 = lineArW`, `nR 19 = .nil`.
- Releases EVERY row in `owned \ tickets` with zero allocations (`peak = s.size`),
  leaving `t.heap = tickets ∪ frame` literally and preserving `nR 12..16, 18, 19`. -/
def polyNavClear (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (setFlag S (nR S 0) (nR S 19) (nR S 10))
  (.seq (nR S 17) (.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (clearNodeBody S))
  (.seq (nR S 17) (setFlag S (nR S 11) (nR S 19) (nR S 10))
    (.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (clearLineBody S))))

/-- All keys owned by a single directory node `u` (directory header, extents, page,
registry head + 3 lanes, AND resident secondary `slot (addr u)`). -/
def nodeFullKeys {S : PhysSecondary hp X} (c : Registry.Native.Directory)
    (addr loExt hiExt : ℕ → ℕ) (pgSlot : ℕ → PageSlot) (slot : ℕ → Slot S) (u : ℕ) : Finset ℕ :=
  nodeOwnKeys addr loExt hiExt pgSlot u ∪
  {c.nodes.address (.head u), c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} ∪
  (slot (addr u)).owned.keys

/-- All keys owned by a single line `i` (bounds + registry line descriptor + 3 lanes). -/
def lineFullKeys (c : Registry.Native.Directory) (loBnd hiBnd : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  {loBnd i, hiBnd i} ∪
  {c.nodes.address (.line i), c.link .actual (.line i), c.link .canonical (.line i), c.link .settled (.line i)}

/-- Per-node clearance invariant along a suffix `us` of `nodeOrder`. -/
def NodeClearInv (S : PhysSecondary hp X) (c : Registry.Native.Directory)
    (addr loExt hiExt : ℕ → ℕ) (pgSlot : ℕ → PageSlot) (slot : ℕ → Slot S)
    (h : Rows 12) (us : List ℕ) : Prop :=
  us.Nodup ∧
  (∀ u ∈ us, ∀ v ∈ us, u ≠ v →
    Disjoint (nodeFullKeys c addr loExt hiExt pgSlot slot u) (nodeFullKeys c addr loExt hiExt pgSlot slot v)) ∧
  Arena.SpineAt (F := 10) 10 h (us.map addr) ∧
  (∀ u ∈ us,
    let r := addr u
    let pg := pgSlot u
    let sl := slot r
    (∃ rRow, h.lookup r = some rRow ∧ rRow 1 = .ptr sl.header ∧ rRow 2 = .ptr sl.header ∧
      rRow 4 = (if pg.rows = ∅ then .nil else pg.arenaW) ∧
      rRow 5 = .ptr (loExt u) ∧ rRow 6 = .ptr (hiExt u) ∧ rRow 8 = .ptr (c.nodes.address (.head u))) ∧
    S.At h r sl.header sl.state sl.owned ∧
    (∀ j row, sl.owned.lookup j = some row → h.lookup j = some row) ∧
    (pg.rows = ∅ ∨
      (pg.rows.keys = pg.arenaList.toFinset ∧ pg.arenaList.Nodup ∧
       Arena.SpineAt (F := 10) 10 pg.rows pg.arenaList ∧ pg.arenaW = Arena.front pg.arenaList .nil)) ∧
    (∀ j row, pg.rows.lookup j = some row → h.lookup j = some row) ∧
    (∃ hRow, h.lookup (c.nodes.address (.head u)) = some hRow ∧
      hRow (Fin.castAdd 6 Registry.Native.Lane.actual.slot) = .ptr (c.link .actual (.head u)) ∧
      hRow (Fin.castAdd 6 Registry.Native.Lane.canonical.slot) = .ptr (c.link .canonical (.head u)) ∧
      hRow (Fin.castAdd 6 Registry.Native.Lane.settled.slot) = .ptr (c.link .settled (.head u))) ∧
    loExt u ∈ h.keys ∧ hiExt u ∈ h.keys ∧
    c.link .actual (.head u) ∈ h.keys ∧ c.link .canonical (.head u) ∈ h.keys ∧
    c.link .settled (.head u) ∈ h.keys ∧
    -- Internal distinctness of the 7 singletons + page + secondary
    ({r, loExt u, hiExt u, c.nodes.address (.head u),
      c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ).card = 7 ∧
    Disjoint ({r, loExt u, hiExt u, c.nodes.address (.head u),
      c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ) pg.rows.keys ∧
    Disjoint ({r, loExt u, hiExt u, c.nodes.address (.head u),
      c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ) sl.owned.keys ∧
    Disjoint pg.rows.keys sl.owned.keys)

private theorem erase_from_drop {h : Rows 12} {A : Finset ℕ} {a : ℕ} :
    (dropKeys h A).erase a = dropKeys h (insert a A) := by
  apply Finmap.ext_lookup; intro x
  by_cases hx : x = a
  · subst hx; simp [dropKeys_lookup]
  · simp [Finmap.lookup_erase_ne hx, dropKeys_lookup, hx]

private theorem clearedRows_eq_dropKeys {h : Rows 12} {xs : List ℕ} :
    Arena.clearedRows h xs = dropKeys h xs.toFinset := by
  apply Finmap.ext_lookup; intro x
  by_cases hx : x ∈ xs
  · rw [clearedRows_lookup_mem h xs hx, dropKeys_lookup, ite_eq_left (List.mem_toFinset.mpr hx)]
  · rw [clearedRows_lookup_notMem h xs hx, dropKeys_lookup, ite_eq_right (fun hm => hx (List.mem_toFinset.mp hm))]

private theorem dropKeys_dropKeys (h : Rows 12) (A B : Finset ℕ) :
    dropKeys (dropKeys h A) B = dropKeys h (A ∪ B) := by
  apply Finmap.ext_lookup; intro x
  simp only [dropKeys_lookup, Finset.mem_union]
  by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]

private theorem clearNodeBody_runs (S : PhysSecondary hp X)
    {c addr loExt hiExt pgSlot slot}
    (u : ℕ) (nextW : Word) (s : Store (NavRegs S) 12)
    (hr10 : ∃ rRow, s.heap.lookup (addr u) = some rRow ∧ rRow 10 = nextW)
    (hinfo :
      let r := addr u
      let pg := pgSlot u
      let sl := slot r
      (∃ rRow, s.heap.lookup r = some rRow ∧ rRow 1 = .ptr sl.header ∧ rRow 2 = .ptr sl.header ∧
        rRow 4 = (if pg.rows = ∅ then .nil else pg.arenaW) ∧
        rRow 5 = .ptr (loExt u) ∧ rRow 6 = .ptr (hiExt u) ∧ rRow 8 = .ptr (c.nodes.address (.head u))) ∧
      S.At s.heap r sl.header sl.state sl.owned ∧
      (∀ j row, sl.owned.lookup j = some row → s.heap.lookup j = some row) ∧
      (pg.rows = ∅ ∨
        (pg.rows.keys = pg.arenaList.toFinset ∧ pg.arenaList.Nodup ∧
         Arena.SpineAt (F := 10) 10 pg.rows pg.arenaList ∧ pg.arenaW = Arena.front pg.arenaList .nil)) ∧
      (∀ j row, pg.rows.lookup j = some row → s.heap.lookup j = some row) ∧
      (∃ hRow, s.heap.lookup (c.nodes.address (.head u)) = some hRow ∧
        hRow (Fin.castAdd 6 Registry.Native.Lane.actual.slot) = .ptr (c.link .actual (.head u)) ∧
        hRow (Fin.castAdd 6 Registry.Native.Lane.canonical.slot) = .ptr (c.link .canonical (.head u)) ∧
        hRow (Fin.castAdd 6 Registry.Native.Lane.settled.slot) = .ptr (c.link .settled (.head u))) ∧
      loExt u ∈ s.heap.keys ∧ hiExt u ∈ s.heap.keys ∧
      c.link .actual (.head u) ∈ s.heap.keys ∧ c.link .canonical (.head u) ∈ s.heap.keys ∧
      c.link .settled (.head u) ∈ s.heap.keys ∧
      ({r, loExt u, hiExt u, c.nodes.address (.head u),
        c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ).card = 7 ∧
      Disjoint ({r, loExt u, hiExt u, c.nodes.address (.head u),
        c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ) pg.rows.keys ∧
      Disjoint ({r, loExt u, hiExt u, c.nodes.address (.head u),
        c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ) sl.owned.keys ∧
      Disjoint pg.rows.keys sl.owned.keys)
    (r0 : s.reg (nR S 0) = .ptr (addr u))
    (r19 : s.reg (nR S 19) = .nil) :
    ∃ s15 work,
      (clearNodeBody S).Runs s s15 work s.size ∧
      s15.heap = dropKeys s.heap (nodeFullKeys c addr loExt hiExt pgSlot slot u) ∧
      s15.size ≤ s.size ∧
      work + 2 ≤ (S.clearC + 25) * (nodeFullKeys c addr loExt hiExt pgSlot slot u).card ∧
      s15.reg (nR S 0) = nextW ∧
      s15.reg (nR S 10) = (if s15.reg (nR S 0) = .nil then .scalar 1 else .nil) ∧
      s15.reg (nR S 19) = .nil ∧
      (∀ k : Fin 20, 11 ≤ k.val → k ≠ 17 → s15.reg (nR S k) = s.reg (nR S k)) := by
    dsimp only at hinfo
    obtain ⟨⟨rRow, hrRd, hr1, hr2, hr4, hr5, hr6, hr8⟩, hatU, hflSub, hpgCase, hpgSub,
      ⟨hRow, hhRd, hl0, hl1, hl2⟩, hloLive, hhiLive, hL0Live, hL1Live, hL2Live,
      hcard7, hdis7Pg, hdis7Fl, hdisPgFl⟩ := hinfo
    obtain ⟨rRowSp, hrSpRd, hr10⟩ := hr10
    have hrRowEq : rRowSp = rRow := Option.some.inj (hrSpRd.symm.trans hrRd)
    subst hrRowEq
    let r := addr u
    let pg := pgSlot u
    let sl := slot r
    have hr0Ptr : s.reg (nR S 0) = .ptr r := r0
    -- Step 1: `clearNodeRead S`
    let pgW := if pg.rows = ∅ then Word.nil else pg.arenaW
    let s1 := ((((((s.put (nR S 1) nextW).put (nR S 2) pgW).put
      (nR S 3) (.ptr (loExt u))).put (nR S 4) (.ptr (hiExt u))).put
      (nR S 5) (.ptr (c.nodes.address (.head u)))).put
      (nR S 6) (.ptr sl.header)).put (embSec S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
    have hev1 : (clearNodeRead S).exec s = some s1 := by
      simp only [clearNodeRead, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        hr0Ptr, r, hrRd, hr10, hr4, hr5, hr6, hr8, hr1,
        Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 1)),
        Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 2)),
        Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 3)),
        Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 4)),
        Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 5)),
        Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 6)),
        Option.bind_some, Pure.pure, Bind.bind]
      rfl
    have step1 := ((clearNodeRead S).sound (nR S 17) hev1).1
    have hs1_nR : ∀ k : Fin 20, k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 5 → k ≠ 6 →
        s1.reg (nR S k) = s.reg (nR S k) := fun k h1 h2 h3 h4 h5 h6 => by
      simp [s1, Store.put, nR_ne_embSec S k _, nR_ne h6, nR_ne h5, nR_ne h4, nR_ne h3, nR_ne h2, nR_ne h1]
    -- Step 2: `S.clear` on `sl.owned ∪ dropKeys s.heap sl.owned.keys`
    obtain ⟨hsplitFl, hdisFlRem⟩ := split_union hflSub
    obtain ⟨t2Sub, ownEmpty, wClr, run2Sub, ht2SubH, hownEDisRem, hatEmpty, _, hwClr⟩ :=
      S.clear_runs ⟨s1.reg ∘ embSec S, s1.heap⟩ sl.owned (dropKeys s.heap sl.owned.keys)
        r sl.header sl.state hsplitFl hdisFlRem hatU (by simp [s1, Store.put])
    obtain ⟨s2, step2, hs2h, _, hs2Out⟩ := regMap_emb_runs S.clear (embSec S) s1 run2Sub
    have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s1.reg (nR S k) := fun k =>
      hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embSec S k j hj.symm)
    -- `ownEmpty.keys = {sl.header}`!
    have hownEKeys : ownEmpty.keys = {sl.header} := S.empty_keys hatEmpty
    have haHdrInS2 : sl.header ∈ s2.heap.keys := by
      rw [hs2h, ht2SubH, Finmap.keys_union, hownEKeys]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    -- Step 3: free `sl.header` (`nR 6`)
    have hs2_6 : s2.reg (nR S 6) = .ptr sl.header := (hs2_nR 6).trans (by simp [s1, Store.put, nR_ne_embSec S 6 _])
    let s3 : Store (NavRegs S) 12 := ⟨s2.reg, s2.heap.erase sl.header⟩
    have step3 : (Barrier.freeReg (nR S 6)).Runs s2 s3 1 s2.size := freeReg_runs_of_live s2 (nR S 6) hs2_6 haHdrInS2
    have hs3Heap : s3.heap = dropKeys s.heap sl.owned.keys := by
      change s2.heap.erase sl.header = _
      rw [hs2h, ht2SubH, erase_union_left (Finmap.mem_keys.mp (hownEKeys ▸ Finset.mem_singleton_self _)) hownEDisRem]
      have hEmp : ownEmpty.erase sl.header = ∅ := finmap_eq_empty_of_keys (by rw [Finmap.keys_erase, hownEKeys]; simp)
      rw [hEmp, Finmap.empty_union]
    -- Step 4: `clearNodePrepPg` + `sweepFromReg 0` on `pg.rows`!
    have hs3_2 : s3.reg (nR S 2) = pgW := (hs2_nR 2).trans (by
      simp [s1, Store.put, nR_ne_embSec S 2 _, nR_ne (by decide : (2 : Fin 20) ≠ 6),
        nR_ne (by decide : (2 : Fin 20) ≠ 5), nR_ne (by decide : (2 : Fin 20) ≠ 4),
        nR_ne (by decide : (2 : Fin 20) ≠ 3)])
    let s4 := s3.put (embRep S (sR 0)) pgW
    have hev4 : (clearNodePrepPg S).exec s3 = some s4 := by
      simp [clearNodePrepPg, assign, Script.exec, Atom.exec, Assignment.eval, hs3_2, s4]
    have step4 := ((clearNodePrepPg S).sound (nR S 17) hev4).1
    have hpgSubS3 : ∀ j row, pg.rows.lookup j = some row → s3.heap.lookup j = some row := by
      intro j row rd
      have hjNotFl : j ∉ sl.owned.keys := Finset.disjoint_left.mp hdisPgFl (Finmap.mem_of_lookup_eq_some rd)
      rw [hs3Heap, dropKeys_lookup, ite_eq_right hjNotFl]; exact hpgSub j row rd
    obtain ⟨hsplitPg, hdisPgRem⟩ := split_union hpgSubS3
    have hpgList : ∃ xs : List ℕ, pg.rows.keys = xs.toFinset ∧ xs.Nodup ∧
        Arena.SpineAt (F := 10) 10 pg.rows xs ∧ pgW = Arena.front xs .nil := by
      rcases hpgCase with hE | ⟨hk, hndP, hspP, hhdP⟩
      · exact ⟨[], by simp [pg, hE], List.nodup_nil, trivial, by simp [pgW, pg, hE, Arena.front]⟩
      · by_cases hE : pg.rows = ∅
        · exact ⟨[], by simp [hE], List.nodup_nil, trivial, by simp [pgW, hE, Arena.front]⟩
        · exact ⟨pg.arenaList, hk, hndP, hspP, by simp [pgW, pg, hE, hhdP]⟩
    obtain ⟨pgXs, hpgXsKeys, hpgXsNd, hpgXsSp, hpgXsFront⟩ := hpgList
    obtain ⟨t5Sub, run5Sub, ht5SubH, _, _⟩ :=
      sweepFromReg_runs 0 (a := pg.rows) (b := dropKeys s3.heap pg.rows.keys) (xs := pgXs)
        ⟨s4.reg ∘ embRep S, s4.heap⟩ hsplitPg hdisPgRem hpgXsKeys hpgXsNd hpgXsSp
        (by simp [s4, Store.put, hpgXsFront])
    obtain ⟨s5, step5, hs5h, _, hs5Out⟩ := regMap_emb_runs (sweepFromReg 0) (embRep S) s4 run5Sub
    have hs5_nR : ∀ k : Fin 20, s5.reg (nR S k) = s1.reg (nR S k) := fun k =>
      (hs5Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embRep S k j hj.symm)).trans
        ((Function.update_of_ne (nR_ne_embRep S k _) ..).trans (hs2_nR k))
    have hs5Heap : s5.heap = dropKeys s.heap (sl.owned.keys ∪ pg.rows.keys) := by
      rw [hs5h, ht5SubH, hs3Heap, dropKeys_dropKeys]
    -- All 7 singleton addresses are STILL live in `s5.heap` and pairwise distinct!
    let S7 : Finset ℕ := {r, loExt u, hiExt u, c.nodes.address (.head u),
      c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)}
    have h7LiveS5 : ∀ x ∈ S7, x ∉ sl.owned.keys ∪ pg.rows.keys := fun x hx hm =>
      (Finset.mem_union.mp hm).elim (Finset.disjoint_left.mp hdis7Fl hx) (Finset.disjoint_left.mp hdis7Pg hx)
    have h7LkS5 : ∀ x ∈ S7, s5.heap.lookup x = s.heap.lookup x := fun x hx => by
      rw [hs5Heap, dropKeys_lookup, ite_eq_right (h7LiveS5 x hx)]
    -- Pairwise distinctness of the 7 elements from `S7.card = 7`
    have h7Distinct :
        [r, loExt u, hiExt u, c.nodes.address (.head u),
          c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)].Nodup := by
      let L := [r, loExt u, hiExt u, c.nodes.address (.head u),
        c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)]
      have hto : L.toFinset = S7 := by ext x; simp [L, S7]
      have hlen : L.toFinset.card = L.length := by rw [hto, hcard7]; rfl
      exact nodup_of_toFinset_card hlen
    -- Step 6: `clearNodeReadLanes S`
    have hs5_5 : s5.reg (nR S 5) = .ptr (c.nodes.address (.head u)) :=
      (hs5_nR 5).trans (by simp [s1, Store.put, nR_ne_embSec S 5 _, nR_ne (by decide : (5 : Fin 20) ≠ 6)])
    have hhRdS5 : s5.heap.lookup (c.nodes.address (.head u)) = some hRow :=
      (h7LkS5 _ (by simp [S7])).trans hhRd
    let s6 := ((s5.put (nR S 7) (.ptr (c.link .actual (.head u)))).put
      (nR S 8) (.ptr (c.link .canonical (.head u)))).put (nR S 9) (.ptr (c.link .settled (.head u)))
    have hev6 : (clearNodeReadLanes S).exec s5 = some s6 := by
      simp only [clearNodeReadLanes, ops, Script.exec, Atom.exec, Store.put,
        hs5_5, hhRdS5, hl0, hl1, hl2,
        Function.update_of_ne (nR_ne (by decide : (5 : Fin 20) ≠ 7)),
        Function.update_of_ne (nR_ne (by decide : (5 : Fin 20) ≠ 8)),
        Option.bind_some, Pure.pure, Bind.bind]
      rfl
    have step6 := ((clearNodeReadLanes S).sound (nR S 17) hev6).1
    -- Steps 7..13: 7 `freeReg` calls (`nR 3, 4, 7, 8, 9, 5, 0`)!
    have hs6_nR : ∀ k : Fin 20, k ≠ 7 → k ≠ 8 → k ≠ 9 → s6.reg (nR S k) = s1.reg (nR S k) := fun k h7 h8 h9 => by
      simp [s6, Store.put, nR_ne h9, nR_ne h8, nR_ne h7, hs5_nR k]
    have hreg3 : s6.reg (nR S 3) = .ptr (loExt u) := (hs6_nR 3 (by decide) (by decide) (by decide)).trans (by
      simp [s1, Store.put, nR_ne_embSec S 3 _, nR_ne (by decide : (3 : Fin 20) ≠ 6),
        nR_ne (by decide : (3 : Fin 20) ≠ 5), nR_ne (by decide : (3 : Fin 20) ≠ 4)])
    have hreg4 : s6.reg (nR S 4) = .ptr (hiExt u) := (hs6_nR 4 (by decide) (by decide) (by decide)).trans (by
      simp [s1, Store.put, nR_ne_embSec S 4 _, nR_ne (by decide : (4 : Fin 20) ≠ 6),
        nR_ne (by decide : (4 : Fin 20) ≠ 5)])
    have hreg7 : s6.reg (nR S 7) = .ptr (c.link .actual (.head u)) := by
      simp [s6, Store.put, nR_ne (by decide : (7 : Fin 20) ≠ 9), nR_ne (by decide : (7 : Fin 20) ≠ 8)]
    have hreg8 : s6.reg (nR S 8) = .ptr (c.link .canonical (.head u)) := by
      simp [s6, Store.put, nR_ne (by decide : (8 : Fin 20) ≠ 9)]
    have hreg9 : s6.reg (nR S 9) = .ptr (c.link .settled (.head u)) := by simp [s6, Store.put]
    have hreg5 : s6.reg (nR S 5) = .ptr (c.nodes.address (.head u)) :=
      (hs6_nR 5 (by decide) (by decide) (by decide)).trans (by simp [s1, Store.put, nR_ne_embSec S 5 _, nR_ne (by decide : (5 : Fin 20) ≠ 6)])
    have hreg0 : s6.reg (nR S 0) = .ptr r :=
      (hs6_nR 0 (by decide) (by decide) (by decide)).trans ((hs1_nR 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr0Ptr)
    have hreg1 : s6.reg (nR S 1) = nextW := (hs6_nR 1 (by decide) (by decide) (by decide)).trans (by
      simp [s1, Store.put, nR_ne_embSec S 1 _, nR_ne (by decide : (1 : Fin 20) ≠ 6),
        nR_ne (by decide : (1 : Fin 20) ≠ 5), nR_ne (by decide : (1 : Fin 20) ≠ 4),
        nR_ne (by decide : (1 : Fin 20) ≠ 3), nR_ne (by decide : (1 : Fin 20) ≠ 2)])
    -- Extract distinctness from `h7Distinct`
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at h7Distinct
    obtain ⟨⟨hne_r_lo, hne_r_hi, hne_r_hd, hne_r_a, hne_r_c, hne_r_s⟩,
      ⟨hne_lo_hi, hne_lo_hd, hne_lo_a, hne_lo_c, hne_lo_s⟩,
      ⟨hne_hi_hd, hne_hi_a, hne_hi_c, hne_hi_s⟩,
      ⟨hne_hd_a, hne_hd_c, hne_hd_s⟩,
      ⟨hne_a_c, hne_a_s⟩, hne_c_s⟩ := h7Distinct
    have hliveS6 : ∀ x ∈ S7, x ∈ s.heap.keys → x ∈ s6.heap.keys := fun x hx hxs => by
      change x ∈ s5.heap.keys; rw [hs5Heap, dropKeys_keys, Finset.mem_sdiff]; exact ⟨hxs, h7LiveS5 x hx⟩
    have hlive_lo : loExt u ∈ s6.heap.keys := hliveS6 _ (by simp [S7]) hloLive
    let s7 : Store (NavRegs S) 12 := ⟨s6.reg, s6.heap.erase (loExt u)⟩
    have step7 := freeReg_runs_of_live s6 (nR S 3) hreg3 hlive_lo
    have hlive_hi : hiExt u ∈ s7.heap.keys := by
      rw [Finmap.keys_erase, Finset.mem_erase]; exact ⟨Ne.symm hne_lo_hi, hliveS6 _ (by simp [S7]) hhiLive⟩
    let s8 : Store (NavRegs S) 12 := ⟨s7.reg, s7.heap.erase (hiExt u)⟩
    have step8 := freeReg_runs_of_live s7 (nR S 4) hreg4 hlive_hi
    have hlive_a : c.link .actual (.head u) ∈ s8.heap.keys := by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]
      exact ⟨Ne.symm hne_hi_a, Ne.symm hne_lo_a, hliveS6 _ (by simp [S7]) hL0Live⟩
    let s9 : Store (NavRegs S) 12 := ⟨s8.reg, s8.heap.erase (c.link .actual (.head u))⟩
    have step9 := freeReg_runs_of_live s8 (nR S 7) hreg7 hlive_a
    have hlive_c : c.link .canonical (.head u) ∈ s9.heap.keys := by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]
      exact ⟨Ne.symm hne_a_c, Ne.symm hne_hi_c, Ne.symm hne_lo_c, hliveS6 _ (by simp [S7]) hL1Live⟩
    let s10 : Store (NavRegs S) 12 := ⟨s9.reg, s9.heap.erase (c.link .canonical (.head u))⟩
    have step10 := freeReg_runs_of_live s9 (nR S 8) hreg8 hlive_c
    have hlive_s : c.link .settled (.head u) ∈ s10.heap.keys := by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase,
        Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]
      exact ⟨Ne.symm hne_c_s, Ne.symm hne_a_s, Ne.symm hne_hi_s, Ne.symm hne_lo_s, hliveS6 _ (by simp [S7]) hL2Live⟩
    let s11 : Store (NavRegs S) 12 := ⟨s10.reg, s10.heap.erase (c.link .settled (.head u))⟩
    have step11 := freeReg_runs_of_live s10 (nR S 9) hreg9 hlive_s
    have hlive_hd : c.nodes.address (.head u) ∈ s11.heap.keys := by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase,
        Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase,
        Finmap.keys_erase, Finset.mem_erase]
      exact ⟨hne_hd_s, hne_hd_c, hne_hd_a, Ne.symm hne_hi_hd, Ne.symm hne_lo_hd,
        hliveS6 _ (by simp [S7]) (Finmap.mem_of_lookup_eq_some hhRd)⟩
    let s12 : Store (NavRegs S) 12 := ⟨s11.reg, s11.heap.erase (c.nodes.address (.head u))⟩
    have step12 := freeReg_runs_of_live s11 (nR S 5) hreg5 hlive_hd
    have hlive_r : r ∈ s12.heap.keys := by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase,
        Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase,
        Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]
      exact ⟨hne_r_hd, hne_r_s, hne_r_c, hne_r_a, hne_r_hi, hne_r_lo,
        hliveS6 _ (by simp [S7]) (Finmap.mem_of_lookup_eq_some hrRd)⟩
    let s13 : Store (NavRegs S) 12 := ⟨s12.reg, s12.heap.erase r⟩
    have step13 := freeReg_runs_of_live s12 (nR S 0) hreg0 hlive_r
    -- Step 14: copy `nR 1` → `nR 0` + Step 15: `setFlag`
    let s14 := s13.put (nR S 0) nextW
    have hev14 : (assign (.copy (nR S 1) (nR S 0)) : Script (NavRegs S) 12).exec s13 = some s14 := by
      simp [assign, Script.exec, Atom.exec, Assignment.eval, s13, s12, s11, s10, s9, s8, s7, hreg1, s14]
    have step14 := ((assign (.copy (nR S 1) (nR S 0)) : Script (NavRegs S) 12).sound (nR S 17) hev14).1
    have hs14_19 : s14.reg (nR S 19) = .nil :=
      (Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 0)) ..).trans
        ((hs6_nR 19 (by decide) (by decide) (by decide)).trans
          ((hs1_nR 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r19))
    have step15 := setFlag_runs S (nR S 0) (nR S 19) (nR S 10) s14 hs14_19
    let s15 := s14.put (nR S 10) (if s14.reg (nR S 0) = .nil then .scalar 1 else .nil)
    have hbody := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.seq_runs (nR S 17) step3
      (Routine.seq_runs (nR S 17) step4 (Routine.seq_runs (nR S 17) step5
      (Routine.seq_runs (nR S 17) step6 (Routine.seq_runs (nR S 17) step7
      (Routine.seq_runs (nR S 17) step8 (Routine.seq_runs (nR S 17) step9
      (Routine.seq_runs (nR S 17) step10 (Routine.seq_runs (nR S 17) step11
      (Routine.seq_runs (nR S 17) step12 (Routine.seq_runs (nR S 17) step13
      (Routine.seq_runs (nR S 17) step14 step15)))))))))))))
    -- Exact heap after `clearNodeBody`: `dropKeys s.heap (nodeFullKeys ... u)`!
    have hs15Heap : s15.heap = dropKeys s.heap (nodeFullKeys c addr loExt hiExt pgSlot slot u) := by
      change (((((((s5.heap.erase (loExt u)).erase (hiExt u)).erase (c.link .actual (.head u))).erase
        (c.link .canonical (.head u))).erase (c.link .settled (.head u))).erase
        (c.nodes.address (.head u))).erase r) = _
      rw [hs5Heap, erase_from_drop, erase_from_drop, erase_from_drop, erase_from_drop,
        erase_from_drop, erase_from_drop, erase_from_drop]
      congr 1; unfold nodeFullKeys nodeOwnKeys
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | hFl | hPg)
        · exact .inl (.inl (.inl (.inl rfl)))
        · exact .inl (.inr (.inl rfl))
        · exact .inl (.inr (.inr (.inr (.inr rfl))))
        · exact .inl (.inr (.inr (.inr (.inl rfl))))
        · exact .inl (.inr (.inr (.inl rfl)))
        · exact .inl (.inl (.inl (.inr (.inr rfl))))
        · exact .inl (.inl (.inl (.inr (.inl rfl))))
        · exact .inr hFl
        · exact .inl (.inl (.inr hPg))
      · rintro ((((rfl | rfl | rfl) | hPg) | (rfl | rfl | rfl | rfl)) | hFl)
        · exact .inl rfl
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hPg)))))))
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hFl)))))))
    -- Monotonicity of sizes (every step only erases!)
    have hszDrop : ∀ A : Finset ℕ, (dropKeys s.heap A).keys.card ≤ s.size := fun A => by
      rw [dropKeys_keys]; exact Finset.card_le_card Finset.sdiff_subset
    have hs2Sz : s2.size ≤ s.size := by
      change s2.heap.keys.card ≤ s.heap.keys.card
      rw [hs2h, ht2SubH, rows_union_card hownEDisRem, hownEKeys, Finset.card_singleton]
      have hcardFl : 1 ≤ sl.owned.keys.card := by
        have := (S.header_mem hatU).1; exact Finset.card_pos.mpr ⟨sl.header, this⟩
      have hsp := split_card hflSub
      change sl.owned.keys.card + (dropKeys s.heap sl.owned.keys).keys.card = s.heap.keys.card at hsp
      change 1 + (dropKeys s.heap sl.owned.keys).keys.card ≤ s.heap.keys.card
      omega
    have hs3Sz : s3.size ≤ s.size := by rw [Store.size, hs3Heap]; exact hszDrop _
    have hs5Sz : s5.size ≤ s.size := by rw [Store.size, hs5Heap]; exact hszDrop _
    have hs6Sz : s6.size ≤ s.size := hs5Sz
    have hs7Sz : s7.size ≤ s.size := (size_erase_le s6 _).trans hs6Sz
    have hs8Sz : s8.size ≤ s.size := (size_erase_le s7 _).trans hs7Sz
    have hs9Sz : s9.size ≤ s.size := (size_erase_le s8 _).trans hs8Sz
    have hs10Sz : s10.size ≤ s.size := (size_erase_le s9 _).trans hs9Sz
    have hs11Sz : s11.size ≤ s.size := (size_erase_le s10 _).trans hs10Sz
    have hs12Sz : s12.size ≤ s.size := (size_erase_le s11 _).trans hs11Sz
    have hs13Sz : s13.size ≤ s.size := (size_erase_le s12 _).trans hs12Sz
    have hs14Sz : s14.size ≤ s.size := hs13Sz
    have hs15Sz : s15.size ≤ s.size := hs14Sz
    have hs1SubSz : (Store.mk (s1.reg ∘ embSec S) s1.heap).size ≤ s.size := le_rfl
    have hs4SubSz : (Store.mk (s4.reg ∘ embRep S) s4.heap).size ≤ s.size := hs3Sz
    have hs15_0 : s15.reg (nR S 0) = nextW :=
      (Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 10)) ..).trans (Function.update_self ..)
    have hs15_10 : s15.reg (nR S 10) = if s15.reg (nR S 0) = .nil then .scalar 1 else .nil := by
      simp only [s15, Store.put, Function.update_self, Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 10))]
    have hs15_19 : s15.reg (nR S 19) = .nil :=
      (Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 10)) ..).trans hs14_19
    have hnodeUCard : (nodeFullKeys c addr loExt hiExt pgSlot slot u).card =
        7 + pg.rows.keys.card + sl.owned.keys.card := by
      have heqU : nodeFullKeys c addr loExt hiExt pgSlot slot u = S7 ∪ pg.rows.keys ∪ sl.owned.keys := by
        unfold nodeFullKeys nodeOwnKeys
        ext x; simp only [S7, r, pg, sl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((((rfl | rfl | rfl) | hPg) | (rfl | rfl | rfl | rfl)) | hFl)
          · exact .inl (.inl (.inl rfl))
          · exact .inl (.inl (.inr (.inl rfl)))
          · exact .inl (.inl (.inr (.inr (.inl rfl))))
          · exact .inl (.inr hPg)
          · exact .inl (.inl (.inr (.inr (.inr (.inl rfl)))))
          · exact .inl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
          · exact .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
          · exact .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
          · exact .inr hFl
        · rintro (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hPg) | hFl)
          · exact .inl (.inl (.inl (.inl rfl)))
          · exact .inl (.inl (.inl (.inr (.inl rfl))))
          · exact .inl (.inl (.inl (.inr (.inr rfl))))
          · exact .inl (.inr (.inl rfl))
          · exact .inl (.inr (.inr (.inl rfl)))
          · exact .inl (.inr (.inr (.inr (.inl rfl))))
          · exact .inl (.inr (.inr (.inr (.inr rfl))))
          · exact .inl (.inl (.inr hPg))
          · exact .inr hFl
      rw [heqU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis7Fl, hdisPgFl⟩),
        Finset.card_union_of_disjoint hdis7Pg, hcard7]
    have hpgLen : pgXs.length = pg.rows.keys.card := by
      rw [hpgXsKeys, List.toFinset_card_of_nodup hpgXsNd]
    have hcostR : (clearNodeRead S).cost ≤ 14 := by simp [clearNodeRead, ops, Script.cost]
    have hcostPg : (clearNodePrepPg S).cost ≤ 2 := by simp [clearNodePrepPg, assign, Script.cost]
    have hcostRL : (clearNodeReadLanes S).cost ≤ 6 := by simp [clearNodeReadLanes, ops, Script.cost]
    have hcostCp : (assign (.copy (nR S 1) (nR S 0)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
    have hbodyBound :
        (clearNodeRead S).cost + 1 + (wClr + 1 + (1 + 1 + ((clearNodePrepPg S).cost + 1 +
          (4 * pgXs.length + 10 + 1 + ((clearNodeReadLanes S).cost + 1 +
          (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 +
          ((assign (.copy (nR S 1) (nR S 0)) : Script (NavRegs S) 12).cost + 1 + 3))))))))))))) + 2 ≤
        (S.clearC + 25) * (7 + pg.rows.keys.card + sl.owned.keys.card) := by
      have h1 : S.clearC * (1 + sl.owned.keys.card) ≤ S.clearC * (7 + pg.rows.keys.card + sl.owned.keys.card) :=
        Nat.mul_le_mul_left S.clearC (by omega)
      have h2 : 25 * (7 + pg.rows.keys.card + sl.owned.keys.card) =
          175 + 25 * pg.rows.keys.card + 25 * sl.owned.keys.card := by omega
      rw [Nat.add_mul, hpgLen]
      omega
    have hbodyPeak : max s.size (max (Store.mk (s1.reg ∘ embSec S) s1.heap).size
        (max s2.size (max s3.size (max (Store.mk (s4.reg ∘ embRep S) s4.heap).size
        (max s5.size (max s6.size (max s7.size (max s8.size (max s9.size
        (max s10.size (max s11.size (max s12.size (max s13.size s14.size))))))))))))) ≤ s.size := by
      simp only [max_le_iff]
      exact ⟨le_rfl, hs1SubSz, hs2Sz, hs3Sz, hs4SubSz, hs5Sz, hs6Sz, hs7Sz, hs8Sz, hs9Sz, hs10Sz, hs11Sz, hs12Sz, hs13Sz, hs14Sz⟩
    refine ⟨s15, _, hbody.mono le_rfl hbodyPeak, hs15Heap, hs15Sz, by rw [hnodeUCard]; exact hbodyBound,
      hs15_0, hs15_10, hs15_19, fun k hk11 hk17 => by
        have hk0 : k ≠ 0 := fun eq => by subst eq; omega
        have hk1 : k ≠ 1 := fun eq => by subst eq; omega
        have hk2 : k ≠ 2 := fun eq => by subst eq; omega
        have hk3 : k ≠ 3 := fun eq => by subst eq; omega
        have hk4 : k ≠ 4 := fun eq => by subst eq; omega
        have hk5 : k ≠ 5 := fun eq => by subst eq; omega
        have hk6 : k ≠ 6 := fun eq => by subst eq; omega
        have hk7 : k ≠ 7 := fun eq => by subst eq; omega
        have hk8 : k ≠ 8 := fun eq => by subst eq; omega
        have hk9 : k ≠ 9 := fun eq => by subst eq; omega
        have hk10 : k ≠ 10 := fun eq => by subst eq; omega
        exact (Function.update_of_ne (nR_ne hk10) ..).trans
          ((Function.update_of_ne (nR_ne hk0) ..).trans
            ((hs6_nR k hk7 hk8 hk9).trans (hs1_nR k hk1 hk2 hk3 hk4 hk5 hk6)))⟩

private theorem clearNodesLoop_runs (S : PhysSecondary hp X)
    {c addr loExt hiExt pgSlot slot}
    (us : List ℕ) (s : Store (NavRegs S) 12)
    (hinv : NodeClearInv S c addr loExt hiExt pgSlot slot s.heap us)
    (r0 : s.reg (nR S 0) = Arena.front (us.map addr) .nil)
    (r10 : s.reg (nR S 10) = if s.reg (nR S 0) = .nil then .scalar 1 else .nil)
    (r19 : s.reg (nR S 19) = .nil) :
    let delKeys := us.toFinset.biUnion (nodeFullKeys c addr loExt hiExt pgSlot slot)
    ∃ t work,
      (Routine.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (clearNodeBody S)).Runs s t work s.size ∧
      t.heap = dropKeys s.heap delKeys ∧
      work ≤ (S.clearC + 25) * delKeys.card + 2 ∧
      (∀ k : Fin 20, 11 ≤ k.val → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) := by
  induction us generalizing s with
  | nil =>
    have hr0Nil : s.reg (nR S 0) = .nil := r0
    have hr10 : s.reg (nR S 10) = .scalar 1 := by rw [r10, ite_eq_left hr0Nil]
    have hstop : (Comparison.equal (nR S 10) (nR S 19)).target s = some false := by
      simp [Comparison.target, hr10, r19]
    refine ⟨s, 1, Routine.while_done hstop, ?_, by omega, fun _ _ _ => rfl⟩
    apply Finmap.ext_lookup; intro x; simp [dropKeys_lookup]
  | cons u us' ih =>
    obtain ⟨hnd, hdisjU, ⟨hspHead, hspTail⟩, hper⟩ := hinv
    obtain ⟨huNotIn, hnd'⟩ := List.nodup_cons.mp hnd
    have hr0Ptr : s.reg (nR S 0) = .ptr (addr u) := r0
    have hr10Nil : s.reg (nR S 10) = .nil := by rw [r10, hr0Ptr]; simp
    have hgo : (Comparison.equal (nR S 10) (nR S 19)).target s = some true := by
      simp [Comparison.target, hr10Nil, r19]
    obtain ⟨s15, wBody, hbody, hs15Heap, hs15Sz, hwBody, hs15_0, hs15_10, hs15_19, hs15Keep⟩ :=
      clearNodeBody_runs S u (Arena.front (us'.map addr) .nil) s hspHead (hper u (.head _)) hr0Ptr r19
    have hkeepOther : ∀ v ∈ us', ∀ x ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v,
        s15.heap.lookup x = s.heap.lookup x := fun v hv x hx => by
      have hne : u ≠ v := fun eq => huNotIn (eq ▸ hv)
      have hnotU : x ∉ nodeFullKeys c addr loExt hiExt pgSlot slot u :=
        Finset.disjoint_right.mp (hdisjU u (.head _) v (.tail _ hv) hne) hx
      rw [hs15Heap, dropKeys_lookup, ite_eq_right hnotU]
    have hinv' : NodeClearInv S c addr loExt hiExt pgSlot slot s15.heap us' := by
      refine ⟨hnd', fun v1 hv1 v2 hv2 hne => hdisjU v1 (.tail _ hv1) v2 (.tail _ hv2) hne, ?_, ?_⟩
      · have aux : ∀ ys : List ℕ, (∀ v ∈ ys, v ∈ us') →
            Arena.SpineAt (F := 10) 10 s.heap (ys.map addr) →
            Arena.SpineAt (F := 10) 10 s15.heap (ys.map addr) := by
          intro ys
          induction ys with
          | nil => intro _ _; trivial
          | cons v ys' ihy =>
            intro hsub ⟨⟨row, rd, h10⟩, tail⟩
            have hvIn : addr v ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by
              simp [nodeFullKeys, nodeOwnKeys]
            exact ⟨⟨row, (hkeepOther v (hsub v (.head _)) _ hvIn).trans rd, h10⟩,
              ihy (fun w hw => hsub w (.tail _ hw)) tail⟩
        exact aux us' (fun _ h => h) hspTail
      · intro v hv
        have hkeepV := hkeepOther v hv
        have hmemV_r : addr v ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by simp [nodeFullKeys, nodeOwnKeys]
        have hmemV_lo : loExt v ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by simp [nodeFullKeys, nodeOwnKeys]
        have hmemV_hi : hiExt v ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by simp [nodeFullKeys, nodeOwnKeys]
        have hmemV_hd : c.nodes.address (.head v) ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by simp [nodeFullKeys]
        have hmemV_a : c.link .actual (.head v) ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by simp [nodeFullKeys]
        have hmemV_c : c.link .canonical (.head v) ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by simp [nodeFullKeys]
        have hmemV_s : c.link .settled (.head v) ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := by simp [nodeFullKeys]
        have hmemV_pg : ∀ j ∈ (pgSlot v).rows.keys, j ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := fun j hj => by
          unfold nodeFullKeys nodeOwnKeys; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
        have hmemV_fl : ∀ j ∈ (slot (addr v)).owned.keys, j ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v := fun j hj =>
          Finset.mem_union_right _ hj
        obtain ⟨⟨vRow, vRd, v1, v2, v4, v5, v6, v8⟩, vAt, vFlSub, vPgCase, vPgSub,
          ⟨vhRow, vhRd, vl0, vl1, vl2⟩, vloL, vhiL, vL0, vL1, vL2, vc7, vd7p, vd7f, vdpf⟩ :=
          hper v (.tail _ hv)
        have hlive15 : ∀ x ∈ nodeFullKeys c addr loExt hiExt pgSlot slot v, x ∈ s.heap.keys → x ∈ s15.heap.keys :=
          fun x hx hxs => by
            obtain ⟨rw0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hxs)
            exact Finmap.mem_of_lookup_eq_some ((hkeepV x hx).trans rd0)
        refine ⟨⟨vRow, (hkeepV _ hmemV_r).trans vRd, v1, v2, v4, v5, v6, v8⟩,
          S.at_congr vAt ⟨vRow, (hkeepV _ hmemV_r).trans vRd, v1, v2⟩ (fun _ _ => rfl)
            (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩),
          fun j row rd => (hkeepV j (hmemV_fl j (Finmap.mem_of_lookup_eq_some rd))).trans (vFlSub j row rd),
          vPgCase,
          fun j row rd => (hkeepV j (hmemV_pg j (Finmap.mem_of_lookup_eq_some rd))).trans (vPgSub j row rd),
          ⟨vhRow, (hkeepV _ hmemV_hd).trans vhRd, vl0, vl1, vl2⟩,
          hlive15 _ hmemV_lo vloL, hlive15 _ hmemV_hi vhiL,
          hlive15 _ hmemV_a vL0, hlive15 _ hmemV_c vL1, hlive15 _ hmemV_s vL2,
          vc7, vd7p, vd7f, vdpf⟩
    obtain ⟨t, wRest, runRest, hth, hwRest, htKeep⟩ := ih s15 hinv' hs15_0 hs15_10 hs15_19
    have htot := Routine.while_step hgo hbody runRest
    have hdisjHead : Disjoint (nodeFullKeys c addr loExt hiExt pgSlot slot u)
        (us'.toFinset.biUnion (nodeFullKeys c addr loExt hiExt pgSlot slot)) := by
      rw [Finset.disjoint_right]; intro x hx
      obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_right.mp (hdisjU u (.head _) v (.tail _ (List.mem_toFinset.mp hv))
        (fun eq => huNotIn (eq ▸ List.mem_toFinset.mp hv))) hxv
    have hdelEq : (u :: us').toFinset.biUnion (nodeFullKeys c addr loExt hiExt pgSlot slot) =
        nodeFullKeys c addr loExt hiExt pgSlot slot u ∪
        us'.toFinset.biUnion (nodeFullKeys c addr loExt hiExt pgSlot slot) := by
      rw [List.toFinset_cons, Finset.biUnion_insert]
    have hcardDel : ((u :: us').toFinset.biUnion (nodeFullKeys c addr loExt hiExt pgSlot slot)).card =
        (nodeFullKeys c addr loExt hiExt pgSlot slot u).card +
        (us'.toFinset.biUnion (nodeFullKeys c addr loExt hiExt pgSlot slot)).card := by
      rw [hdelEq, Finset.card_union_of_disjoint hdisjHead]
    refine ⟨t, _, htot.mono le_rfl (max_le (max_le le_rfl le_rfl) (max_le hs15Sz hs15Sz)),
      by rw [hth, hs15Heap, dropKeys_dropKeys, hdelEq],
      by rw [hcardDel, Nat.mul_add]; omega,
      fun k hk11 hk17 => (htKeep k hk11 hk17).trans (hs15Keep k hk11 hk17)⟩

/-- Per-line clearance invariant along a suffix `is` of `lineOrder`. -/
def LineClearInv (c : Registry.Native.Directory) (loBnd hiBnd : ℕ → ℕ)
    (h : Rows 12) (is : List ℕ) : Prop :=
  is.Nodup ∧
  (∀ i ∈ is, ∀ j ∈ is, i ≠ j → Disjoint (lineFullKeys c loBnd hiBnd i) (lineFullKeys c loBnd hiBnd j)) ∧
  Arena.SpineAt (F := 10) 10 h (is.map (fun i => c.nodes.address (.line i))) ∧
  (∀ i ∈ is,
    (∃ lRow, h.lookup (c.nodes.address (.line i)) = some lRow ∧
      lRow 6 = .ptr (loBnd i) ∧ lRow 7 = .ptr (hiBnd i) ∧
      lRow (Fin.castAdd 6 Registry.Native.Lane.actual.slot) = .ptr (c.link .actual (.line i)) ∧
      lRow (Fin.castAdd 6 Registry.Native.Lane.canonical.slot) = .ptr (c.link .canonical (.line i)) ∧
      lRow (Fin.castAdd 6 Registry.Native.Lane.settled.slot) = .ptr (c.link .settled (.line i))) ∧
    loBnd i ∈ h.keys ∧ hiBnd i ∈ h.keys ∧
    c.link .actual (.line i) ∈ h.keys ∧ c.link .canonical (.line i) ∈ h.keys ∧
    c.link .settled (.line i) ∈ h.keys ∧
    (lineFullKeys c loBnd hiBnd i).card = 6)

private theorem clearLinesLoop_runs (S : PhysSecondary hp X)
    {c loBnd hiBnd}
    (is : List ℕ) (s : Store (NavRegs S) 12)
    (hinv : LineClearInv c loBnd hiBnd s.heap is)
    (r11 : s.reg (nR S 11) = Arena.front (is.map (fun i => c.nodes.address (.line i))) .nil)
    (r10 : s.reg (nR S 10) = if s.reg (nR S 11) = .nil then .scalar 1 else .nil)
    (r19 : s.reg (nR S 19) = .nil) :
    let delKeys := is.toFinset.biUnion (lineFullKeys c loBnd hiBnd)
    ∃ t work,
      (Routine.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (clearLineBody S)).Runs s t work s.size ∧
      t.heap = dropKeys s.heap delKeys ∧
      work ≤ 10 * delKeys.card + 2 ∧
      (∀ k : Fin 20, 12 ≤ k.val → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) := by
  induction is generalizing s with
  | nil =>
    have hr11Nil : s.reg (nR S 11) = .nil := r11
    have hr10 : s.reg (nR S 10) = .scalar 1 := by rw [r10, ite_eq_left hr11Nil]
    have hstop : (Comparison.equal (nR S 10) (nR S 19)).target s = some false := by
      simp [Comparison.target, hr10, r19]
    refine ⟨s, 1, Routine.while_done hstop, ?_, by omega, fun _ _ _ => rfl⟩
    apply Finmap.ext_lookup; intro x; simp [dropKeys_lookup]
  | cons i is' ih =>
    obtain ⟨hnd, hdisjI, hsp, hper⟩ := hinv
    obtain ⟨hiNotIn, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨⟨lRow, hlRd, hl6, hl7, hlA, hlC, hlS⟩, hloL, hhiL, hAL, hCL, hSL, hcard6⟩ := hper i (.head _)
    obtain ⟨⟨lRowSp, hlSpRd, hl10⟩, hspTail⟩ := hsp
    have hlRowEq : lRowSp = lRow := Option.some.inj (hlSpRd.symm.trans hlRd)
    subst hlRowEq
    let lPtr := c.nodes.address (.line i)
    let nextW := Arena.front (is'.map (fun j => c.nodes.address (.line j))) .nil
    have hr11Ptr : s.reg (nR S 11) = .ptr lPtr := r11
    have hr10Nil : s.reg (nR S 10) = .nil := by rw [r10, hr11Ptr]; simp
    have hgo : (Comparison.equal (nR S 10) (nR S 19)).target s = some true := by
      simp [Comparison.target, hr10Nil, r19]
    -- Step 1: `clearLineRead S`
    let s1 := (((((s.put (nR S 1) nextW).put (nR S 3) (.ptr (loBnd i))).put
      (nR S 4) (.ptr (hiBnd i))).put (nR S 7) (.ptr (c.link .actual (.line i)))).put
      (nR S 8) (.ptr (c.link .canonical (.line i)))).put (nR S 9) (.ptr (c.link .settled (.line i)))
    have hev1 : (clearLineRead S).exec s = some s1 := by
      simp only [clearLineRead, ops, Script.exec, Atom.exec, Store.put,
        hr11Ptr, lPtr, hlRd, hl10, hl6, hl7, hlA, hlC, hlS,
        Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 1)),
        Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 3)),
        Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 4)),
        Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 7)),
        Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 8)),
        Option.bind_some, Pure.pure, Bind.bind]
      rfl
    have step1 := ((clearLineRead S).sound (nR S 17) hev1).1
    have hs1_nR : ∀ k : Fin 20, k ≠ 1 → k ≠ 3 → k ≠ 4 → k ≠ 7 → k ≠ 8 → k ≠ 9 →
        s1.reg (nR S k) = s.reg (nR S k) := fun k h1 h3 h4 h7 h8 h9 => by
      simp [s1, Store.put, nR_ne h9, nR_ne h8, nR_ne h7, nR_ne h4, nR_ne h3, nR_ne h1]
    -- Distinctness of the 6 elements from `hcard6`
    have h6Distinct :
        [lPtr, loBnd i, hiBnd i, c.link .actual (.line i), c.link .canonical (.line i),
          c.link .settled (.line i)].Nodup := by
      let L := [lPtr, loBnd i, hiBnd i, c.link .actual (.line i), c.link .canonical (.line i),
        c.link .settled (.line i)]
      have hto : L.toFinset = lineFullKeys c loBnd hiBnd i := by
        unfold lineFullKeys; ext x; simp only [L, lPtr, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact .inr (.inl rfl)
          · exact .inl (.inl rfl)
          · exact .inl (.inr rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr rfl)))
        · rintro ((rfl | rfl) | (rfl | rfl | rfl | rfl))
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inl rfl
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr rfl))))
      have hlen : L.toFinset.card = L.length := by rw [hto, hcard6]; rfl
      exact nodup_of_toFinset_card hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at h6Distinct
    obtain ⟨⟨hne_l_lo, hne_l_hi, hne_l_a, hne_l_c, hne_l_s⟩,
      ⟨hne_lo_hi, hne_lo_a, hne_lo_c, hne_lo_s⟩,
      ⟨hne_hi_a, hne_hi_c, hne_hi_s⟩,
      ⟨hne_a_c, hne_a_s⟩, hne_c_s⟩ := h6Distinct
    -- 6 `freeReg` steps
    have hr3 : s1.reg (nR S 3) = .ptr (loBnd i) := by
      simp [s1, Store.put, nR_ne (by decide : (3 : Fin 20) ≠ 9), nR_ne (by decide : (3 : Fin 20) ≠ 8),
        nR_ne (by decide : (3 : Fin 20) ≠ 7), nR_ne (by decide : (3 : Fin 20) ≠ 4)]
    have hr4 : s1.reg (nR S 4) = .ptr (hiBnd i) := by
      simp [s1, Store.put, nR_ne (by decide : (4 : Fin 20) ≠ 9), nR_ne (by decide : (4 : Fin 20) ≠ 8),
        nR_ne (by decide : (4 : Fin 20) ≠ 7)]
    have hr7 : s1.reg (nR S 7) = .ptr (c.link .actual (.line i)) := by
      simp [s1, Store.put, nR_ne (by decide : (7 : Fin 20) ≠ 9), nR_ne (by decide : (7 : Fin 20) ≠ 8)]
    have hr8 : s1.reg (nR S 8) = .ptr (c.link .canonical (.line i)) := by
      simp [s1, Store.put, nR_ne (by decide : (8 : Fin 20) ≠ 9)]
    have hr9 : s1.reg (nR S 9) = .ptr (c.link .settled (.line i)) := by simp [s1, Store.put]
    have hr11' : s1.reg (nR S 11) = .ptr lPtr := (hs1_nR 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr11Ptr
    have hr1' : s1.reg (nR S 1) = nextW := by
      simp [s1, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 9), nR_ne (by decide : (1 : Fin 20) ≠ 8),
        nR_ne (by decide : (1 : Fin 20) ≠ 7), nR_ne (by decide : (1 : Fin 20) ≠ 4), nR_ne (by decide : (1 : Fin 20) ≠ 3)]
    let s2 : Store (NavRegs S) 12 := ⟨s1.reg, s1.heap.erase (loBnd i)⟩
    have step2 := freeReg_runs_of_live s1 (nR S 3) hr3 hloL
    let s3 : Store (NavRegs S) 12 := ⟨s2.reg, s2.heap.erase (hiBnd i)⟩
    have step3 := freeReg_runs_of_live s2 (nR S 4) hr4 (by rw [Finmap.keys_erase, Finset.mem_erase]; exact ⟨Ne.symm hne_lo_hi, hhiL⟩)
    let s4 : Store (NavRegs S) 12 := ⟨s3.reg, s3.heap.erase (c.link .actual (.line i))⟩
    have step4 := freeReg_runs_of_live s3 (nR S 7) hr7 (by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]; exact ⟨Ne.symm hne_hi_a, Ne.symm hne_lo_a, hAL⟩)
    let s5 : Store (NavRegs S) 12 := ⟨s4.reg, s4.heap.erase (c.link .canonical (.line i))⟩
    have step5 := freeReg_runs_of_live s4 (nR S 8) hr8 (by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]
      exact ⟨Ne.symm hne_a_c, Ne.symm hne_hi_c, Ne.symm hne_lo_c, hCL⟩)
    let s6 : Store (NavRegs S) 12 := ⟨s5.reg, s5.heap.erase (c.link .settled (.line i))⟩
    have step6 := freeReg_runs_of_live s5 (nR S 9) hr9 (by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]
      exact ⟨Ne.symm hne_c_s, Ne.symm hne_a_s, Ne.symm hne_hi_s, Ne.symm hne_lo_s, hSL⟩)
    let s7 : Store (NavRegs S) 12 := ⟨s6.reg, s6.heap.erase lPtr⟩
    have step7 := freeReg_runs_of_live s6 (nR S 11) hr11' (by
      rw [Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase,
        Finmap.keys_erase, Finset.mem_erase, Finmap.keys_erase, Finset.mem_erase]
      exact ⟨hne_l_s, hne_l_c, hne_l_a, hne_l_hi, hne_l_lo, Finmap.mem_of_lookup_eq_some hlRd⟩)
    let s8 := s7.put (nR S 11) nextW
    have hev8 : (assign (.copy (nR S 1) (nR S 11)) : Script (NavRegs S) 12).exec s7 = some s8 := by
      simp [assign, Script.exec, Atom.exec, Assignment.eval, s7, s6, s5, s4, s3, s2, hr1', s8]
    have step8 := ((assign (.copy (nR S 1) (nR S 11)) : Script (NavRegs S) 12).sound (nR S 17) hev8).1
    have hs8_19 : s8.reg (nR S 19) = .nil :=
      (Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 11)) ..).trans
        ((hs1_nR 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r19)
    have step9 := setFlag_runs S (nR S 11) (nR S 19) (nR S 10) s8 hs8_19
    let s9 := s8.put (nR S 10) (if s8.reg (nR S 11) = .nil then .scalar 1 else .nil)
    have hbody := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.seq_runs (nR S 17) step3
      (Routine.seq_runs (nR S 17) step4 (Routine.seq_runs (nR S 17) step5
      (Routine.seq_runs (nR S 17) step6 (Routine.seq_runs (nR S 17) step7
      (Routine.seq_runs (nR S 17) step8 step9)))))))
    have hs9Heap : s9.heap = dropKeys s.heap (lineFullKeys c loBnd hiBnd i) := by
      change ((((((s.heap.erase (loBnd i)).erase (hiBnd i)).erase (c.link .actual (.line i))).erase
        (c.link .canonical (.line i))).erase (c.link .settled (.line i))).erase lPtr) = _
      have h0 : s.heap = dropKeys s.heap ∅ := by apply Finmap.ext_lookup; intro x; simp [dropKeys_lookup]
      conv_lhs => rw [h0]
      rw [erase_from_drop, erase_from_drop, erase_from_drop, erase_from_drop, erase_from_drop, erase_from_drop]
      congr 1; unfold lineFullKeys
      ext x; simp only [lPtr, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr (.inr rfl)))
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inl rfl))
        · exact .inl (.inr rfl)
        · exact .inl (.inl rfl)
      · rintro ((rfl | rfl) | (rfl | rfl | rfl | rfl))
        · exact .inr (.inr (.inr (.inr (.inr rfl))))
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inl rfl
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inl rfl)
    have hs1Sz : s1.size = s.size := rfl
    have hs2Sz : s2.size ≤ s.size := size_erase_le s1 _
    have hs3Sz : s3.size ≤ s.size := (size_erase_le s2 _).trans hs2Sz
    have hs4Sz : s4.size ≤ s.size := (size_erase_le s3 _).trans hs3Sz
    have hs5Sz : s5.size ≤ s.size := (size_erase_le s4 _).trans hs4Sz
    have hs6Sz : s6.size ≤ s.size := (size_erase_le s5 _).trans hs5Sz
    have hs7Sz : s7.size ≤ s.size := (size_erase_le s6 _).trans hs6Sz
    have hs8Sz : s8.size ≤ s.size := hs7Sz
    have hs9Sz : s9.size ≤ s.size := hs8Sz
    have hs9Sz' : (s8.put (nR S 10) (if s8.reg (nR S 11) = .nil then .scalar 1 else .nil)).size ≤ s.size := hs8Sz
    have hkeepOther : ∀ j ∈ is', ∀ x ∈ lineFullKeys c loBnd hiBnd j, s9.heap.lookup x = s.heap.lookup x :=
      fun j hj x hx => by
        have hne : i ≠ j := fun eq => hiNotIn (eq ▸ hj)
        rw [hs9Heap, dropKeys_lookup, ite_eq_right (Finset.disjoint_right.mp (hdisjI i (.head _) j (.tail _ hj) hne) hx)]
    have hinv' : LineClearInv c loBnd hiBnd s9.heap is' := by
      refine ⟨hnd', fun j1 h1 j2 h2 hne => hdisjI j1 (.tail _ h1) j2 (.tail _ h2) hne, ?_, ?_⟩
      · have aux : ∀ ys : List ℕ, (∀ j ∈ ys, j ∈ is') →
            Arena.SpineAt (F := 10) 10 s.heap (ys.map (fun j => c.nodes.address (.line j))) →
            Arena.SpineAt (F := 10) 10 s9.heap (ys.map (fun j => c.nodes.address (.line j))) := by
          intro ys
          induction ys with
          | nil => intro _ _; trivial
          | cons j ys' ihy =>
            intro hsub ⟨⟨row, rd, h10⟩, tail⟩
            exact ⟨⟨row, (hkeepOther j (hsub j (.head _)) _ (by simp [lineFullKeys])).trans rd, h10⟩,
              ihy (fun w hw => hsub w (.tail _ hw)) tail⟩
        exact aux is' (fun _ h => h) hspTail
      · intro j hj
        obtain ⟨⟨jRow, jRd, j6, j7, jA, jC, jS⟩, jlo, jhi, jAL, jCL, jSL, jc6⟩ := hper j (.tail _ hj)
        have hlive9 : ∀ x ∈ lineFullKeys c loBnd hiBnd j, x ∈ s.heap.keys → x ∈ s9.heap.keys := fun x hx hxs => by
          obtain ⟨rw0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hxs)
          exact Finmap.mem_of_lookup_eq_some ((hkeepOther j hj x hx).trans rd0)
        refine ⟨⟨jRow, (hkeepOther j hj _ (by simp [lineFullKeys])).trans jRd, j6, j7, jA, jC, jS⟩,
          hlive9 _ (by simp [lineFullKeys]) jlo, hlive9 _ (by simp [lineFullKeys]) jhi,
          hlive9 _ (by simp [lineFullKeys]) jAL, hlive9 _ (by simp [lineFullKeys]) jCL,
          hlive9 _ (by simp [lineFullKeys]) jSL, jc6⟩
    have hs9_11 : s9.reg (nR S 11) = nextW :=
      (Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 10)) ..).trans (Function.update_self ..)
    have hs9_10 : s9.reg (nR S 10) = if s9.reg (nR S 11) = .nil then .scalar 1 else .nil := by
      simp only [s9, Store.put, Function.update_self, Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 10))]
    have hs9_19 : s9.reg (nR S 19) = .nil :=
      (Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 10)) ..).trans hs8_19
    obtain ⟨t, wRest, runRest, hth, hwRest, htKeep⟩ := ih s9 hinv' hs9_11 hs9_10 hs9_19
    have htot := Routine.while_step hgo hbody runRest
    have hdisjHead : Disjoint (lineFullKeys c loBnd hiBnd i) (is'.toFinset.biUnion (lineFullKeys c loBnd hiBnd)) := by
      rw [Finset.disjoint_right]; intro x hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_right.mp (hdisjI i (.head _) j (.tail _ (List.mem_toFinset.mp hj))
        (fun eq => hiNotIn (eq ▸ List.mem_toFinset.mp hj))) hxj
    have hdelEq : (i :: is').toFinset.biUnion (lineFullKeys c loBnd hiBnd) =
        lineFullKeys c loBnd hiBnd i ∪ is'.toFinset.biUnion (lineFullKeys c loBnd hiBnd) := by
      rw [List.toFinset_cons, Finset.biUnion_insert]
    have hcardDel : ((i :: is').toFinset.biUnion (lineFullKeys c loBnd hiBnd)).card =
        6 + (is'.toFinset.biUnion (lineFullKeys c loBnd hiBnd)).card := by
      rw [hdelEq, Finset.card_union_of_disjoint hdisjHead, hcard6]
    have hcostR : (clearLineRead S).cost ≤ 12 := by simp [clearLineRead, ops, Script.cost]
    have hcostCp : (assign (.copy (nR S 1) (nR S 11)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
    refine ⟨t, _, htot.mono le_rfl (by
        simp only [max_le_iff]
        exact ⟨⟨le_rfl, le_rfl, hs1Sz.le, hs2Sz, hs3Sz, hs4Sz, hs5Sz, hs6Sz, hs7Sz, hs8Sz⟩, hs9Sz', hs9Sz⟩),
      by rw [hth, hs9Heap, dropKeys_dropKeys, hdelEq],
      by rw [hcardDel]; omega,
      fun k hk12 hk17 => by
        refine (htKeep k hk12 hk17).trans ?_
        have hk1 : k ≠ 1 := fun eq => by subst eq; omega
        have hk3 : k ≠ 3 := fun eq => by subst eq; omega
        have hk4 : k ≠ 4 := fun eq => by subst eq; omega
        have hk7 : k ≠ 7 := fun eq => by subst eq; omega
        have hk8 : k ≠ 8 := fun eq => by subst eq; omega
        have hk9 : k ≠ 9 := fun eq => by subst eq; omega
        have hk10 : k ≠ 10 := fun eq => by subst eq; omega
        have hk11 : k ≠ 11 := fun eq => by subst eq; omega
        exact (Function.update_of_ne (nR_ne hk10) ..).trans
          ((Function.update_of_ne (nR_ne hk11) ..).trans (hs1_nR k hk1 hk3 hk4 hk7 hk8 hk9))⟩

/-- Complete leak-free hardware-`.release` teardown of a `NavRep S` epoch heap:
releases every row in `owned \ tickets` with zero allocations (`peak = s.size`)
in `≤ (S.clearC + 30) * (owned.keys.card + 1)` steps, leaving `t.heap = tickets ∪ frame` literally! -/
theorem polyNavClear_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (r0 : s.reg (nR S 0) = nodeArW)
    (r11 : s.reg (nR S 11) = lineArW)
    (r19 : s.reg (nR S 19) = .nil) :
    ∃ t work,
      (polyNavClear S).Runs s t work s.size ∧
      t.heap = tickets ∪ frame ∧
      work ≤ (S.clearC + 30) * (owned.keys.card + 1) ∧
      (∀ k : Fin 20, 12 ≤ k.val → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) := by
  have hownInS : ∀ j row, owned.lookup j = some row → s.heap.lookup j = some row := fun j row rd => by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd]
  have hownKeyS : ∀ j ∈ owned.keys, j ∈ s.heap.keys := fun j hj => by
    rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hj
  have hnodeMem : ∀ u ∈ nodeOrder, u ∈ rootNodes m.tree.root := fun u hu =>
    List.mem_toFinset.mp (hn.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hu)
  have hlineMem : ∀ i ∈ lineOrder, i ∈ lineSet := fun i hi =>
    hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
  -- Helper: extract node info (`NodeAt12` + `PageAt12` or empty) from `hn.tree`
  have htreeInfo : ∀ u ∈ rootNodes m.tree.root,
      (∃ dirW arity lo hi,
        NodeAt12 c addr loExt hiExt tickets owned u dirW
          (if (pgSlot u).rows = ∅ then .nil else (pgSlot u).arenaW) arity lo hi) ∧
      ((pgSlot u).rows = ∅ ∨
        ((pgSlot u).rows.keys = (pgSlot u).arenaList.toFinset ∧ (pgSlot u).arenaList.Nodup ∧
         Arena.SpineAt (F := 10) 10 (pgSlot u).rows (pgSlot u).arenaList ∧
         (pgSlot u).arenaW = Arena.front (pgSlot u).arenaList .nil)) ∧
      (∀ j row, (pgSlot u).rows.lookup j = some row → owned.lookup j = some row) := by
    cases hrt : m.tree.root with
    | empty => intro u hu; simp [rootNodes] at hu
    | live h tr =>
      have ht := hn.tree; rw [hrt] at ht
      have aux : ∀ {h0 : ℕ} {t0 : RecordKeys.Tree h0},
          TreeAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents h0 t0 →
          ∀ u ∈ treeNodes h0 t0,
            (∃ dirW arity lo hi,
              NodeAt12 c addr loExt hiExt tickets owned u dirW
                (if (pgSlot u).rows = ∅ then .nil else (pgSlot u).arenaW) arity lo hi) ∧
            ((pgSlot u).rows = ∅ ∨
              ((pgSlot u).rows.keys = (pgSlot u).arenaList.toFinset ∧ (pgSlot u).arenaList.Nodup ∧
               Arena.SpineAt (F := 10) 10 (pgSlot u).rows (pgSlot u).arenaList ∧
               (pgSlot u).arenaW = Arena.front (pgSlot u).arenaList .nil)) ∧
            (∀ j row, (pgSlot u).rows.lookup j = some row → owned.lookup j = some row) := by
        intro h0 t0
        induction h0 with
        | zero =>
          rintro ⟨hn0, hpg0, _⟩ u hu
          simp only [treeNodes, List.mem_singleton] at hu; subst hu
          exact ⟨⟨.nil, 0, t0.2, t0.2, by simpa [hpg0] using hn0⟩, .inl hpg0, fun j row rd => by rw [hpg0] at rd; simp at rd⟩
        | succ h0 ih0 =>
          rintro ⟨hn0, _, _, hpgAt, hpgSub, hch⟩ u hu
          rcases List.mem_cons.mp hu with rfl | hrest
          · have hnonEmpty : (pgSlot t0.1).rows ≠ ∅ := by
              intro hE
              have hrtMem := hpgAt.tree.root_mem
              have hrtIn := hpgAt.tree.sub_keys hrtMem
              rw [hE] at hrtIn; simp at hrtIn
            exact ⟨⟨.ptr (pgSlot t0.1).root, t0.2.arity, t0.2.dir.low, t0.2.dir.high,
              by simpa [hnonEmpty] using hn0⟩,
              .inr ⟨hpgAt.keys, hpgAt.nodup, hpgAt.spine, hpgAt.head⟩, hpgSub⟩
          · obtain ⟨ch, hchM, huCh⟩ := List.mem_flatMap.mp hrest
            exact ih0 (hch ch hchM).2.2 u huCh
      intro u hu; exact aux ht.2 u hu
  -- Pairwise disjointness among `nodeFullKeys`, `lineFullKeys`, and `tickets`
  have hregCellsDisj : ∀ r1 r2 : Incidence.Ref, r1 ∈ c.nodes.live → r2 ∈ c.nodes.live → r1 ≠ r2 →
      Disjoint ({c.nodes.address r1, c.link .actual r1, c.link .canonical r1, c.link .settled r1} : Finset ℕ)
               ({c.nodes.address r2, c.link .actual r2, c.link .canonical r2, c.link .settled r2} : Finset ℕ) := by
    intro r1 r2 h1 h2 hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hm1 : ∃ k1 : Registry.Native.Kind, x = Registry.Native.loc c k1 r1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl
      · exact ⟨none, rfl⟩
      · exact ⟨some .actual, rfl⟩
      · exact ⟨some .canonical, rfl⟩
      · exact ⟨some .settled, rfl⟩
    have hm2 : ∃ k2 : Registry.Native.Kind, x = Registry.Native.loc c k2 r2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl | rfl
      · exact ⟨none, rfl⟩
      · exact ⟨some .actual, rfl⟩
      · exact ⟨some .canonical, rfl⟩
      · exact ⟨some .settled, rfl⟩
    obtain ⟨k1, rfl⟩ := hm1
    obtain ⟨k2, heq⟩ := hm2
    exact hne (c.unique k1 k2 r1 r2 h1 h2 heq).2
  have hreg4Card : ∀ r : Incidence.Ref, r ∈ c.nodes.live →
      ({c.nodes.address r, c.link .actual r, c.link .canonical r, c.link .settled r} : Finset ℕ).card = 4 := by
    intro r hr
    have hu := c.unique
    have h1 : c.nodes.address r ≠ c.link .actual r := fun eq => by cases (hu none (some .actual) r r hr hr eq).1
    have h2 : c.nodes.address r ≠ c.link .canonical r := fun eq => by cases (hu none (some .canonical) r r hr hr eq).1
    have h3 : c.nodes.address r ≠ c.link .settled r := fun eq => by cases (hu none (some .settled) r r hr hr eq).1
    have h4 : c.link .actual r ≠ c.link .canonical r := fun eq => by cases (hu (some .actual) (some .canonical) r r hr hr eq).1
    have h5 : c.link .actual r ≠ c.link .settled r := fun eq => by cases (hu (some .actual) (some .settled) r r hr hr eq).1
    have h6 : c.link .canonical r ≠ c.link .settled r := fun eq => by cases (hu (some .canonical) (some .settled) r r hr hr eq).1
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
        Finset.card_insert_of_notMem (by simp [h4, h5]),
        Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]
  have hnodeDisjU : ∀ u ∈ nodeOrder, ∀ v ∈ nodeOrder, u ≠ v →
      Disjoint (nodeFullKeys c addr loExt hiExt pgSlot slot u) (nodeFullKeys c addr loExt hiExt pgSlot slot v) := by
    intro u hu v hv hne
    have huR := hnodeMem u hu; have hvR := hnodeMem v hv
    have huLive := (hn.liveHeads u).mpr huR; have hvLive := (hn.liveHeads v).mpr hvR
    have huRes : addr u ∈ resSet := hn.resEq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr huR)
    have hvRes : addr v ∈ resSet := hn.resEq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hvR)
    have haddrNe : addr u ≠ addr v := fun eq => hne (hn.bkt.pageInj u v huLive hvLive eq)
    unfold nodeFullKeys
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hn.nodeOwnDisj u huR v hvR hne, ?_⟩, ?_⟩
      · rw [Finset.disjoint_right]; intro x hx hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hn.nodeDisjReg u huR none (.head v) hvLive hm
        · exact hn.nodeDisjReg u huR (some .actual) (.head v) hvLive hm
        · exact hn.nodeDisjReg u huR (some .canonical) (.head v) hvLive hm
        · exact hn.nodeDisjReg u huR (some .settled) (.head v) hvLive hm
      · rw [Finset.disjoint_left]; intro x hx hm
        exact Finset.disjoint_left.mp hn.structDisjFleet
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huR, hx⟩)))
          (Finset.mem_biUnion.mpr ⟨addr v, hvRes, hm⟩)
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]; intro x hx hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hn.nodeDisjReg v hvR none (.head u) huLive hm
        · exact hn.nodeDisjReg v hvR (some .actual) (.head u) huLive hm
        · exact hn.nodeDisjReg v hvR (some .canonical) (.head u) huLive hm
        · exact hn.nodeDisjReg v hvR (some .settled) (.head u) huLive hm
      · exact hregCellsDisj (.head u) (.head v) huLive hvLive (by simp [hne])
      · rw [Finset.disjoint_left]; intro x hx hm
        exact Finset.disjoint_left.mp hn.structDisjFleet
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.head u, huLive, hx⟩))
          (Finset.mem_biUnion.mpr ⟨addr v, hvRes, hm⟩)
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.disjoint_right]; intro x hx hm
        exact Finset.disjoint_left.mp hn.structDisjFleet
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvR, hx⟩)))
          (Finset.mem_biUnion.mpr ⟨addr u, huRes, hm⟩)
      · rw [Finset.disjoint_right]; intro x hx hm
        exact Finset.disjoint_left.mp hn.structDisjFleet
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.head v, hvLive, hx⟩))
          (Finset.mem_biUnion.mpr ⟨addr u, huRes, hm⟩)
      · rw [Finset.disjoint_left]; intro x h1 h2
        exact hn.bkt.fleet.disj (addr u) huRes (addr v) hvRes haddrNe x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  -- Build `NodeClearInv` for `s1` (after initial `setFlag`)
  have step1 := setFlag_runs S (nR S 0) (nR S 19) (nR S 10) s r19
  let s1 := s.put (nR S 10) (if s.reg (nR S 0) = .nil then .scalar 1 else .nil)
  have hinvNodes : NodeClearInv S c addr loExt hiExt pgSlot slot s1.heap nodeOrder := by
    change NodeClearInv S c addr loExt hiExt pgSlot slot s.heap nodeOrder
    refine ⟨hn.nodeOrderPerm.1, hnodeDisjU, ?_, ?_⟩
    · have aux : ∀ xs : List ℕ, Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 s.heap xs := by
        intro xs; induction xs with
        | nil => intro _; trivial
        | cons x rest ih => rintro ⟨⟨row, rd, h10⟩, tail⟩; exact ⟨⟨row, hownInS x row rd, h10⟩, ih tail⟩
      exact aux _ hn.nodeSpine
    · intro u hu
      have huR := hnodeMem u hu
      have huLive := (hn.liveHeads u).mpr huR
      have huRes : addr u ∈ resSet := hn.resEq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr huR)
      obtain ⟨⟨dirW, arity, lo, hi, hnU⟩, hpgCase, hpgSub⟩ := htreeInfo u huR
      obtain ⟨rRow, hrRd, _, _, hr4, hr5, hr6, _, hr8, _, _⟩ := hnU.hdr
      obtain ⟨_, _, ⟨rRowS, hrRdS, hr1, hr2⟩, _⟩ := S.header_mem (hn.bkt.fleet.slots (addr u) huRes)
      have heqR : rRowS = rRow := Option.some.inj (hrRdS.symm.trans hrRd)
      subst rRowS
      obtain ⟨hRow6, hhRd6, hhPorts⟩ := hn.bkt.reg.descriptors (.head u) huLive
      rw [Barrier.projectN_lookup] at hhRd6
      obtain ⟨hRow, hhRd, hhProj⟩ := Option.map_eq_some_iff.mp hhRd6
      have hport12 : ∀ k : Registry.Native.Lane, hRow (Fin.castAdd 6 k.slot) = .ptr (c.link k (.head u)) := fun k => by
        have := congrFun hhProj k.slot; simp only [Barrier.projectRow] at this; exact this.trans (hhPorts k)
      have hloL : loExt u ∈ s.heap.keys := by
        obtain ⟨_, rd, _⟩ := hnU.loKey; exact hownKeyS _ (Finmap.mem_of_lookup_eq_some rd)
      have hhiL : hiExt u ∈ s.heap.keys := by
        obtain ⟨_, rd, _⟩ := hnU.hiKey; exact hownKeyS _ (Finmap.mem_of_lookup_eq_some rd)
      have h3Card : ({addr u, loExt u, hiExt u} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnU.loNeAddr.symm, hnU.hiNeAddr.symm]),
            Finset.card_insert_of_notMem (by simp [hnU.loNeHi]), Finset.card_singleton]
      have h3Disj4 : Disjoint ({addr u, loExt u, hiExt u} : Finset ℕ)
          ({c.nodes.address (.head u), c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ) := by
        rw [Finset.disjoint_right]; intro x hx hm
        have hm' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot u := Finset.mem_union_left _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hn.nodeDisjReg u huR none (.head u) huLive hm'
        · exact hn.nodeDisjReg u huR (some .actual) (.head u) huLive hm'
        · exact hn.nodeDisjReg u huR (some .canonical) (.head u) huLive hm'
        · exact hn.nodeDisjReg u huR (some .settled) (.head u) huLive hm'
      have hS7Eq : ({addr u, loExt u, hiExt u, c.nodes.address (.head u),
          c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ) =
          {addr u, loExt u, hiExt u} ∪
          {c.nodes.address (.head u), c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact .inl (.inl rfl)
          · exact .inl (.inr (.inl rfl))
          · exact .inl (.inr (.inr rfl))
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr rfl)))
        · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
      have hcard7 : ({addr u, loExt u, hiExt u, c.nodes.address (.head u),
          c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ).card = 7 := by
        rw [hS7Eq, Finset.card_union_of_disjoint h3Disj4, h3Card, hreg4Card (.head u) huLive]
      have hdis7Pg : Disjoint ({addr u, loExt u, hiExt u, c.nodes.address (.head u),
          c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ)
          (pgSlot u).rows.keys := by
        rw [hS7Eq]; refine Finset.disjoint_union_left.mpr ⟨hn.nodePageDisjHdr u huR, ?_⟩
        rw [Finset.disjoint_left]; intro x hx hm
        have hm' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot u := Finset.mem_union_right _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hn.nodeDisjReg u huR none (.head u) huLive hm'
        · exact hn.nodeDisjReg u huR (some .actual) (.head u) huLive hm'
        · exact hn.nodeDisjReg u huR (some .canonical) (.head u) huLive hm'
        · exact hn.nodeDisjReg u huR (some .settled) (.head u) huLive hm'
      have hdis7Fl : Disjoint ({addr u, loExt u, hiExt u, c.nodes.address (.head u),
          c.link .actual (.head u), c.link .canonical (.head u), c.link .settled (.head u)} : Finset ℕ)
          (slot (addr u)).owned.keys := by
        rw [hS7Eq]; refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]; intro x hx hm
          exact Finset.disjoint_left.mp hn.structDisjFleet
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huR, Finset.mem_union_left _ hx⟩)))
            (Finset.mem_biUnion.mpr ⟨addr u, huRes, hm⟩)
        · rw [Finset.disjoint_left]; intro x hx hm
          exact Finset.disjoint_left.mp hn.structDisjFleet
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.head u, huLive, hx⟩))
            (Finset.mem_biUnion.mpr ⟨addr u, huRes, hm⟩)
      have hdisPgFl : Disjoint (pgSlot u).rows.keys (slot (addr u)).owned.keys := by
        rw [Finset.disjoint_left]; intro x hx hm
        exact Finset.disjoint_left.mp hn.structDisjFleet
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huR, Finset.mem_union_right _ hx⟩)))
          (Finset.mem_biUnion.mpr ⟨addr u, huRes, hm⟩)
      refine ⟨⟨rRow, hownInS _ _ hrRd, hr1, hr2, hr4, hr5, hr6, hr8⟩,
        S.at_congr (hn.bkt.fleet.slots (addr u) huRes) ⟨rRow, hownInS _ _ hrRd, hr1, hr2⟩
          (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩),
        fun j row rd => hownInS j row (hn.bkt.fleet.sub (addr u) huRes j row rd),
        hpgCase, fun j row rd => hownInS j row (hpgSub j row rd),
        ⟨hRow, hownInS _ _ hhRd, hport12 .actual, hport12 .canonical, hport12 .settled⟩,
        hloL, hhiL,
        hownKeyS _ (hn.bkt.regIn (some .actual) (.head u) huLive),
        hownKeyS _ (hn.bkt.regIn (some .canonical) (.head u) huLive),
        hownKeyS _ (hn.bkt.regIn (some .settled) (.head u) huLive),
        hcard7, hdis7Pg, hdis7Fl, hdisPgFl⟩
  -- Run Loop 1 (`clearNodesLoop_runs`)
  have hs1_0 : s1.reg (nR S 0) = Arena.front (nodeOrder.map addr) .nil :=
    (Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 10)) ..).trans (r0.trans hn.nodeArHead)
  have hs1_10 : s1.reg (nR S 10) = if s1.reg (nR S 0) = .nil then .scalar 1 else .nil := by
    simp only [s1, Store.put, Function.update_self, Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 10))]
  have hs1_19 : s1.reg (nR S 19) = .nil :=
    (Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 10)) ..).trans r19
  have hs1_11 : s1.reg (nR S 11) = Arena.front (lineOrder.map (fun i => c.nodes.address (.line i))) .nil :=
    (Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 10)) ..).trans (r11.trans hn.lineArHead)
  obtain ⟨s2, wNodes, step2, hs2Heap, hwNodes, hs2Keep⟩ :=
    clearNodesLoop_runs S nodeOrder s1 hinvNodes hs1_0 hs1_10 hs1_19
  let delNodes := nodeOrder.toFinset.biUnion (nodeFullKeys c addr loExt hiExt pgSlot slot)
  let delLines := lineOrder.toFinset.biUnion (lineFullKeys c loBnd hiBnd)
  -- `delNodes` and `delLines` are disjoint!
  have hdisNL : Disjoint delNodes delLines := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp h2
    have huR := hnodeMem u (List.mem_toFinset.mp hu)
    have hiL := hlineMem i (List.mem_toFinset.mp hi)
    have huLive := (hn.liveHeads u).mpr huR
    have hiLive := (hn.liveLines i).mpr hiL
    have huRes : addr u ∈ resSet := hn.resEq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr huR)
    unfold nodeFullKeys at hxu; unfold lineFullKeys at hxi
    rcases Finset.mem_union.mp hxi with hxiB | hxiR
    · rcases Finset.mem_union.mp hxu with hxu1 | hxuF
      · rcases Finset.mem_union.mp hxu1 with hxuN | hxuH
        · exact Finset.disjoint_left.mp (hn.nodeDisjBnd u huR i hiL) hxuN hxiB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuH
          rcases hxuH with rfl | rfl | rfl | rfl
          · exact hn.bndDisjReg i hiL none (.head u) huLive hxiB
          · exact hn.bndDisjReg i hiL (some .actual) (.head u) huLive hxiB
          · exact hn.bndDisjReg i hiL (some .canonical) (.head u) huLive hxiB
          · exact hn.bndDisjReg i hiL (some .settled) (.head u) huLive hxiB
      · exact Finset.disjoint_left.mp hn.structDisjFleet
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiL, hxiB⟩)))
          (Finset.mem_biUnion.mpr ⟨addr u, huRes, hxuF⟩)
    · rcases Finset.mem_union.mp hxu with hxu1 | hxuF
      · rcases Finset.mem_union.mp hxu1 with hxuN | hxuH
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxiR
          rcases hxiR with rfl | rfl | rfl | rfl
          · exact hn.nodeDisjReg u huR none (.line i) hiLive hxuN
          · exact hn.nodeDisjReg u huR (some .actual) (.line i) hiLive hxuN
          · exact hn.nodeDisjReg u huR (some .canonical) (.line i) hiLive hxuN
          · exact hn.nodeDisjReg u huR (some .settled) (.line i) hiLive hxuN
        · exact Finset.disjoint_left.mp (hregCellsDisj (.head u) (.line i) huLive hiLive (by simp)) hxuH hxiR
      · exact Finset.disjoint_left.mp hn.structDisjFleet
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.line i, hiLive, hxiR⟩))
          (Finset.mem_biUnion.mpr ⟨addr u, huRes, hxuF⟩)
  -- Step 3: `setFlag` on `nR 11`
  have hs2_19 : s2.reg (nR S 19) = .nil := (hs2Keep 19 (by decide) (by decide)).trans hs1_19
  have hs2_11 : s2.reg (nR S 11) = Arena.front (lineOrder.map (fun i => c.nodes.address (.line i))) .nil :=
    (hs2Keep 11 (by decide) (by decide)).trans hs1_11
  have step3 := setFlag_runs S (nR S 11) (nR S 19) (nR S 10) s2 hs2_19
  let s3 := s2.put (nR S 10) (if s2.reg (nR S 11) = .nil then .scalar 1 else .nil)
  -- Build `LineClearInv` for `s3`!
  have hkeepLineS2 : ∀ i ∈ lineOrder, ∀ x ∈ lineFullKeys c loBnd hiBnd i, s2.heap.lookup x = s.heap.lookup x :=
    fun i hi x hx => by
      have hxNotN : x ∉ delNodes := Finset.disjoint_right.mp hdisNL
        (Finset.mem_biUnion.mpr ⟨i, List.mem_toFinset.mpr hi, hx⟩)
      rw [hs2Heap, dropKeys_lookup, ite_eq_right hxNotN]; rfl
  have hinvLines : LineClearInv c loBnd hiBnd s3.heap lineOrder := by
    change LineClearInv c loBnd hiBnd s2.heap lineOrder
    refine ⟨hn.lineOrderPerm.1, ?_, ?_, ?_⟩
    · intro i hi j hj hne
      have hiL := hlineMem i hi; have hjL := hlineMem j hj
      have hiLive := (hn.liveLines i).mpr hiL; have hjLive := (hn.liveLines j).mpr hjL
      unfold lineFullKeys
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hn.bndDisj i hiL j hjL hne, ?_⟩,
        Finset.disjoint_union_right.mpr ⟨?_, hregCellsDisj (.line i) (.line j) hiLive hjLive (by simp [hne])⟩⟩
      · rw [Finset.disjoint_right]; intro x hx hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hn.bndDisjReg i hiL none (.line j) hjLive hm
        · exact hn.bndDisjReg i hiL (some .actual) (.line j) hjLive hm
        · exact hn.bndDisjReg i hiL (some .canonical) (.line j) hjLive hm
        · exact hn.bndDisjReg i hiL (some .settled) (.line j) hjLive hm
      · rw [Finset.disjoint_left]; intro x hx hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hn.bndDisjReg j hjL none (.line i) hiLive hm
        · exact hn.bndDisjReg j hjL (some .actual) (.line i) hiLive hm
        · exact hn.bndDisjReg j hjL (some .canonical) (.line i) hiLive hm
        · exact hn.bndDisjReg j hjL (some .settled) (.line i) hiLive hm
    · have aux : ∀ xs : List ℕ, (∀ i ∈ xs, i ∈ lineOrder) →
          Arena.SpineAt (F := 10) 10 owned (xs.map (fun i => c.nodes.address (.line i))) →
          Arena.SpineAt (F := 10) 10 s2.heap (xs.map (fun i => c.nodes.address (.line i))) := by
        intro xs; induction xs with
        | nil => intro _ _; trivial
        | cons i rest ih =>
          intro hsub ⟨⟨row, rd, h10⟩, tail⟩
          exact ⟨⟨row, (hkeepLineS2 i (hsub i (.head _)) _ (by simp [lineFullKeys])).trans (hownInS _ _ rd), h10⟩,
            ih (fun j hj => hsub j (.tail _ hj)) tail⟩
      exact aux lineOrder (fun _ h => h) hn.lineSpine
    · intro i hi
      have hiL := hlineMem i hi; have hiLive := (hn.liveLines i).mpr hiL
      obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, _, _⟩ := hn.lineBounds i hiL
      obtain ⟨lRow6, lRd6, lPorts⟩ := hn.bkt.reg.descriptors (.line i) hiLive
      rw [Barrier.projectN_lookup] at lRd6
      obtain ⟨lRow', lRd', lProj⟩ := Option.map_eq_some_iff.mp lRd6
      have heqL : lRow' = lRow := Option.some.inj (lRd'.symm.trans lRd)
      subst lRow'
      have hport12 : ∀ k : Registry.Native.Lane, lRow (Fin.castAdd 6 k.slot) = .ptr (c.link k (.line i)) := fun k => by
        have := congrFun lProj k.slot; simp only [Barrier.projectRow] at this; exact this.trans (lPorts k)
      have hlive2 : ∀ x ∈ lineFullKeys c loBnd hiBnd i, x ∈ owned.keys → x ∈ s2.heap.keys := fun x hx hxo => by
        obtain ⟨rw0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hxo)
        exact Finmap.mem_of_lookup_eq_some ((hkeepLineS2 i hi x hx).trans (hownInS x rw0 rd0))
      have hloO : loBnd i ∈ owned.keys := by obtain ⟨_, rd, _⟩ := hloB; exact Finmap.mem_of_lookup_eq_some rd
      have hhiO : hiBnd i ∈ owned.keys := by obtain ⟨_, rd, _⟩ := hhiB; exact Finmap.mem_of_lookup_eq_some rd
      have h2Disj4 : Disjoint ({loBnd i, hiBnd i} : Finset ℕ)
          ({c.nodes.address (.line i), c.link .actual (.line i), c.link .canonical (.line i), c.link .settled (.line i)} : Finset ℕ) := by
        rw [Finset.disjoint_right]; intro x hx hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hn.bndDisjReg i hiL none (.line i) hiLive hm
        · exact hn.bndDisjReg i hiL (some .actual) (.line i) hiLive hm
        · exact hn.bndDisjReg i hiL (some .canonical) (.line i) hiLive hm
        · exact hn.bndDisjReg i hiL (some .settled) (.line i) hiLive hm
      have hcard6 : (lineFullKeys c loBnd hiBnd i).card = 6 := by
        unfold lineFullKeys
        rw [Finset.card_union_of_disjoint h2Disj4, Finset.card_insert_of_notMem (by simp [hn.bndDistinct i hiL]),
          Finset.card_singleton, hreg4Card (.line i) hiLive]
      refine ⟨⟨lRow, (hkeepLineS2 i hi _ (by simp [lineFullKeys])).trans (hownInS _ _ lRd),
          l6, l7, hport12 .actual, hport12 .canonical, hport12 .settled⟩,
        hlive2 _ (by simp [lineFullKeys]) hloO, hlive2 _ (by simp [lineFullKeys]) hhiO,
        hlive2 _ (by simp [lineFullKeys]) (hn.bkt.regIn (some .actual) (.line i) hiLive),
        hlive2 _ (by simp [lineFullKeys]) (hn.bkt.regIn (some .canonical) (.line i) hiLive),
        hlive2 _ (by simp [lineFullKeys]) (hn.bkt.regIn (some .settled) (.line i) hiLive), hcard6⟩
  -- Run Loop 2 (`clearLinesLoop_runs`)
  have hs3_11 : s3.reg (nR S 11) = Arena.front (lineOrder.map (fun i => c.nodes.address (.line i))) .nil :=
    (Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 10)) ..).trans hs2_11
  have hs3_10 : s3.reg (nR S 10) = if s3.reg (nR S 11) = .nil then .scalar 1 else .nil := by
    simp only [s3, Store.put, Function.update_self, Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 10))]
  have hs3_19 : s3.reg (nR S 19) = .nil :=
    (Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 10)) ..).trans hs2_19
  obtain ⟨t, wLines, step4, htHeap, hwLines, htKeep⟩ :=
    clearLinesLoop_runs S lineOrder s3 hinvLines hs3_11 hs3_10 hs3_19
  -- Assemble full `Runs`
  have htot := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2 (Routine.seq_runs (nR S 17) step3 step4))
  -- Exact partition: `delNodes ∪ delLines = owned.keys \ tickets.keys`!
  have hdelAllEq : delNodes ∪ delLines = owned.keys \ tickets.keys := by
    have h1 : delNodes ∪ delLines =
        fleetKeys resSet slot ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet := by
      ext x
      simp only [delNodes, delLines, Finset.mem_union, Finset.mem_biUnion, nodeFullKeys, lineFullKeys,
        fleetKeys, navStructKeys, hn.nodeOrderPerm.2, hn.lineOrderPerm.2, hn.resEq, Finset.mem_image]
      constructor
      · rintro (⟨u, hu, (hN | hH) | hF⟩ | ⟨i, hi, hB | hL⟩)
        · exact .inr (.inl (.inl ⟨u, hu, hN⟩))
        · exact .inr (.inr ⟨.head u, (hn.liveHeads u).mpr (List.mem_toFinset.mp hu), hH⟩)
        · exact .inl ⟨addr u, ⟨u, hu, rfl⟩, hF⟩
        · exact .inr (.inl (.inr ⟨i, hi, hB⟩))
        · exact .inr (.inr ⟨.line i, (hn.liveLines i).mpr hi, hL⟩)
      · rintro (⟨r, ⟨u, hu, rfl⟩, hF⟩ | ((⟨u, hu, hN⟩ | ⟨i, hi, hB⟩) | ⟨ref, href, hR⟩))
        · exact .inl ⟨u, hu, .inr hF⟩
        · exact .inl ⟨u, hu, .inl (.inl hN)⟩
        · exact .inr ⟨i, hi, .inl hB⟩
        · cases ref with
          | head u => exact .inl ⟨u, List.mem_toFinset.mpr ((hn.liveHeads u).mp href), .inl (.inr hR)⟩
          | line i => exact .inr ⟨i, (hn.liveLines i).mp href, .inr hR⟩
    rw [h1]
    have hflSub : fleetKeys resSet slot ⊆ owned.keys := hn.bkt.fleet.keys_sub
    ext x
    have hp := Finset.ext_iff.mp hn.ownedPartition x
    simp only [Finset.mem_sdiff, Finset.mem_union] at hp ⊢
    constructor
    · rintro (hF | hS)
      · exact ⟨hflSub hF, fun hT => Finset.disjoint_left.mp hn.ticketsDisjFleet hT hF⟩
      · exact ⟨(hp.mpr (.inr hS)).1, fun hT => Finset.disjoint_left.mp hn.ticketsDisjStruct hT hS⟩
    · rintro ⟨hO, hNT⟩
      by_cases hF : x ∈ fleetKeys resSet slot
      · exact .inl hF
      · exact .inr ((hp.mp ⟨hO, hF⟩).resolve_left hNT)
  -- `t.heap = tickets ∪ frame` literally!
  have htHeapFinal : t.heap = tickets ∪ frame := by
    rw [htHeap]; change dropKeys s2.heap delLines = _
    rw [hs2Heap, dropKeys_dropKeys, hdelAllEq]
    apply Finmap.ext_lookup; intro x
    change (dropKeys s.heap (owned.keys \ tickets.keys)).lookup x = _
    rw [dropKeys_lookup]
    by_cases hxTk : x ∈ tickets
    · have hxTkK : x ∈ tickets.keys := Finmap.mem_keys.mpr hxTk
      obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hxTk
      rw [ite_eq_right (fun h => (Finset.mem_sdiff.mp h).2 hxTkK), Finmap.lookup_union_left hxTk, hownInS x row (hn.ticketsSub x row rd), rd]
    · have hxNTkK : x ∉ tickets.keys := fun hm => hxTk (Finmap.mem_keys.mp hm)
      rw [Finmap.lookup_union_right hxTk]
      by_cases hxO : x ∈ owned.keys
      · rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨hxO, hxNTkK⟩)]
        exact (Finmap.lookup_eq_none.mpr (fun hm => hdisOF x (Finmap.mem_keys.mp hxO) hm)).symm
      · rw [ite_eq_right (fun h => hxO (Finset.mem_sdiff.mp h).1), hheap, Finmap.lookup_union_right (fun hm => hxO (Finmap.mem_keys.mpr hm))]
  -- Size & work bounds
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size := by
    change s2.heap.keys.card ≤ s.heap.keys.card
    rw [hs2Heap, dropKeys_keys]; exact Finset.card_le_card Finset.sdiff_subset
  have hs3Sz : s3.size ≤ s.size := hs2Sz
  have hcardsSum : delNodes.card + delLines.card ≤ owned.keys.card := by
    rw [← Finset.card_union_of_disjoint hdisNL, hdelAllEq]
    exact Finset.card_le_card Finset.sdiff_subset
  refine ⟨t, _, htot.mono le_rfl (by omega), htHeapFinal, ?_, fun k hk12 hk17 => by
    refine (htKeep k hk12 hk17).trans ?_
    have hk10 : k ≠ 10 := fun eq => by subst eq; omega
    exact (Function.update_of_ne (nR_ne hk10) ..).trans
      ((hs2Keep k (by omega) hk17).trans (Function.update_of_ne (nR_ne hk10) ..))⟩
  change wNodes ≤ (S.clearC + 25) * delNodes.card + 2 at hwNodes
  change wLines ≤ 10 * delLines.card + 2 at hwLines
  have h1 : (S.clearC + 25) * delNodes.card + 10 * delLines.card ≤ (S.clearC + 30) * (delNodes.card + delLines.card) := by
    rw [Nat.mul_add]; have : 10 * delLines.card ≤ (S.clearC + 30) * delLines.card := Nat.mul_le_mul_right _ (by omega)
    have : (S.clearC + 25) * delNodes.card ≤ (S.clearC + 30) * delNodes.card := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : (S.clearC + 30) * (delNodes.card + delLines.card) + (S.clearC + 30) ≤ (S.clearC + 30) * (owned.keys.card + 1) := by
    rw [Nat.mul_add (S.clearC + 30) owned.keys.card 1, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcardsSum) _
  omega

end NavClear

end DCH.Unified.Bootstrap.PolyNavAlloc
