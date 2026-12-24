module

public import DCH.Unified.Bootstrap.PolyFleet
public import DCH.Unified.Bootstrap.PolyPageRepair
public import DCH.Parametric.RecordRun
public import DCH.Hull.ChartMutableIndex
import Mathlib.Tactic

/-! Polymorphic 12-field interval-tree navigation and bucket-maintenance layer
(`PolyNav`) parameterized over ANY `S : PhysSecondary hp X`.

Unified 12-field epoch heap `owned` partitions cleanly into:
- `tickets` (`TicketTree` payload & RBTree rows, `fields 0..5` closed in `tickets`);
- Registry descriptors & 3-lane cells (`Registry.Native.At` in `fields 0..5`);
- Permanent per-line bound keys (`loBnd i, hiBnd i`, overwritten in-place, linked in `lPtr[6..7]`);
- Directory nodes (`r = addr u`) + permanent per-node extent keys (`loExt u, hiExt u` in `r[5..6]`);
- Per-internal-node routing pages (`PageAt12`, reclaimed on every repair via `Arena.sweepFrom`);
- Resident secondary fleet (`FleetRep S`, each slot anchored at `r[1..2] = .ptr (slot r).header`).

Every `PolyFleet` operation preserves the entire tree/page/key/ticket invariant
in one step via `PolyFleet.NonFleetKept`, and every directory node satisfies
`VerticalPathMachine.Rep` and `ChartIndex.Layer (derefIndex X)` directly. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNav
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open DCH.Unified.Bootstrap.PolyPageRepair
open scoped Classical

section Bank
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Shared low register bank hosting `RepairRegs`, `PolyFleet.R S`, `S.regs`, and `15`. -/
abbrev navLow (S : PhysSecondary hp X) : ℕ := max RepairRegs (PolyFleet.R S)

/-- Total registers for `PolyNav` routines over `S`: low embedded bank + 20 caller locals. -/
abbrev NavRegs (S : PhysSecondary hp X) : ℕ := navLow S + 20

def nR (S : PhysSecondary hp X) (k : Fin 20) : Fin (NavRegs S) :=
  ⟨navLow S + k.val, by dsimp [NavRegs]; omega⟩

def embRep (S : PhysSecondary hp X) : Fin RepairRegs ↪ Fin (NavRegs S) :=
  Fin.castLEEmb (by dsimp [NavRegs, navLow]; omega)

def embPage (S : PhysSecondary hp X) : Fin PageRegs ↪ Fin (NavRegs S) :=
  Fin.castLEEmb (by dsimp [NavRegs, navLow, RepairRegs]; omega)

def embFl (S : PhysSecondary hp X) : Fin (PolyFleet.R S) ↪ Fin (NavRegs S) :=
  Fin.castLEEmb (by dsimp [NavRegs, navLow]; omega)

def embSec (S : PhysSecondary hp X) : Fin S.regs ↪ Fin (NavRegs S) :=
  Fin.castLEEmb (by dsimp [NavRegs, navLow, PolyFleet.R, PolyFleet.lowR]; omega)

def embRegN (S : PhysSecondary hp X) : Fin 15 ↪ Fin (NavRegs S) :=
  Fin.castLEEmb (by dsimp [NavRegs, navLow, PolyFleet.R, PolyFleet.lowR]; omega)

theorem nR_ne {S : PhysSecondary hp X} {i j : Fin 20} (h : i ≠ j) : nR S i ≠ nR S j := fun eq => by
  have := congrArg Fin.val eq; simp [nR] at this; exact h (Fin.ext this)

theorem nR_ne_embRep (S : PhysSecondary hp X) (k : Fin 20) (j : Fin RepairRegs) :
    nR S k ≠ embRep S j := fun eq => by
  have h : navLow S + k.val = j.val := congrArg Fin.val eq
  have hj := j.isLt; dsimp only [navLow] at h; omega

theorem nR_ne_embPage (S : PhysSecondary hp X) (k : Fin 20) (j : Fin PageRegs) :
    nR S k ≠ embPage S j := fun eq => by
  have h : navLow S + k.val = j.val := congrArg Fin.val eq
  have hj := j.isLt; dsimp only [navLow, RepairRegs] at h; omega

theorem nR_ne_embFl (S : PhysSecondary hp X) (k : Fin 20) (j : Fin (PolyFleet.R S)) :
    nR S k ≠ embFl S j := fun eq => by
  have h : navLow S + k.val = j.val := congrArg Fin.val eq
  have hj := j.isLt; dsimp only [navLow] at h; omega

theorem nR_ne_embSec (S : PhysSecondary hp X) (k : Fin 20) (j : Fin S.regs) :
    nR S k ≠ embSec S j := fun eq => by
  have h : navLow S + k.val = j.val := congrArg Fin.val eq
  have hj := j.isLt; dsimp only [navLow, PolyFleet.R, PolyFleet.lowR] at h; omega

theorem nR_ne_embRegN (S : PhysSecondary hp X) (k : Fin 20) (j : Fin 15) :
    nR S k ≠ embRegN S j := fun eq => by
  have h : navLow S + k.val = j.val := congrArg Fin.val eq
  have hj := j.isLt; dsimp only [navLow, PolyFleet.R, PolyFleet.lowR] at h; omega

end Bank

/-! ### 1. Directory-Node & Recursive Tree Representation (`TreeAt12`) -/

section TreeRep
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Node ids in a `RecordKeys.Tree h`. -/
def treeNodes : (h : ℕ) → RecordKeys.Tree h → List ℕ
  | 0, t => [t.1]
  | h + 1, t => t.1 :: (pageItems t.2.dir).flatMap (fun c => treeNodes h c.data)

/-- Node ids in a `RecordKeys.Root`. -/
def rootNodes : RecordKeys.Root → List ℕ
  | .empty => []
  | .live h t => treeNodes h t

theorem treeNodes_named (tag : Point → ℕ) (h : ℕ) (t : Sentinels.Symbolic.Tree h) :
    treeNodes h (RecordKeys.treeNamed tag h t) = Sentinels.Symbolic.nodes h t := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [treeNodes, RecordKeys.treeNamed, RecordKeys.Store.named, pageItems_named,
      List.flatMap_map, Sentinels.Symbolic.nodes]
    congr 1
    exact List.flatMap_congr (fun c _ => ih c.data)

theorem rootNodes_named (tag : Point → ℕ) (r : Sentinels.Symbolic.Root) :
    rootNodes (RecordKeys.Root.named tag r) = r.nodes := by
  cases r with
  | empty => rfl
  | live h t => exact treeNodes_named tag h t

/-- Route-unit count matching `Sentinels.Symbolic.routeUnits` on `RecordKeys.Tree h`. -/
def treeRouteUnits : (h : ℕ) → RecordKeys.Tree h → ℕ
  | 0, _ => 17
  | h + 1, t => 18 + pageDirUnits t.2.dir + ((pageItems t.2.dir).map (fun c => treeRouteUnits h c.data)).sum

def rootRouteUnits : RecordKeys.Root → ℕ
  | .empty => 1
  | .live h t => treeRouteUnits h t

theorem treeRouteUnits_named (tag : Point → ℕ) (h : ℕ) (t : Sentinels.Symbolic.Tree h) :
    treeRouteUnits h (RecordKeys.treeNamed tag h t) = Sentinels.Symbolic.routeUnits h t := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [treeRouteUnits, RecordKeys.treeNamed, RecordKeys.Store.named,
      pageDirUnits_named, pageItems_named, List.map_map, Sentinels.Symbolic.routeUnits]
    congr 1
    congr 1
    exact List.map_congr_left (fun c _ => ih c.data)

theorem rootRouteUnits_named (tag : Point → ℕ) (r : Sentinels.Symbolic.Root) :
    rootRouteUnits (RecordKeys.Root.named tag r) = r.routeUnits := by
  cases r with
  | empty => rfl
  | live h t => exact treeRouteUnits_named tag h t

theorem treeValidKeys_named (tag : Point → ℕ) (h : ℕ) (t : Sentinels.Symbolic.Tree h) :
    ∀ u, u ∈ treeNodes h (RecordKeys.treeNamed tag h t) →
      u ∈ Sentinels.Symbolic.nodes h t := by
  rw [treeNodes_named]; exact fun _ h => h

/-- All keys appearing in a `RecordKeys.Tree h` are valid under `tag`. -/
def treeValidKeys (tag : Point → ℕ) : (h : ℕ) → RecordKeys.Tree h → Prop
  | 0, t => ∀ r ∈ t.2.origin, r.Valid tag
  | h + 1, t => pageValidKeys tag t.2.dir ∧ ∀ c ∈ pageItems t.2.dir, treeValidKeys tag h c.data

theorem treeValidKeys_of_named (tag : Point → ℕ) (h : ℕ) (t : Sentinels.Symbolic.Tree h) :
    treeValidKeys tag h (RecordKeys.treeNamed tag h t) := by
  induction h with
  | zero =>
    intro r hr
    cases hk : t.2 with
    | zero | bottom | top => simp [RecordKeys.treeNamed, hk, RecordKeys.Key.named, RecordKeys.Key.origin] at hr
    | crossing _ =>
      simp only [RecordKeys.treeNamed, hk, RecordKeys.Key.named, RecordKeys.Key.origin,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | succ h ih =>
    refine ⟨pageValidKeys_named tag _ t.2.dir, ?_⟩
    intro c hc
    simp only [RecordKeys.treeNamed, RecordKeys.Store.named, pageItems_named, List.mem_map] at hc
    obtain ⟨c0, _, rfl⟩ := hc
    exact ih c0.data

/-- Physical layout of a single directory node `u` in `owned`:
- `r = addr u` has `r[0]` = page root (or `.nil`), `r[3] = .nil`, `r[4]` = page arena head,
  `r[5] = .ptr (loExt u)`, `r[6] = .ptr (hiExt u)`, `r[7] = .scalar arity`,
  `r[8] = .ptr (c.nodes.address (.head u))`, `r[9] = .nil`, `r[11] = .nil`.
- `loExt u`, `hiExt u` store `KeyOwned12` for `lo`, `hi`.
- All three (`r`, `loExt u`, `hiExt u`) are outside `c.areaAll` and `fleetKeys`. -/
structure NodeAt12 (c : Registry.Native.Directory) (addr loExt hiExt : ℕ → ℕ)
    (tickets owned : Rows 12) (u : ℕ) (dirW pgArW : Word) (arity : ℕ) (lo hi : RecordKeys.Key) : Prop where
  hdr : ∃ row, owned.lookup (addr u) = some row ∧
    row 0 = dirW ∧ row 3 = .nil ∧ row 4 = pgArW ∧
    row 5 = .ptr (loExt u) ∧ row 6 = .ptr (hiExt u) ∧
    row 7 = .scalar (arity : ℝ) ∧ row 8 = .ptr (c.nodes.address (.head u)) ∧
    row 9 = .nil ∧ row 11 = .nil
  loKey : KeyOwned12 tickets owned (loExt u) lo
  hiKey : KeyOwned12 tickets owned (hiExt u) hi
  loNeHi : loExt u ≠ hiExt u
  loNeAddr : loExt u ≠ addr u
  hiNeAddr : hiExt u ≠ addr u

/-- Exact per-node physical ownership map: each node `u` owns `{addr u, loExt u, hiExt u}` plus
(for internal nodes) its `PageAt12` page subheap `pgMap u` with root `pgRoot u` and arena list `pgArena u`. -/
structure PageSlot where
  rows : Rows 12
  root : ℕ
  arenaW : Word
  arenaList : List ℕ

/-- Recursive physical representation of a `RecordKeys.Tree h` inside `owned`, with disjoint
`PageAt12` subheaps `pgSlot u` and exact `extents u` matching `RecordKeys.self`. -/
def TreeAt12 (c : Registry.Native.Directory) (addr loExt hiExt : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (tickets owned : Rows 12) (extents : ℕ → RecordKeys.Site) :
    (h : ℕ) → RecordKeys.Tree h → Prop
  | 0, t =>
    NodeAt12 c addr loExt hiExt tickets owned t.1 .nil .nil 0 t.2 t.2 ∧
    (pgSlot t.1).rows = ∅ ∧
    extents t.1 = RecordKeys.self 0 t
  | h + 1, t =>
    NodeAt12 c addr loExt hiExt tickets owned t.1 (.ptr (pgSlot t.1).root) (pgSlot t.1).arenaW
      t.2.arity t.2.dir.low t.2.dir.high ∧
    t.2.arity = (pageItems t.2.dir).length ∧
    extents t.1 = RecordKeys.self (h + 1) t ∧
    PageAt12 (fun child => addr (nodeId h child)) tickets (pgSlot t.1).rows t.2.dir
      (pgSlot t.1).root (pgSlot t.1).arenaW (pgSlot t.1).arenaList ∧
    (∀ i row, (pgSlot t.1).rows.lookup i = some row → owned.lookup i = some row) ∧
    (∀ ch ∈ pageItems t.2.dir,
      ch.lo = (RecordKeys.entry h ch.data).lo ∧
      ch.hi = (RecordKeys.entry h ch.data).hi ∧
      TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h ch.data)

theorem TreeAt12.mono {c addr loExt hiExt pgSlot tickets tickets' owned owned' extents}
    {h : ℕ} {t : RecordKeys.Tree h}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t)
    (htk : ∀ i r, tickets.lookup i = some r → tickets'.lookup i = some r)
    (hnode : ∀ u ∈ treeNodes h t,
      owned'.lookup (addr u) = owned.lookup (addr u) ∧
      owned'.lookup (loExt u) = owned.lookup (loExt u) ∧
      owned'.lookup (hiExt u) = owned.lookup (hiExt u) ∧
      ∀ i row, (pgSlot u).rows.lookup i = some row → owned'.lookup i = some row) :
    TreeAt12 c addr loExt hiExt pgSlot tickets' owned' extents h t := by
  induction h with
  | zero =>
    obtain ⟨hn, hpg, hext⟩ := ht
    obtain ⟨h1, h2, h3, _⟩ := hnode t.1 (.head _)
    obtain ⟨row, rd, rest⟩ := hn.hdr
    exact ⟨⟨⟨row, h1.trans rd, rest⟩, (hn.loKey.mono h2).mono_tickets htk,
      (hn.hiKey.mono h3).mono_tickets htk, hn.loNeHi, hn.loNeAddr, hn.hiNeAddr⟩, hpg, hext⟩
  | succ h ih =>
    obtain ⟨hn, har, hext, hpgAt, hpgSub, hch⟩ := ht
    obtain ⟨h1, h2, h3, h4⟩ := hnode t.1 (.head _)
    obtain ⟨row, rd, rest⟩ := hn.hdr
    refine ⟨⟨⟨row, h1.trans rd, rest⟩, (hn.loKey.mono h2).mono_tickets htk,
      (hn.hiKey.mono h3).mono_tickets htk, hn.loNeHi, hn.loNeAddr, hn.hiNeAddr⟩,
      har, hext,
      ⟨hpgAt.tree.mono_tickets htk, hpgAt.keys, hpgAt.nodup, hpgAt.spine, hpgAt.head⟩,
      h4, fun ch hchMem => ?_⟩
    obtain ⟨hlo, hhi, hsub⟩ := hch ch hchMem
    refine ⟨hlo, hhi, ih hsub (fun u hu => hnode u (.tail _ (List.mem_flatMap.mpr ⟨ch, hchMem, hu⟩)))⟩

/-- `TreeAt12` directly yields `VerticalPathMachine.Rep` on the 4-field projection `Barrier.projectN 8 owned`. -/
theorem TreeAt12.toVerticalRep {c addr loExt hiExt pgSlot tickets owned extents}
    {h : ℕ} {t : RecordKeys.Tree h}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t) :
    RecordKeys.VerticalPathMachine.Rep addr (Barrier.projectN 8 owned) h t := by
  induction h with
  | zero =>
    obtain ⟨hn, _, _⟩ := ht
    obtain ⟨row, rd, r0, _⟩ := hn.hdr
    refine ⟨Barrier.projectRow 8 row, ?_, ?_⟩
    · rw [Barrier.projectN_lookup, rd]; rfl
    · simp [Barrier.projectRow, r0]
  | succ h ih =>
    obtain ⟨hn, _, _, hpgAt, hpgSub, hch⟩ := ht
    obtain ⟨row, rd, r0, _⟩ := hn.hdr
    refine ⟨Barrier.projectRow 8 row, (pgSlot t.1).root, ?_, ?_, ?_, ?_⟩
    · rw [Barrier.projectN_lookup, rd]; rfl
    · simp [Barrier.projectRow, r0]
    · have hst := hpgAt.tree.toStored
      refine hst.mono (fun i r4 rd4 => ?_)
      rw [Barrier.projectN_lookup] at rd4 ⊢
      obtain ⟨r12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd4
      rw [hpgSub i r12 rd12]; rfl
    · intro x
      have hselMem : ∃ ch ∈ pageItems t.2.dir, ch.data = (RecordKeys.QueryPageMachine.selected (↑x) t.2.dir).ret.data := by
        have aux : ∀ (p : RecordKeys.Page (RecordKeys.Tree h)) (y : WithTop ℝ),
            ∃ ch ∈ pageItems p, ch.data = (RecordKeys.QueryPageMachine.selected y p).ret.data := by
          intro p y
          induction p with
          | tip e =>
            exact ⟨e, List.mem_singleton.mpr rfl, rfl⟩
          | fork _ _ _ _ l r il ir =>
            simp only [RecordKeys.QueryPageMachine.selected, RecordKeys.QueryPageMachine.directory,
              IntervalTree.BTree.Addressed.DirectoryMachine.selectChild,
              IntervalTree.BTree.Addressed.branch, pageItems]
            split
            · obtain ⟨ch, hm, heq⟩ := il
              exact ⟨ch, List.mem_append_left _ hm, heq⟩
            · obtain ⟨ch, hm, heq⟩ := ir
              exact ⟨ch, List.mem_append_right _ hm, heq⟩
        exact aux t.2.dir (↑x)
      obtain ⟨ch, hchM, hchEq⟩ := hselMem
      rw [← hchEq]
      exact ih (hch ch hchM).2.2

/-- Total page rows owned by a `TreeAt12` is bounded by `treeRouteUnits h t`. -/
theorem TreeAt12.pages_card_le {c addr loExt hiExt pgSlot tickets owned extents}
    {h : ℕ} {t : RecordKeys.Tree h}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t)
    (hnd : (treeNodes h t).Nodup) :
    (∑ u ∈ (treeNodes h t).toFinset, (7 + (pgSlot u).rows.keys.card)) ≤ treeRouteUnits h t := by
  induction h with
  | zero =>
    obtain ⟨_, hpg, _⟩ := ht
    simp [treeNodes, treeRouteUnits, hpg]
  | succ h ih =>
    obtain ⟨_, _, _, hpgAt, _, hch⟩ := ht
    simp only [treeNodes, List.toFinset_cons] at hnd ⊢
    obtain ⟨htNotIn, hflatNd⟩ := List.nodup_cons.mp hnd
    have hnotMem : t.1 ∉ ((pageItems t.2.dir).flatMap (fun c => treeNodes h c.data)).toFinset := by
      simpa using htNotIn
    rw [Finset.sum_insert hnotMem]
    have hself : 7 + (pgSlot t.1).rows.keys.card ≤ 18 + pageDirUnits t.2.dir := by
      have := hpgAt.card_le; omega
    have hrest :
        (∑ u ∈ ((pageItems t.2.dir).flatMap (fun c => treeNodes h c.data)).toFinset,
          (7 + (pgSlot u).rows.keys.card)) ≤
        ((pageItems t.2.dir).map (fun c => treeRouteUnits h c.data)).sum := by
      have aux : ∀ (xs : List (RecordKeys.Item (RecordKeys.Tree h))),
          (∀ ch ∈ xs, TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h ch.data) →
          (xs.flatMap (fun c => treeNodes h c.data)).Nodup →
          (∑ u ∈ (xs.flatMap (fun c => treeNodes h c.data)).toFinset,
            (7 + (pgSlot u).rows.keys.card)) ≤
          (xs.map (fun c => treeRouteUnits h c.data)).sum := by
        intro xs
        induction xs with
        | nil => intro _ _; simp
        | cons ch rest ihr =>
          intro hxs hndXs
          simp only [List.flatMap_cons, List.toFinset_append, List.map_cons, List.sum_cons] at hndXs ⊢
          have hndSplit := List.nodup_append.mp hndXs
          have hdis : Disjoint (treeNodes h ch.data).toFinset (rest.flatMap (fun c => treeNodes h c.data)).toFinset := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact hndSplit.2.2 u (List.mem_toFinset.mp hu1) u (List.mem_toFinset.mp hu2) rfl
          rw [Finset.sum_union hdis]
          have h1 := ih (hxs ch (.head _)) hndSplit.1
          have h2 := ihr (fun c hc => hxs c (.tail _ hc)) hndSplit.2.1
          omega
      exact aux (pageItems t.2.dir) (fun ch hm => (hch ch hm).2.2) hflatNd
    simp only [treeRouteUnits]
    omega

/-- Helper: every node id `u` in `t` has `NodeAt12` and `extents u = self ...`. -/
theorem TreeAt12.node_mem {c addr loExt hiExt pgSlot tickets owned extents}
    {h : ℕ} {t : RecordKeys.Tree h}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t)
    {u : ℕ} (hu : u ∈ treeNodes h t) :
    ∃ dirW pgArW arity lo hi,
      NodeAt12 c addr loExt hiExt tickets owned u dirW pgArW arity lo hi ∧
      (extents u).addr = u ∧ (extents u).lo = lo ∧ (extents u).hi = hi := by
  induction h with
  | zero =>
    simp only [treeNodes, List.mem_singleton] at hu
    subst hu
    obtain ⟨hn, _, hext⟩ := ht
    exact ⟨.nil, .nil, 0, t.2, t.2, hn, by simp [hext, RecordKeys.self, RecordKeys.entry],
      by simp [hext, RecordKeys.self, RecordKeys.entry], by simp [hext, RecordKeys.self, RecordKeys.entry]⟩
  | succ h ih =>
    obtain ⟨hn, _, hext, _, _, hch⟩ := ht
    rcases List.mem_cons.mp hu with rfl | hrest
    · exact ⟨.ptr (pgSlot t.1).root, (pgSlot t.1).arenaW, t.2.arity, t.2.dir.low, t.2.dir.high, hn,
        by simp [hext, RecordKeys.self, RecordKeys.entry],
        by simp [hext, RecordKeys.self, RecordKeys.entry],
        by simp [hext, RecordKeys.self, RecordKeys.entry]⟩
    · obtain ⟨ch, hchMem, huCh⟩ := List.mem_flatMap.mp hrest
      exact ih (hch ch hchMem).2.2 huCh

/-- Every `RecordKeys.Root` represented inside `owned`. -/
def RootAt12 (c : Registry.Native.Directory) (addr loExt hiExt : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (tickets owned : Rows 12) (extents : ℕ → RecordKeys.Site)
    (rootW : Word) : RecordKeys.Root → Prop
  | .empty => rootW = .nil
  | .live h t =>
    rootW = .ptr (addr (nodeId h t)) ∧
    TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t

theorem RootAt12.toDirectory {c addr loExt hiExt pgSlot tickets owned extents rootW r}
    (hr : RootAt12 c addr loExt hiExt pgSlot tickets owned extents rootW r) :
    ChartIndex.Directory addr (Barrier.projectN 8 owned) rootW r := by
  cases r with
  | empty => exact hr
  | live h t => exact ⟨hr.1, hr.2.toVerticalRep⟩

end TreeRep

/-! ### 2. Full Navigation + Bucket Representation (`NavRep S`) -/

section NavState
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- All keys in `owned` owned by a single directory node `u` (outside its Registry head & Fleet). -/
def nodeOwnKeys (addr loExt hiExt : ℕ → ℕ) (pgSlot : ℕ → PageSlot) (u : ℕ) : Finset ℕ :=
  {addr u, loExt u, hiExt u} ∪ (pgSlot u).rows.keys

/-- All non-fleet, non-ticket keys owned by the interval tree + registry + bounds. -/
def navStructKeys (c : Registry.Native.Directory) (addr loExt hiExt loBnd hiBnd : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (nodes : List ℕ) (lineSet : Finset ℕ) : Finset ℕ :=
  (nodes.toFinset.biUnion (nodeOwnKeys addr loExt hiExt pgSlot)) ∪
  (lineSet.biUnion (fun i => {loBnd i, hiBnd i})) ∪
  (c.nodes.live.biUnion (fun ref =>
    {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref}))

/-- Unified 12-field representation of a polymorphic interval-tree + bucket state
`m : RecordKeys.Mutable V` over ANY `S : PhysSecondary hp X`.

All components live inside ONE unified 12-field subheap `owned`:
- `tickets` (`TicketTree` rows, disjoint from `navStructKeys` and `fleetKeys`);
- `BucketRep S` (Registry in `fields 0..5` + `FleetRep S` at `resSet = nodes.image addr`);
- `RootAt12` (directory nodes, permanent extent keys, and per-node `PageAt12` pages);
- Permanent per-line bound keys `(loBnd i, hiBnd i)` linked from `lPtr[6..7]` for all `i ∈ lineSet`;
- Epoch-wide arena chains `nodeArena` (through `r[10]`) and `lineArena` (through `lPtr[10]`) for
  100% leak-free `.release` teardown on epoch clear. -/
structure NavRep (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (point : ℕ → Point) (tag : Point → ℕ)
    (tickets owned : Rows 12) (resSet lineSet : Finset ℕ) (slot : ℕ → Slot S)
    (rootW nodeArW lineArW : Word) (nodeOrder lineOrder : List ℕ)
    (m : RecordKeys.Mutable V) : Prop where
  bkt : BucketRep S c e addr point owned resSet slot m.db
  tree : RootAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents rootW m.tree.root
  nodesNd : (rootNodes m.tree.root).Nodup
  nodesFresh : ∀ u ∈ rootNodes m.tree.root, u < m.tree.fresh
  resEq : resSet = (rootNodes m.tree.root).toFinset.image addr
  liveHeads : ∀ u, Incidence.Ref.head u ∈ c.nodes.live ↔ u ∈ rootNodes m.tree.root
  liveLines : ∀ i, Incidence.Ref.line i ∈ c.nodes.live ↔ i ∈ lineSet
  ticketsSub : ∀ i row, tickets.lookup i = some row → owned.lookup i = some row
  ticketsDisjFleet : Disjoint tickets.keys (fleetKeys resSet slot)
  ticketsDisjStruct : Disjoint tickets.keys
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet)
  structDisjFleet : Disjoint
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet)
    (fleetKeys resSet slot)
  ownedPartition : owned.keys \ fleetKeys resSet slot =
    tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet
  /-- Pairwise disjointness among node slots, bound keys, and registry rows. -/
  nodeOwnDisj : ∀ u ∈ rootNodes m.tree.root, ∀ v ∈ rootNodes m.tree.root, u ≠ v →
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) (nodeOwnKeys addr loExt hiExt pgSlot v)
  nodePageDisjHdr : ∀ u ∈ rootNodes m.tree.root,
    Disjoint {addr u, loExt u, hiExt u} (pgSlot u).rows.keys
  nodeDisjBnd : ∀ u ∈ rootNodes m.tree.root, ∀ i ∈ lineSet,
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) {loBnd i, hiBnd i}
  bndDisj : ∀ i ∈ lineSet, ∀ j ∈ lineSet, i ≠ j →
    Disjoint ({loBnd i, hiBnd i} : Finset ℕ) ({loBnd j, hiBnd j} : Finset ℕ)
  bndDistinct : ∀ i ∈ lineSet, loBnd i ≠ hiBnd i
  nodeDisjReg : ∀ u ∈ rootNodes m.tree.root, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ nodeOwnKeys addr loExt hiExt pgSlot u
  bndDisjReg : ∀ i ∈ lineSet, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ ({loBnd i, hiBnd i} : Finset ℕ)
  /-- Line descriptor extra fields `6..7` store permanent bound keys, and `tkAddr i` links to `lPtr` in field `6`. -/
  lineBounds : ∀ i ∈ lineSet,
    (∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
      lRow 6 = .ptr (loBnd i) ∧ lRow 7 = .ptr (hiBnd i)) ∧
    KeyOwned12 tickets owned (loBnd i) (m.bounds i).1 ∧
    KeyOwned12 tickets owned (hiBnd i) (m.bounds i).2 ∧
    PointAt12 tickets (tkAddr i) (RecordKeys.Row.ofPoint tag (point i)) ∧
    (∃ tkRow, owned.lookup (tkAddr i) = some tkRow ∧ tkRow 6 = .ptr (c.nodes.address (.line i)))
  /-- Epoch-wide arena chains for 100% real `.release` teardown. -/
  nodeOrderPerm : nodeOrder.Nodup ∧ nodeOrder.toFinset = (rootNodes m.tree.root).toFinset
  nodeSpine : Arena.SpineAt (F := 10) 10 owned (nodeOrder.map addr)
  nodeArHead : nodeArW = Arena.front (nodeOrder.map addr) .nil
  lineOrderPerm : lineOrder.Nodup ∧ lineOrder.toFinset = lineSet
  lineSpine : Arena.SpineAt (F := 10) 10 owned (lineOrder.map (fun i => c.nodes.address (.line i)))
  lineArHead : lineArW = Arena.front (lineOrder.map (fun i => c.nodes.address (.line i))) .nil
  freshEmpty : ∀ u, u ∉ rootNodes m.tree.root → m.db.heaps u = SecondaryStore.empty hp.toVerticalHeap

/-- Direct 5-line proof of `ChartIndex.Closed` on the 4-field query projection from `BucketRep.closed6`. -/
theorem NavRep.closed_root {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) :
    ChartIndex.Closed (Barrier.projectN 8 owned) rootW := by
  refine ⟨owned.keys, by rw [Barrier.projectN_keys], ?_, ?_⟩
  · cases hrt : m.tree.root with
    | empty =>
      have := hn.tree; rw [hrt] at this; rw [this]; intro _ h; cases h
    | live h t =>
      have := hn.tree; rw [hrt] at this
      rw [this.1]
      intro a ha; cases ha
      have hu : nodeId h t ∈ rootNodes (.live h t) := by
        cases h <;> simp [rootNodes, treeNodes, nodeId]
      have hres : addr (nodeId h t) ∈ resSet := by
        rw [hn.resEq, hrt]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
      obtain ⟨_, _, ⟨rRow, rRd, _⟩, _⟩ := S.header_mem (hn.bkt.fleet.slots _ hres)
      exact Finmap.mem_of_lookup_eq_some rRd
  · intro i _ row4 rd4 j a hptr
    rw [Barrier.projectN_lookup] at rd4
    obtain ⟨row12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd4
    have h6 : row12 (Fin.castAdd 6 (Fin.castAdd 2 j)) = .ptr a := by
      have hidx : Fin.castAdd 6 (Fin.castAdd 2 j) = Fin.castAdd 8 j := Fin.ext rfl
      rw [hidx]; simpa [Barrier.projectRow] using hptr
    exact hn.bkt.closed6 i row12 rd12 (Fin.castAdd 2 j) a h6

/-- Direct bridge from `NavRep S` to `ChartIndex.Layer (derefIndex X)` for Round 1 & Round 2 queries! -/
theorem NavRep.toLayer {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder}
    {j : ℕ} {B : Finset Point} {epoch : Sentinels.Symbolic.Mutable V}
    (geom : QueryRep j hp.toVerticalHeap B tag epoch)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder
      (RecordKeys.Mutable.named tag epoch)) :
    ChartIndex.Layer (derefIndex X) j epoch tag (Barrier.projectN 8 owned) rootW := by
  let res : ℕ → Finset Point := fun a =>
    if h : ∃ u ∈ epoch.tree.root.nodes, addr u = a then BucketMemory.contents epoch.db h.choose else ∅
  refine ChartIndex.Layer.of_nodes geom hn.tree.toDirectory res ?_
  intro u hu
  have huR : u ∈ rootNodes (RecordKeys.Root.named tag epoch.tree.root) := by
    rwa [rootNodes_named]
  have huLive : Incidence.Ref.head u ∈ c.nodes.live := (hn.liveHeads u).mpr huR
  obtain ⟨hrIn, _, hmod, hpts, _⟩ := hn.bkt.pages u huLive
  have hresEq : res (addr u) = BucketMemory.contents epoch.db u := by
    have hex : ∃ v ∈ epoch.tree.root.nodes, addr v = addr u := ⟨u, hu, rfl⟩
    simp only [res, dite_eq_left hex]
    have hvLive : Incidence.Ref.head hex.choose ∈ c.nodes.live :=
      (hn.liveHeads _).mpr (show hex.choose ∈ rootNodes (RecordKeys.Root.named tag epoch.tree.root) by
        rw [rootNodes_named]; exact hex.choose_spec.1)
    have hEq : hex.choose = u := hn.bkt.pageInj _ u hvLive huLive hex.choose_spec.2
    rw [hEq]
  refine ⟨hresEq, ?_⟩
  obtain ⟨_, _, ⟨rRow, rRd, r1, _⟩, ⟨aRow, aRd, _, hXAt⟩⟩ := S.header_mem (hn.bkt.fleet.slots (addr u) hrIn)
  have hkeep : RecordKeys.VerticalPathMachine.Kept
      (Barrier.projectN 8 (slot (addr u)).owned) (Barrier.projectN 8 owned) := fun i row4 rd4 => by
    rw [Barrier.projectN_lookup] at rd4 ⊢
    obtain ⟨row12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd4
    rw [hn.bkt.fleet.sub (addr u) hrIn i row12 rd12]; rfl
  refine ⟨Barrier.projectRow 8 rRow, by rw [Barrier.projectN_lookup, rRd]; rfl,
    (slot (addr u)).header, Barrier.projectRow 8 aRow, ?_, ?_, ?_⟩
  · simp [Barrier.projectRow, r1]
  · rw [Barrier.projectN_lookup, hn.bkt.fleet.sub (addr u) hrIn _ aRow aRd]; rfl
  · change X.At (Barrier.projectN 8 owned) (aRow 0) (epoch.db.heaps u).heap (res (addr u))
    have hmod' : S.model (slot (addr u)).state = (epoch.db.heaps u).heap := hmod
    have hpts' : S.points (slot (addr u)).state = BucketMemory.contents epoch.db u := hpts
    rw [hresEq, ← hmod', ← hpts']
    exact X.mono hXAt hkeep

/-- Exact live non-fleet space bound: `nonFleet owned resSet slot` is bounded directly by
`tickets.keys.card + 6 * lineSet.card + rootRouteUnits m.tree.root`. -/
theorem NavRep.nonFleet_le {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) :
    nonFleet owned resSet slot ≤
      tickets.keys.card + 6 * lineSet.card + rootRouteUnits m.tree.root := by
  rw [nonFleet, hn.ownedPartition]
  have h1 : (tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet).card ≤
      tickets.keys.card + (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet).card :=
    Finset.card_union_le ..
  have hstruct :
      (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet).card ≤
        (∑ u ∈ (rootNodes m.tree.root).toFinset, (3 + (pgSlot u).rows.keys.card)) +
        2 * lineSet.card +
        4 * (rootNodes m.tree.root).toFinset.card +
        4 * lineSet.card := by
    unfold navStructKeys
    have hu1 := Finset.card_union_le
      ((rootNodes m.tree.root).toFinset.biUnion (nodeOwnKeys addr loExt hiExt pgSlot) ∪
        lineSet.biUnion (fun i => {loBnd i, hiBnd i}))
      (c.nodes.live.biUnion (fun ref =>
        {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref}))
    have hu2 := Finset.card_union_le
      ((rootNodes m.tree.root).toFinset.biUnion (nodeOwnKeys addr loExt hiExt pgSlot))
      (lineSet.biUnion (fun i => {loBnd i, hiBnd i}))
    have hb1 : ((rootNodes m.tree.root).toFinset.biUnion (nodeOwnKeys addr loExt hiExt pgSlot)).card ≤
        ∑ u ∈ (rootNodes m.tree.root).toFinset, (3 + (pgSlot u).rows.keys.card) := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun u _ => ?_)
      unfold nodeOwnKeys
      have hc1 := Finset.card_union_le ({addr u, loExt u, hiExt u} : Finset ℕ) (pgSlot u).rows.keys
      have hc2 : ({addr u, loExt u, hiExt u} : Finset ℕ).card ≤ 3 := by
        exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
      omega
    have hb2 : (lineSet.biUnion (fun i => ({loBnd i, hiBnd i} : Finset ℕ))).card ≤ 2 * lineSet.card := by
      calc (lineSet.biUnion (fun i => ({loBnd i, hiBnd i} : Finset ℕ))).card
          ≤ ∑ i ∈ lineSet, ({loBnd i, hiBnd i} : Finset ℕ).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ lineSet, 2 := Finset.sum_le_sum fun i _ => (Finset.card_insert_le ..).trans (by simp)
        _ = 2 * lineSet.card := by simp [Nat.mul_comm]
    have hb3 : (c.nodes.live.biUnion (fun ref =>
        ({c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref} : Finset ℕ))).card ≤
        4 * (rootNodes m.tree.root).toFinset.card + 4 * lineSet.card := by
      have hsub : c.nodes.live ⊆
          (rootNodes m.tree.root).toFinset.image Incidence.Ref.head ∪
          lineSet.image Incidence.Ref.line := by
        intro ref href
        cases ref with
        | head u =>
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ((hn.liveHeads u).mp href)))
        | line i =>
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((hn.liveLines i).mp href))
      have hcardLive : c.nodes.live.card ≤ (rootNodes m.tree.root).toFinset.card + lineSet.card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
      calc _ ≤ ∑ ref ∈ c.nodes.live, ({c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref} : Finset ℕ).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ref ∈ c.nodes.live, 4 := Finset.sum_le_sum fun _ _ =>
            (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
              (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))))
        _ = 4 * c.nodes.live.card := by simp [Nat.mul_comm]
        _ ≤ 4 * (rootNodes m.tree.root).toFinset.card + 4 * lineSet.card := by omega
    omega
  have hsum7 : (∑ u ∈ (rootNodes m.tree.root).toFinset, (3 + (pgSlot u).rows.keys.card)) +
      4 * (rootNodes m.tree.root).toFinset.card =
      ∑ u ∈ (rootNodes m.tree.root).toFinset, (7 + (pgSlot u).rows.keys.card) := by
    have h4 : 4 * (rootNodes m.tree.root).toFinset.card = ∑ _u ∈ (rootNodes m.tree.root).toFinset, 4 := by
      simp [Nat.mul_comm]
    rw [h4, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by omega
  have hroute : ∑ u ∈ (rootNodes m.tree.root).toFinset, (7 + (pgSlot u).rows.keys.card) ≤
      rootRouteUnits m.tree.root := by
    cases hrt : m.tree.root with
    | empty => simp [rootNodes, rootRouteUnits]
    | live h t =>
      have ht := hn.tree; rw [hrt] at ht
      have hnd := hn.nodesNd; rw [hrt] at hnd
      exact ht.2.pages_card_le hnd
  omega

/-- Every `PolyFleet` operation preserves `NavRep S` in ONE step via `NonFleetKept`! -/
theorem NavRep.after_fleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned owned' resSet lineSet
      slot slot' rootW nodeArW lineArW nodeOrder lineOrder m db'}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hbkt' : BucketRep S c e addr point owned' resSet slot' db')
    (hkept : NonFleetKept c resSet slot slot' owned owned')
    (hfresh' : ∀ u, u ∉ rootNodes m.tree.root → db'.heaps u = SecondaryStore.empty hp.toVerticalHeap) :
    NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
      resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder { m with db := db' } := by
  have hnotArea_of_notLoc : ∀ j, (∀ k ref, ref ∈ c.nodes.live → j ≠ c.link k ref) → j ∉ c.areaAll := by
    intro j hne hm
    simp only [Registry.Native.Directory.areaAll, Registry.Native.Directory.area,
      Finset.mem_union, Finset.mem_image] at hm
    rcases hm with (⟨r, hr, eq⟩ | ⟨r, hr, eq⟩) | ⟨r, hr, eq⟩
    · exact hne .actual r hr eq.symm
    · exact hne .canonical r hr eq.symm
    · exact hne .settled r hr eq.symm
  have hnotArea_desc : ∀ ref ∈ c.nodes.live, c.nodes.address ref ∉ c.areaAll := fun ref href =>
    hnotArea_of_notLoc (c.nodes.address ref) (fun k ref' href' eq =>
      Finset.disjoint_left.mp (c.separate k) (Finset.mem_image_of_mem _ href)
        (eq ▸ Finset.mem_image_of_mem _ href'))
  have hnotArea_node : ∀ u ∈ rootNodes m.tree.root, ∀ j ∈ nodeOwnKeys addr loExt hiExt pgSlot u,
      j ∉ c.areaAll := fun u hu j hj =>
    hnotArea_of_notLoc j (fun k ref href eq =>
      hn.nodeDisjReg u hu (some k) ref href (by change c.link k ref ∈ _; rw [← eq]; exact hj))
  have hnotArea_bnd : ∀ i ∈ lineSet, ∀ j ∈ ({loBnd i, hiBnd i} : Finset ℕ),
      j ∉ c.areaAll := fun i hi j hj =>
    hnotArea_of_notLoc j (fun k ref href eq =>
      hn.bndDisjReg i hi (some k) ref href (by change c.link k ref ∈ _; rw [← eq]; exact hj))
  have hnotArea_tk : ∀ j ∈ tickets.keys, j ∉ c.areaAll := fun j hj =>
    hnotArea_of_notLoc j (fun k ref href eq => by
      have hm : j ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet := by
        unfold navStructKeys
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ref, href, by cases k <;> simp [eq]⟩)
      exact Finset.disjoint_left.mp hn.ticketsDisjStruct hj hm)
  have hmemNF : ∀ j, j ∈ tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet →
      j ∈ owned.keys \ fleetKeys resSet slot := fun j hj => hn.ownedPartition.symm ▸ hj
  have hlookup_node : ∀ u ∈ rootNodes m.tree.root, ∀ j ∈ nodeOwnKeys addr loExt hiExt pgSlot u,
      owned'.lookup j = owned.lookup j := fun u hu j hj =>
    hkept.lookup_eq j (hmemNF j (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, hj⟩)))))
      (hnotArea_node u hu j hj)
  have hlookup_bnd : ∀ i ∈ lineSet, ∀ j ∈ ({loBnd i, hiBnd i} : Finset ℕ),
      owned'.lookup j = owned.lookup j := fun i hi j hj =>
    hkept.lookup_eq j (hmemNF j (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)))))
      (hnotArea_bnd i hi j hj)
  have hlookup_tk : ∀ j ∈ tickets.keys, owned'.lookup j = owned.lookup j := fun j hj =>
    hkept.lookup_eq j (hmemNF j (Finset.mem_union_left _ hj)) (hnotArea_tk j hj)
  have hlookup_desc : ∀ ref ∈ c.nodes.live, owned'.lookup (c.nodes.address ref) = owned.lookup (c.nodes.address ref) :=
    fun ref href =>
      hkept.lookup_eq _ (hmemNF _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨ref, href, by simp⟩)))) (hnotArea_desc ref href)
  have htree' : RootAt12 c addr loExt hiExt pgSlot tickets owned' m.tree.extents rootW m.tree.root := by
    cases hrt : m.tree.root with
    | empty => have := hn.tree; rw [hrt] at this; exact this
    | live h t =>
      have ht := hn.tree; rw [hrt] at ht
      refine ⟨ht.1, ht.2.mono (fun _ _ h => h) (fun u hu => ?_)⟩
      have huR : u ∈ rootNodes m.tree.root := by rw [hrt]; exact hu
      refine ⟨hlookup_node u huR (addr u) (by simp [nodeOwnKeys]),
        hlookup_node u huR (loExt u) (by simp [nodeOwnKeys]),
        hlookup_node u huR (hiExt u) (by simp [nodeOwnKeys]),
        fun i row rd => ?_⟩
      rw [hlookup_node u huR i (Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some rd))]
      -- lookup in owned
      have hpgMem : i ∈ (pgSlot u).rows.keys := Finmap.mem_of_lookup_eq_some rd
      -- extract original lookup via `TreeAt12`
      have aux : ∀ {h0 : ℕ} {t0 : RecordKeys.Tree h0},
          TreeAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents h0 t0 →
          u ∈ treeNodes h0 t0 → owned.lookup i = some row := by
        intro h0 t0
        induction h0 with
        | zero =>
          rintro ⟨_, hpg0, _⟩ hu0
          simp only [treeNodes, List.mem_singleton] at hu0
          subst hu0; rw [hpg0] at rd; simp at rd
        | succ h0 ih0 =>
          rintro ⟨_, _, _, _, hpgSub0, hch0⟩ hu0
          rcases List.mem_cons.mp hu0 with rfl | hrest
          · exact hpgSub0 i row rd
          · obtain ⟨ch, hchM, huCh⟩ := List.mem_flatMap.mp hrest
            exact ih0 (hch0 ch hchM).2.2 huCh
      exact aux ht.2 hu
  have hpart' : owned'.keys \ fleetKeys resSet slot' =
      tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
    hkept.keys_eq.trans hn.ownedPartition
  have hdisjTkFl' : Disjoint tickets.keys (fleetKeys resSet slot') := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hm : j ∈ owned'.keys \ fleetKeys resSet slot' := hpart'.symm ▸ Finset.mem_union_left _ hj1
    exact (Finset.mem_sdiff.mp hm).2 hj2
  have hdisjStFl' : Disjoint
      (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet)
      (fleetKeys resSet slot') := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hm : j ∈ owned'.keys \ fleetKeys resSet slot' := hpart'.symm ▸ Finset.mem_union_right _ hj1
    exact (Finset.mem_sdiff.mp hm).2 hj2
  refine ⟨hbkt', htree', hn.nodesNd, hn.nodesFresh, hn.resEq, hn.liveHeads, hn.liveLines,
    fun i row rd => (hlookup_tk i (Finmap.mem_of_lookup_eq_some rd)).trans (hn.ticketsSub i row rd),
    hdisjTkFl', hn.ticketsDisjStruct, hdisjStFl', hpart',
    hn.nodeOwnDisj, hn.nodePageDisjHdr, hn.nodeDisjBnd, hn.bndDisj, hn.bndDistinct,
    hn.nodeDisjReg, hn.bndDisjReg, ?_, hn.nodeOrderPerm, ?_, hn.nodeArHead, hn.lineOrderPerm, ?_, hn.lineArHead, hfresh'⟩
  · intro i hi
    obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hpt, ⟨tkRow, tkRd, tk6⟩⟩ := hn.lineBounds i hi
    have hiLive : Incidence.Ref.line i ∈ c.nodes.live := (hn.liveLines i).mpr hi
    have htkMem : tkAddr i ∈ tickets.keys := by
      obtain ⟨r0, rd0, _⟩ := hpt; exact Finmap.mem_of_lookup_eq_some rd0
    exact ⟨⟨lRow, (hlookup_desc (.line i) hiLive).trans lRd, l6, l7⟩,
      hloB.mono (hlookup_bnd i hi (loBnd i) (by simp)),
      hhiB.mono (hlookup_bnd i hi (hiBnd i) (by simp)),
      hpt, ⟨tkRow, (hlookup_tk (tkAddr i) htkMem).trans tkRd, tk6⟩⟩
  · have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = owned.lookup x) →
        Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro heq ⟨⟨r, rd, h10⟩, tail⟩
        exact ⟨⟨r, (heq x (.head _)).trans rd, h10⟩, ih (fun y hy => heq y (.tail _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hn.nodeSpine
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have huR : u ∈ rootNodes m.tree.root := List.mem_toFinset.mp (hn.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hu)
    exact hlookup_node u huR (addr u) (by simp [nodeOwnKeys])
  · have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = owned.lookup x) →
        Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro heq ⟨⟨r, rd, h10⟩, tail⟩
        exact ⟨⟨r, (heq x (.head _)).trans rd, h10⟩, ih (fun y hy => heq y (.tail _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hn.lineSpine
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiL : i ∈ lineSet := hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
    exact hlookup_desc (.line i) ((hn.liveLines i).mpr hiL)

/-- Empty `NavRep S` for an initial empty epoch with `tickets` already allocated. -/
theorem NavRep.empty (S : PhysSecondary hp X)
    {point : ℕ → Point} {tag : Point → ℕ} {tickets : Rows 12}
    (htkClosed6 : ∀ j row, tickets.lookup j = some row →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a → a ∈ tickets.keys) :
    NavRep S Registry.Native.emptyDirectory Registry.Native.emptyExtra
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => ⟨∅, 0, .nil, []⟩) point tag tickets tickets ∅ ∅
      (fun _ => ⟨0, S.emptyState, ∅⟩) .nil .nil .nil [] []
      (RecordKeys.empty hp.toVerticalHeap) := by
  obtain ⟨hreg, hcl⟩ := Registry.Native.empty_rep (Barrier.projectN 6 tickets)
  have hstructEmpty :
      navStructKeys Registry.Native.emptyDirectory (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => ⟨∅, 0, .nil, []⟩) [] ∅ = ∅ := by
    simp [navStructKeys, Registry.Native.emptyDirectory, Registry.Native.directory]
  have hflEmpty : fleetKeys (S := S) ∅ (fun _ => ⟨0, S.emptyState, ∅⟩) = ∅ := by simp [fleetKeys]
  have hrootEmpty : rootNodes (RecordKeys.empty hp.toVerticalHeap).tree.root = [] := rfl
  refine ⟨⟨hreg, hcl, by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
      FleetRep.empty S tickets _,
      by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
      by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
      by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
      by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
      by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
      by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
      fun j row rd _ f a hf => .inl (by rw [hflEmpty, Finset.sdiff_empty]; exact htkClosed6 j row rd f a hf)⟩,
    rfl, List.nodup_nil, by simp [hrootEmpty], by simp [hrootEmpty],
    by simp [hrootEmpty, Registry.Native.emptyDirectory, Registry.Native.directory],
    by simp [Registry.Native.emptyDirectory, Registry.Native.directory],
    fun _ _ h => h, by simp [hflEmpty], by simp [hrootEmpty, hstructEmpty], by simp [hrootEmpty, hstructEmpty],
    by simp [hrootEmpty, hflEmpty, hstructEmpty],
    by simp [hrootEmpty], by simp [hrootEmpty], by simp [hrootEmpty], by simp, by simp,
    by simp [hrootEmpty], by simp, by simp,
    ⟨List.nodup_nil, by simp [hrootEmpty]⟩, trivial, rfl,
    ⟨List.nodup_nil, by simp⟩, trivial, rfl, fun _ _ => rfl⟩

end NavState

/-! ### 3. Node & Line Allocation (`allocDirNode`, `allocLineRec`) -/

section Alloc
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Copy key fields `(0, 1, 2, 4, 5)` from `src` to `dst` (preserving `dst[3, 6..11]`).
Used both for initializing fresh extent/bound key cells and for in-place extent/bound updates. -/
def copyKeyFields (S : PhysSecondary hp X) (src dst tmp : Fin (NavRegs S)) : Script (NavRegs S) 12 :=
  ops [.read src 0 tmp, .write dst 0 tmp,
       .read src 1 tmp, .write dst 1 tmp,
       .read src 2 tmp, .write dst 2 tmp,
       .read src 4 tmp, .write dst 4 tmp,
       .read src 5 tmp, .write dst 5 tmp]

/-- Write `Key.zero` fields `(0 := 0, 1 := nil, 2 := nil, 4 := 0, 5 := 1)` into `dst` (preserving `dst[3, 6..11]`). -/
def writeZeroKey (S : PhysSecondary hp X) (dst tmp : Fin (NavRegs S)) : Script (NavRegs S) 12 :=
  ops [.assignment (.constant 0 tmp), .write dst 0 tmp,
       .assignment (.clear tmp), .write dst 1 tmp, .write dst 2 tmp,
       .assignment (.constant 0 tmp), .write dst 4 tmp,
       .assignment (.constant 1 tmp), .write dst 5 tmp]

/-- Copy key fields `(0, 1, 2, 4, 5)` from a `KeyOwned12` source row into an existing key row `aDst`. -/
theorem copyKeyFields_owned_exec (S : PhysSecondary hp X) (src dst tmp : Fin (NavRegs S))
    (hneST : src ≠ tmp) (hneDT : dst ≠ tmp)
    (s : Store (NavRegs S) 12) {tickets : Rows 12} {aSrc aDst : ℕ} {k : RecordKeys.Key}
    {rowDst : Fin 12 → Word}
    (hsrc : s.reg src = .ptr aSrc) (hdst : s.reg dst = .ptr aDst)
    (hkSrc : KeyOwned12 tickets s.heap aSrc k)
    (hrDst : s.heap.lookup aDst = some rowDst)
    (hd3 : rowDst 3 = .nil) (hd6 : rowDst 6 = .nil) (hd7 : rowDst 7 = .nil)
    (hd8 : rowDst 8 = .nil) (hd9 : rowDst 9 = .nil) (hd11 : rowDst 11 = .nil)
    (hneAD : aSrc ≠ aDst) :
    ∃ rowNew, (copyKeyFields S src dst tmp).exec s =
        some ⟨Function.update s.reg tmp (rowNew 5), s.heap.insert aDst rowNew⟩ ∧
      KeyOwned12 tickets (s.heap.insert aDst rowNew) aDst k ∧
      rowNew 10 = rowDst 10 ∧
      (∀ f : Fin 12, f ≠ 0 → f ≠ 1 → f ≠ 2 → f ≠ 4 → f ≠ 5 → rowNew f = rowDst f) := by
  obtain ⟨rS, rdS, hs0, _, hs4, hs5, _, _, _, _, _, hsRest⟩ := hkSrc
  let r1 := Function.update rowDst 0 (rS 0)
  let r2 := Function.update r1 1 (rS 1)
  let r3 := Function.update r2 2 (rS 2)
  let r4 := Function.update r3 4 (rS 4)
  let r5 := Function.update r4 5 (rS 5)
  have hr5_0 : r5 0 = rS 0 := by simp [r5, r4, r3, r2, r1]
  have hr5_1 : r5 1 = rS 1 := by simp [r5, r4, r3, r2]
  have hr5_2 : r5 2 = rS 2 := by simp [r5, r4, r3]
  have hr5_4 : r5 4 = rS 4 := by simp [r5, r4]
  have hr5_5 : r5 5 = rS 5 := by simp [r5]
  have hkeep : ∀ f : Fin 12, f ≠ 0 → f ≠ 1 → f ≠ 2 → f ≠ 4 → f ≠ 5 → r5 f = rowDst f := by
    intro f h0 h1 h2 h4 h5
    simp [r5, r4, r3, r2, r1, Function.update_of_ne, h0, h1, h2, h4, h5]
  have hev : (copyKeyFields S src dst tmp).exec s =
      some ⟨Function.update s.reg tmp (r5 5), s.heap.insert aDst r5⟩ := by
    simp only [copyKeyFields, ops, Script.exec, Atom.exec, Store.put,
      hsrc, hdst, rdS, hrDst, Function.update_of_ne hneST, Function.update_of_ne hneDT,
      Function.update_self, Finmap.lookup_insert_of_ne _ hneAD, Finmap.lookup_insert,
      Option.bind_some, Pure.pure, Bind.bind, Function.update_idem]
    congr 1
    refine PointerMachine.Store.mk.injEq .. |>.mpr ⟨by simp [hr5_5], ?_⟩
    apply Finmap.ext_lookup; intro i
    by_cases hi : i = aDst
    · subst hi; simp [r5, r4, r3, r2, r1]
    · simp [Finmap.lookup_insert_of_ne _ hi]
  refine ⟨r5, hev, ?_, hkeep 10 (by decide) (by decide) (by decide) (by decide) (by decide), hkeep⟩
  refine ⟨r5, Finmap.lookup_insert ..,
    hr5_0.trans hs0,
    (hkeep 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd3,
    hr5_4.trans hs4, hr5_5.trans hs5,
    (hkeep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd6,
    (hkeep 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd7,
    (hkeep 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd8,
    (hkeep 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd9,
    (hkeep 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd11, ?_⟩
  cases k with
  | zero | bottom | top => exact ⟨hr5_1.trans hsRest.1, hr5_2.trans hsRest.2⟩
  | crossing a b _ =>
    obtain ⟨pa, pb, hc1, hc2, hpa, hpb⟩ := hsRest
    exact ⟨pa, pb, hr5_1.trans hc1, hr5_2.trans hc2, hpa, hpb⟩

theorem writeZeroKey_exec (S : PhysSecondary hp X) (dst tmp : Fin (NavRegs S))
    (hneDT : dst ≠ tmp)
    (s : Store (NavRegs S) 12) {tickets : Rows 12} {aDst : ℕ} {rowDst : Fin 12 → Word}
    (hdst : s.reg dst = .ptr aDst) (hrDst : s.heap.lookup aDst = some rowDst)
    (hd3 : rowDst 3 = .nil) (hd6 : rowDst 6 = .nil) (hd7 : rowDst 7 = .nil)
    (hd8 : rowDst 8 = .nil) (hd9 : rowDst 9 = .nil) (hd11 : rowDst 11 = .nil) :
    ∃ rowNew, (writeZeroKey S dst tmp).exec s =
        some ⟨Function.update s.reg tmp (.scalar 1), s.heap.insert aDst rowNew⟩ ∧
      KeyOwned12 tickets (s.heap.insert aDst rowNew) aDst .zero ∧
      rowNew 10 = rowDst 10 ∧
      (∀ f : Fin 12, f ≠ 0 → f ≠ 1 → f ≠ 2 → f ≠ 4 → f ≠ 5 → rowNew f = rowDst f) := by
  let r1 := Function.update rowDst 0 (.scalar 0)
  let r2 := Function.update r1 1 .nil
  let r3 := Function.update r2 2 .nil
  let r4 := Function.update r3 4 (.scalar 0)
  let r5 := Function.update r4 5 (.scalar 1)
  have hkeep : ∀ f : Fin 12, f ≠ 0 → f ≠ 1 → f ≠ 2 → f ≠ 4 → f ≠ 5 → r5 f = rowDst f := by
    intro f h0 h1 h2 h4 h5
    simp [r5, r4, r3, r2, r1, Function.update_of_ne, h0, h1, h2, h4, h5]
  have hev : (writeZeroKey S dst tmp).exec s =
      some ⟨Function.update s.reg tmp (.scalar 1), s.heap.insert aDst r5⟩ := by
    simp only [writeZeroKey, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hdst, hrDst, Function.update_of_ne hneDT, Function.update_self, Finmap.lookup_insert,
      Option.bind_some, Pure.pure, Bind.bind, Function.update_idem]
    congr 1
    refine PointerMachine.Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    apply Finmap.ext_lookup; intro i
    by_cases hi : i = aDst
    · subst hi; simp [r5, r4, r3, r2, r1]
    · simp [Finmap.lookup_insert_of_ne _ hi]
  refine ⟨r5, hev, ?_, hkeep 10 (by decide) (by decide) (by decide) (by decide) (by decide), hkeep⟩
  refine ⟨r5, Finmap.lookup_insert ..,
    by simp [r5, r4, r3, r2, r1, RecordKeys.Physical.Entry.tag],
    (hkeep 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd3,
    by simp [r5, r4, RecordKeys.QueryPageMachine.endpoint, IntervalTree.BTree.Addressed.DirectoryMachine.Ratio.scalar],
    by simp [r5, RecordKeys.QueryPageMachine.endpoint, IntervalTree.BTree.Addressed.DirectoryMachine.Ratio.scalar],
    (hkeep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd6,
    (hkeep 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd7,
    (hkeep 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd8,
    (hkeep 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd9,
    (hkeep 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd11,
    by simp [r5, r4, r3, r2], by simp [r5, r4, r3]⟩

end Alloc

/-! ### 4. Canonical Interval Location (`polyNavLocate`) -/

section Locate
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Helper: sets `flag := .nil` iff `x ≠ nilR`, else `flag := .scalar 1`. -/
def setNeNilN (S : PhysSecondary hp X) (x nilR flag : Fin (NavRegs S)) : Script (NavRegs S) 12 :=
  .branch (.equal x nilR) (assign (.constant 1 flag)) (assign (.clear flag))

theorem setNeNilN_exec (S : PhysSecondary hp X) (x nilR flag : Fin (NavRegs S))
    (s : Store (NavRegs S) 12) (hnil : s.reg nilR = .nil) :
    (setNeNilN S x nilR flag).exec s =
      some (s.put flag (if s.reg x = .nil then .scalar 1 else .nil)) := by
  by_cases h : s.reg x = .nil <;>
    simp [setNeNilN, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target, hnil, h]

def locateInit (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  .seq (ops [.read (nR S 0) 0 (nR S 3)]) (setNeNilN S (nR S 3) (nR S 19) (nR S 4))

def locatePrepShared (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  ops [.assignment (.copy (nR S 3) (embPage S (pReg 0))),
       .assignment (.copy (nR S 1) (embPage S (pReg 1))),
       .assignment (.copy (nR S 2) (embPage S (pReg 2))),
       .assignment (.copy (nR S 18) (embPage S (pReg 18))),
       .assignment (.copy (nR S 19) (embPage S (pReg 19)))]

def locateStepAfter (S : PhysSecondary hp X) : Script (NavRegs S) 12 :=
  .seq (ops [.assignment (.copy (embPage S (pReg 0)) (nR S 3))])
    (.branch (.equal (nR S 3) (nR S 19))
      (assign (.constant 1 (nR S 4)))
      (.seq (ops [.assignment (.copy (nR S 3) (nR S 0)), .read (nR S 0) 0 (nR S 3)])
        (setNeNilN S (nR S 3) (nR S 19) (nR S 4))))

def locateLoopBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) ((locatePrepShared S).code (nR S 17))
    (.seq (nR S 17) (RegisterMap.program sharedPage12 (embPage S))
      ((locateStepAfter S).code (nR S 17)))

/-- Polymorphic 12-field `RecordKeys.location`:
Input: `nR 0 = rootW`, `nR 1 = ptr uLo`, `nR 2 = ptr uHi`, `nR 18 = ptr uFb`, `nR 19 = .nil`.
Output: `nR 0 = match location with | none => .nil | some u => .ptr (addr u)`.
Zero heap allocations (`peak = s.size`), preserves `s.heap` and `nR 5..16, 1, 2, 18, 19`. -/
def polyNavLocate (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .branch (.equal (nR S 0) (nR S 19))
    (Routine.skip (NavRegs S) 12)
    (.seq (nR S 17) ((locateInit S).code (nR S 17))
      (.repeatWhile (.equal (nR S 4) (nR S 19)) (nR S 17) (locateLoopBody S)))

/-- Directory pointer in field `0` of the root node of a `RecordKeys.Tree h`. -/
def treeDirW (pgSlot : ℕ → PageSlot) : (h : ℕ) → RecordKeys.Tree h → Word
  | 0, _ => .nil
  | _ + 1, t => .ptr (pgSlot t.1).root

private theorem locateLoop_runs (S : PhysSecondary hp X)
    {c addr loExt hiExt pgSlot tickets owned frame extents}
    {lo hi : RecordKeys.Key} {fb : RecordKeys.Row} {tag : Point → ℕ}
    {uLo uHi uFb : ℕ}
    (hfbV : fb.Valid tag)
    (vlo : ∀ r ∈ lo.origin, r.Valid tag) (vhi : ∀ r ∈ hi.origin, r.Valid tag)
    (h : ℕ) (t : RecordKeys.Tree h) (vt : treeValidKeys tag h t)
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame)
    (htk : ∀ i r, tickets.lookup i = some r → owned.lookup i = some r)
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t)
    (hlo : KeyAt12 s.heap uLo lo) (hhi : KeyAt12 s.heap uHi hi) (hfb : PointAt12 s.heap uFb fb)
    (r0 : s.reg (nR S 0) = .ptr (addr (nodeId h t)))
    (r1 : s.reg (nR S 1) = .ptr uLo) (r2 : s.reg (nR S 2) = .ptr uHi)
    (r3 : s.reg (nR S 3) = treeDirW pgSlot h t)
    (r4 : s.reg (nR S 4) = if s.reg (nR S 3) = .nil then .scalar 1 else .nil)
    (r18 : s.reg (nR S 18) = .ptr uFb) (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.locate lo hi h t
    ∃ u, (Routine.repeatWhile (.equal (nR S 4) (nR S 19)) (nR S 17) (locateLoopBody S)).Runs s u
        ((2 * cmpClock12 + 120) * z.ret.2) s.size ∧
      u.heap = s.heap ∧
      u.reg (nR S 0) = .ptr (addr z.ret.1.addr) ∧
      (∀ k : Fin 20, k ≠ 0 → k ≠ 3 → k ≠ 4 → k ≠ 17 → u.reg (nR S k) = s.reg (nR S k)) := by
  induction h generalizing s with
  | zero =>
    have hr3 : s.reg (nR S 3) = .nil := r3
    have hstop : (Comparison.equal (nR S 4) (nR S 19)).target s = some false := by
      simp [Comparison.target, r4, hr3, r19]
    refine ⟨s, (Routine.while_done hstop).mono (by simp only [RecordKeys.locate]; omega) le_rfl,
      rfl, r0, fun _ _ _ _ _ => rfl⟩
  | succ h ih =>
    obtain ⟨hn, _, _, hpgAt, hpgSub, hch⟩ := ht
    have hr3 : s.reg (nR S 3) = .ptr (pgSlot t.1).root := r3
    have hgo : (Comparison.equal (nR S 4) (nR S 19)).target s = some true := by
      simp [Comparison.target, r4, hr3, r19]
    -- Step 1: `locatePrepShared`
    let s1 := ((((s.put (embPage S (pReg 0)) (.ptr (pgSlot t.1).root)).put
      (embPage S (pReg 1)) (.ptr uLo)).put (embPage S (pReg 2)) (.ptr uHi)).put
      (embPage S (pReg 18)) (.ptr uFb)).put (embPage S (pReg 19)) .nil
    have hev1 : (locatePrepShared S).exec s = some s1 := by
      simp [locatePrepShared, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        nR_ne_embPage, hr3, r1, r2, r18, r19, s1]
    have step1 := ((locatePrepShared S).sound (nR S 17) hev1).1
    have hcost1 : (locatePrepShared S).cost ≤ 10 := by simp [locatePrepShared, ops, Script.cost]
    -- Step 2: `sharedPage12`
    obtain ⟨hsplitPg, _⟩ := PolyFleet.split_union hpgSub
    have hs1h : (RegisterMap.gather (embPage S) s1).heap =
        (pgSlot t.1).rows ∪ (dropKeys owned (pgSlot t.1).rows.keys ∪ frame) := by
      change s.heap = _
      conv_lhs => rw [hheap, hsplitPg, Finmap.union_assoc]
    have htkS1 : ∀ i r, tickets.lookup i = some r → (RegisterMap.gather (embPage S) s1).heap.lookup i = some r := by
      intro i r rd; change s.heap.lookup i = some r
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (htk i r rd))), htk i r rd]
    have hp01 : embPage S (pReg 0) ≠ embPage S (pReg 1) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp02 : embPage S (pReg 0) ≠ embPage S (pReg 2) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp018 : embPage S (pReg 0) ≠ embPage S (pReg 18) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp019 : embPage S (pReg 0) ≠ embPage S (pReg 19) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp12 : embPage S (pReg 1) ≠ embPage S (pReg 2) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp118 : embPage S (pReg 1) ≠ embPage S (pReg 18) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp119 : embPage S (pReg 1) ≠ embPage S (pReg 19) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp218 : embPage S (pReg 2) ≠ embPage S (pReg 18) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp219 : embPage S (pReg 2) ≠ embPage S (pReg 19) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    have hp1819 : embPage S (pReg 18) ≠ embPage S (pReg 19) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
    obtain ⟨tPg, runPg, htPgh, htPg0, _⟩ :=
      sharedPage12_runs t.2.dir (pgSlot t.1).root (pgSlot t.1).arenaList.toFinset lo hi fb tag
        hfbV vlo vhi vt.1 (RegisterMap.gather (embPage S) s1) hs1h htkS1
        hpgAt.tree hlo hhi hfb
        (by simp [RegisterMap.gather, s1, Store.put, hp019, hp018, hp02, hp01])
        (by simp [RegisterMap.gather, s1, Store.put, hp119, hp118, hp12])
        (by simp [RegisterMap.gather, s1, Store.put, hp219, hp218])
        (by simp [RegisterMap.gather, s1, Store.put, hp1819])
        (by simp [RegisterMap.gather, s1, Store.put])
    have runPgL := RegisterMap.runs sharedPage12 (embPage S) s1.reg runPg
    rw [RegisterMap.store_gather] at runPgL
    let s2 := RegisterMap.store (embPage S) s1.reg tPg
    have hs2h : s2.heap = s.heap := htPgh
    have hs2nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k => by
      have h1' : s2.reg (nR S k) = s1.reg (nR S k) :=
        RegisterMap.outside (embPage S) s1.reg tPg.reg (fun j => (nR_ne_embPage S k j).symm)
      rw [h1']; simp [s1, Store.put, nR_ne_embPage]
    have hs2p0 : s2.reg (embPage S (pReg 0)) =
        match (RecordKeys.Page.shared lo hi t.2.dir).ret.1 with
        | none => .nil | some e => .ptr (addr (nodeId h e.data)) := by
      have h1' : s2.reg (embPage S (pReg 0)) = tPg.reg (pReg 0) :=
        RegisterMap.inside (embPage S) s1.reg tPg.reg (pReg 0)
      rw [h1', htPg0]; cases (RecordKeys.Page.shared lo hi t.2.dir).ret.1 <;> rfl
    have hs2Sz : s2.size = s.size := congrArg (fun x : Rows 12 => x.keys.card) hs2h
    -- Step 3: case split on `(Page.shared lo hi t.2.dir).ret.1`
    cases hsh : (RecordKeys.Page.shared lo hi t.2.dir).ret.1 with
    | none =>
      let s3 := (s2.put (nR S 3) .nil).put (nR S 4) (.scalar 1)
      have hev3 : (locateStepAfter S).exec s2 = some s3 := by
        simp [locateStepAfter, ops, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target,
          Store.put, hs2p0, hsh, hs2nR 19, r19, nR_ne (by decide : (19 : Fin 20) ≠ 3), s3]
      have step3 := ((locateStepAfter S).sound (nR S 17) hev3).1
      have hcost3 : (locateStepAfter S).cost ≤ 18 := by
        simp [locateStepAfter, ops, assign, setNeNilN, Script.cost]
      have hbody := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) runPgL step3)
      have hstop : (Comparison.equal (nR S 4) (nR S 19)).target s3 = some false := by
        simp [Comparison.target, s3, Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 4),
          nR_ne (by decide : (19 : Fin 20) ≠ 3), hs2nR 19, r19]
      have htot := Routine.while_step hgo hbody (Routine.while_done (reg := nR S 17) hstop)
      refine ⟨s3, htot.mono ?_ (by simp [s3, s1, Store.size, Store.put, RegisterMap.gather, hs2h]),
        hs2h, ?_, ?_⟩
      · simp only [RecordKeys.locate, hsh]
        have hpos : 1 ≤ (RecordKeys.Page.shared lo hi t.2.dir).ret.2 := by
          cases t.2.dir <;> simp [RecordKeys.Page.shared]
          split <;> simp [RecordKeys.side] <;> split <;> simp
        nlinarith only [hcost1, hcost3, hpos]
      · simp [s3, Store.put, nR_ne (by decide : (0 : Fin 20) ≠ 4),
          nR_ne (by decide : (0 : Fin 20) ≠ 3), hs2nR 0, r0, RecordKeys.locate, hsh, RecordKeys.self, nodeId]
      · intro k hk0 hk3 hk4 _
        simp [s3, Store.put, nR_ne hk4, nR_ne hk3, hs2nR k]
    | some ch =>
      have hchMem : ch ∈ pageItems t.2.dir := by
        have aux : ∀ (p : RecordKeys.Page (RecordKeys.Tree h)) (e : RecordKeys.Item (RecordKeys.Tree h)),
            (RecordKeys.Page.shared lo hi p).ret.1 = some e → e ∈ pageItems p := by
          intro p
          induction p with
          | tip a => intro e he; simp [RecordKeys.Page.shared] at he; subst he; exact .head _
          | fork _ _ a b l r il ir =>
            intro e he
            simp only [RecordKeys.Page.shared] at he
            cases hs : (RecordKeys.side lo hi a b).ret.1 with
            | left => simp [hs] at he; exact List.mem_append_left _ (il e he)
            | right => simp [hs] at he; exact List.mem_append_right _ (ir e he)
            | middle => simp [hs] at he
        exact aux t.2.dir ch hsh
      have hchTree := (hch ch hchMem).2.2
      have hchDirW : ∃ rowC, s2.heap.lookup (addr (nodeId h ch.data)) = some rowC ∧
          rowC 0 = treeDirW pgSlot h ch.data := by
        cases h with
        | zero =>
          obtain ⟨rowC, rdC, rC0, _⟩ := hchTree.1.hdr
          refine ⟨rowC, ?_, rC0⟩
          rw [hs2h, hheap]; change (owned ∪ frame).lookup (addr ch.data.1) = some rowC
          rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdC)), rdC]
        | succ h' =>
          obtain ⟨rowC, rdC, rC0, _⟩ := hchTree.1.hdr
          refine ⟨rowC, ?_, rC0⟩
          rw [hs2h, hheap]; change (owned ∪ frame).lookup (addr ch.data.1) = some rowC
          rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdC)), rdC]
      obtain ⟨rowC, rdC, rC0⟩ := hchDirW
      let nextDirW : Word := treeDirW pgSlot h ch.data
      let s3 := (((s2.put (nR S 3) (.ptr (addr (nodeId h ch.data)))).put
        (nR S 0) (.ptr (addr (nodeId h ch.data)))).put (nR S 3) nextDirW).put
        (nR S 4) (if nextDirW = .nil then .scalar 1 else .nil)
      have hev3 : (locateStepAfter S).exec s2 = some s3 := by
        have hstepA : (ops [.assignment (.copy (embPage S (pReg 0)) (nR S 3))] : Script (NavRegs S) 12).exec s2 =
            some (s2.put (nR S 3) (.ptr (addr (nodeId h ch.data)))) := by
          simp [ops, Script.exec, Atom.exec, Assignment.eval, hs2p0, hsh]
        have hcmp : (Comparison.equal (nR S 3) (nR S 19)).target (s2.put (nR S 3) (.ptr (addr (nodeId h ch.data)))) =
            some false := by
          simp [Comparison.target, Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 3), hs2nR 19, r19]
        have hstepB : (ops [.assignment (.copy (nR S 3) (nR S 0)), .read (nR S 0) 0 (nR S 3)] : Script (NavRegs S) 12).exec
            (s2.put (nR S 3) (.ptr (addr (nodeId h ch.data)))) =
            some (((s2.put (nR S 3) (.ptr (addr (nodeId h ch.data)))).put
              (nR S 0) (.ptr (addr (nodeId h ch.data)))).put (nR S 3) nextDirW) := by
          simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, rdC, rC0, nextDirW]
        have h19m : (((s2.put (nR S 3) (.ptr (addr (nodeId h ch.data)))).put
            (nR S 0) (.ptr (addr (nodeId h ch.data)))).put (nR S 3) nextDirW).reg (nR S 19) = .nil := by
          simp [Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 3), nR_ne (by decide : (19 : Fin 20) ≠ 0), hs2nR 19, r19]
        have h3m : (((s2.put (nR S 3) (.ptr (addr (nodeId h ch.data)))).put
            (nR S 0) (.ptr (addr (nodeId h ch.data)))).put (nR S 3) nextDirW).reg (nR S 3) = nextDirW :=
          Function.update_self ..
        simp only [locateStepAfter, Script.exec, hstepA, Option.bind_some, hcmp, Bool.false_eq_true, ↓reduceIte,
          hstepB, setNeNilN_exec S (nR S 3) (nR S 19) (nR S 4) _ h19m, h3m, s3]
      have step3 := ((locateStepAfter S).sound (nR S 17) hev3).1
      have hcost3 : (locateStepAfter S).cost ≤ 18 := by
        simp [locateStepAfter, ops, assign, setNeNilN, Script.cost]
      have hbody := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) runPgL step3)
      have hs3h : s3.heap = s.heap := hs2h
      have hs3Keep : ∀ k : Fin 20, k ≠ 0 → k ≠ 3 → k ≠ 4 → s3.reg (nR S k) = s.reg (nR S k) := fun k hk0 hk3 hk4 => by
        simp [s3, Store.put, nR_ne hk4, nR_ne hk3, nR_ne hk0, hs2nR k]
      obtain ⟨u, runRest, huh, hu0, hukeep⟩ := ih ch.data (vt.2 ch hchMem) s3 (hs3h.trans hheap) hchTree
        (hs3h.symm ▸ hlo) (hs3h.symm ▸ hhi) (hs3h.symm ▸ hfb)
        (by simp [s3, Store.put, nR_ne (by decide : (0 : Fin 20) ≠ 4), nR_ne (by decide : (0 : Fin 20) ≠ 3)])
        ((hs3Keep 1 (by decide) (by decide) (by decide)).trans r1)
        ((hs3Keep 2 (by decide) (by decide) (by decide)).trans r2)
        (by simp [s3, Store.put, nR_ne (by decide : (3 : Fin 20) ≠ 4), nextDirW])
        (by simp [s3, Store.put, nR_ne (by decide : (3 : Fin 20) ≠ 4), nextDirW])
        ((hs3Keep 18 (by decide) (by decide) (by decide)).trans r18)
        ((hs3Keep 19 (by decide) (by decide) (by decide)).trans r19)
      have htot := Routine.while_step hgo hbody runRest
      refine ⟨u, htot.mono ?_ (by simp [s3, s1, Store.size, Store.put, RegisterMap.gather, hs2h]),
        huh.trans hs3h, by simpa [RecordKeys.locate, hsh] using hu0,
        fun k hk0 hk3 hk4 hk17 => (hukeep k hk0 hk3 hk4 hk17).trans (hs3Keep k hk0 hk3 hk4)⟩
      simp only [RecordKeys.locate, hsh]
      nlinarith only [hcost1, hcost3]

theorem polyNavLocate_runs (S : PhysSecondary hp X)
    {c addr loExt hiExt pgSlot tickets owned frame extents rootW root}
    {lo hi : RecordKeys.Key} {fb : RecordKeys.Row} {tag : Point → ℕ}
    {uLo uHi uFb : ℕ}
    (hfbV : fb.Valid tag)
    (vlo : ∀ r ∈ lo.origin, r.Valid tag) (vhi : ∀ r ∈ hi.origin, r.Valid tag)
    (vroot : match root with | .empty => True | .live h t => treeValidKeys tag h t)
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame)
    (htk : ∀ i r, tickets.lookup i = some r → owned.lookup i = some r)
    (hroot : RootAt12 c addr loExt hiExt pgSlot tickets owned extents rootW root)
    (hlo : KeyAt12 s.heap uLo lo) (hhi : KeyAt12 s.heap uHi hi) (hfb : PointAt12 s.heap uFb fb)
    (r0 : s.reg (nR S 0) = rootW)
    (r1 : s.reg (nR S 1) = .ptr uLo) (r2 : s.reg (nR S 2) = .ptr uHi)
    (r18 : s.reg (nR S 18) = .ptr uFb) (r19 : s.reg (nR S 19) = .nil)
    (m : RecordKeys.Mutable V) (hm : m.tree.root = root) :
    let z := RecordKeys.location m lo hi
    ∃ u, (polyNavLocate S).Runs s u ((2 * cmpClock12 + 140) * z.ret.clock) s.size ∧
      u.heap = s.heap ∧
      u.reg (nR S 0) = (match z.ret.data with | none => .nil | some v => .ptr (addr v)) ∧
      (∀ k : Fin 20, k ≠ 0 → k ≠ 3 → k ≠ 4 → k ≠ 17 → u.reg (nR S k) = s.reg (nR S k)) := by
  cases root with
  | empty =>
    have hr0 : s.reg (nR S 0) = .nil := r0.trans hroot
    have hbr : (Comparison.equal (nR S 0) (nR S 19)).target s = some true := by
      simp [Comparison.target, hr0, r19]
    refine ⟨s, (Routine.branch_runs hbr (Routine.skip_runs s)).mono
      (by simp only [RecordKeys.location, hm]; omega) (max_self s.size).le,
      rfl, by simp [RecordKeys.location, hm, hr0], fun _ _ _ _ _ => rfl⟩
  | live h t =>
    obtain ⟨hrW, ht⟩ := hroot
    have hr0 : s.reg (nR S 0) = .ptr (addr (nodeId h t)) := r0.trans hrW
    have hbr : (Comparison.equal (nR S 0) (nR S 19)).target s = some false := by
      simp [Comparison.target, hr0, r19]
    have hdirW : ∃ rowR, s.heap.lookup (addr (nodeId h t)) = some rowR ∧
        rowR 0 = treeDirW pgSlot h t := by
      cases h with
      | zero =>
        obtain ⟨rowR, rdR, rR0, _⟩ := ht.1.hdr
        refine ⟨rowR, ?_, rR0⟩
        rw [hheap]; change (owned ∪ frame).lookup (addr t.1) = some rowR
        rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdR)), rdR]
      | succ h' =>
        obtain ⟨rowR, rdR, rR0, _⟩ := ht.1.hdr
        refine ⟨rowR, ?_, rR0⟩
        rw [hheap]; change (owned ∪ frame).lookup (addr t.1) = some rowR
        rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdR)), rdR]
    obtain ⟨rowR, rdR, rR0⟩ := hdirW
    let dir0 : Word := treeDirW pgSlot h t
    let s1 := (s.put (nR S 3) dir0).put (nR S 4) (if dir0 = .nil then .scalar 1 else .nil)
    have hev1 : (locateInit S).exec s = some s1 := by
      have ha : (ops [.read (nR S 0) 0 (nR S 3)] : Script (NavRegs S) 12).exec s = some (s.put (nR S 3) dir0) := by
        simp [ops, Script.exec, Atom.exec, hr0, rdR, rR0, dir0]
      have h19m : (s.put (nR S 3) dir0).reg (nR S 19) = .nil := by
        simp [Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 3), r19]
      have h3m : (s.put (nR S 3) dir0).reg (nR S 3) = dir0 := Function.update_self ..
      simp only [locateInit, Script.exec, ha, Option.bind_some, setNeNilN_exec S (nR S 3) (nR S 19) (nR S 4) _ h19m, h3m, s1]
    have step1 := ((locateInit S).sound (nR S 17) hev1).1
    have hcost1 : (locateInit S).cost ≤ 10 := by simp [locateInit, ops, setNeNilN, assign, Script.cost]
    have hs1Keep : ∀ k : Fin 20, k ≠ 3 → k ≠ 4 → s1.reg (nR S k) = s.reg (nR S k) := fun k hk3 hk4 => by
      simp [s1, Store.put, nR_ne hk4, nR_ne hk3]
    obtain ⟨u, runL, huh, hu0, hukeep⟩ :=
      locateLoop_runs S hfbV vlo vhi h t vroot s1 hheap htk ht hlo hhi hfb
        ((hs1Keep 0 (by decide) (by decide)).trans hr0)
        ((hs1Keep 1 (by decide) (by decide)).trans r1)
        ((hs1Keep 2 (by decide) (by decide)).trans r2)
        (by simp [s1, Store.put, nR_ne (by decide : (3 : Fin 20) ≠ 4), dir0])
        (by simp [s1, Store.put, nR_ne (by decide : (3 : Fin 20) ≠ 4), dir0])
        ((hs1Keep 18 (by decide) (by decide)).trans r18)
        ((hs1Keep 19 (by decide) (by decide)).trans r19)
    have hwhole := Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr (Routine.seq_runs (nR S 17) step1 runL)
    refine ⟨u, hwhole.mono ?_ (by simp [s1, Store.size, Store.put]), huh,
      by simpa [RecordKeys.location, hm] using hu0,
      fun k hk0 hk3 hk4 hk17 => (hukeep k hk0 hk3 hk4 hk17).trans (hs1Keep k hk3 hk4)⟩
    simp only [RecordKeys.location, hm]
    nlinarith only [hcost1]

end Locate

/-! ### 5. In-Place Bound Updates, `polyNavWrite`, and `polyNavWriteChunk` -/

section WriteOps
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Uniform physical work rate for ALL polymorphic navigation & bucket operations over `S`. -/
def polyNavRate (S : PhysSecondary hp X) : ℕ :=
  polyRate S + 2 * cmpClock12 + 500

/-- Updating a single permanent bound key row `bAddr ∈ {loBnd i, hiBnd i}` in-place
with a `KeyOwned12` row preserving field `10` leaves `BucketRep S` and all other `NavRep S` fields intact. -/
theorem NavRep.after_updateBoundCell {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    {i : ℕ} (hi : i ∈ lineSet) {isHi : Bool} {kNew : RecordKeys.Key} {rowNew : Fin 12 → Word}
    (hkeyNew : KeyOwned12 tickets (owned.insert (if isHi then hiBnd i else loBnd i) rowNew)
      (if isHi then hiBnd i else loBnd i) kNew)
    (h10 : ∀ oldRow, owned.lookup (if isHi then hiBnd i else loBnd i) = some oldRow → rowNew 10 = oldRow 10) :
    let bAddr := if isHi then hiBnd i else loBnd i
    let owned' := owned.insert bAddr rowNew
    let b' : RecordKeys.Bounds := Function.update m.bounds i
      (if isHi then ((m.bounds i).1, kNew) else (kNew, (m.bounds i).2))
    NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder { m with bounds := b' } ∧
    owned'.keys = owned.keys ∧
    nonFleet owned' resSet slot = nonFleet owned resSet slot := by
  let bAddr := if isHi then hiBnd i else loBnd i
  let owned' := owned.insert bAddr rowNew
  let b' : RecordKeys.Bounds := Function.update m.bounds i
    (if isHi then ((m.bounds i).1, kNew) else (kNew, (m.bounds i).2))
  have hbInPair : bAddr ∈ ({loBnd i, hiBnd i} : Finset ℕ) := by
    dsimp [bAddr]; cases isHi <;> simp
  have hbInStruct : bAddr ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet := by
    unfold navStructKeys
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hbInPair⟩))
  have hbNotFleet : bAddr ∉ fleetKeys resSet slot :=
    Finset.disjoint_left.mp hn.structDisjFleet hbInStruct
  have hbNotTk : bAddr ∉ tickets.keys :=
    fun hm => Finset.disjoint_left.mp hn.ticketsDisjStruct hm hbInStruct
  have hbInOwned : bAddr ∈ owned.keys := by
    have hm : bAddr ∈ owned.keys \ fleetKeys resSet slot := hn.ownedPartition.symm ▸ Finset.mem_union_right _ hbInStruct
    exact (Finset.mem_sdiff.mp hm).1
  have hkeys' : owned'.keys = owned.keys := by
    ext x; by_cases hx : x = bAddr
    · subst hx; simp [owned', Finmap.mem_keys, hbInOwned]
    · simp [owned', Finmap.mem_keys, hx]
  have hneReg : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c k ref ≠ bAddr :=
    fun k ref href eq => hn.bndDisjReg i hi k ref href (eq ▸ hbInPair)
  have hneNode : ∀ u ∈ rootNodes m.tree.root, ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot u, x ≠ bAddr :=
    fun u hu x hx eq => Finset.disjoint_left.mp (hn.nodeDisjBnd u hu i hi) hx (eq ▸ hbInPair)
  have hneOtherBnd : ∀ j ∈ lineSet, j ≠ i → ∀ x ∈ ({loBnd j, hiBnd j} : Finset ℕ), x ≠ bAddr :=
    fun j hj hne x hx eq => Finset.disjoint_left.mp (hn.bndDisj j hj i hi hne) hx (eq ▸ hbInPair)
  have hneTk : ∀ x ∈ tickets.keys, x ≠ bAddr := fun x hx eq => hbNotTk (eq ▸ hx)
  have hneFl : ∀ x ∈ fleetKeys resSet slot, x ≠ bAddr := fun x hx eq => hbNotFleet (eq ▸ hx)
  have hneRes : ∀ r ∈ resSet, r ≠ bAddr := fun r hr => by
    rw [hn.resEq] at hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    exact hneNode u (List.mem_toFinset.mp hu) (addr u) (by simp [nodeOwnKeys])
  have hreg' : Registry.Native.At c e (Barrier.projectN 6 owned') m.db.links :=
    hn.bkt.reg.mono (fun k ref href => by
      rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
      exact congrArg _ (Finmap.lookup_insert_of_ne _ (hneReg k ref href)))
  have hfleet' : FleetRep S owned' resSet slot :=
    hn.bkt.fleet.congr_outside
      (fun r hr rRow rd => ⟨rRow, (Finmap.lookup_insert_of_ne _ (hneRes r hr)).trans rd, rfl, rfl⟩)
      (fun x hx => Finmap.lookup_insert_of_ne _ (hneFl x hx))
  have hclosedNF' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header) := by
    intro j row rd hjNF f a hf
    rw [hkeys']
    by_cases hjb : j = bAddr
    · subst hjb
      have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 f)) = .ptr a := by
        have : Fin.castAdd 2 (Fin.castAdd 4 f) = Fin.castAdd 6 f := Fin.ext rfl
        rw [this]; exact hf
      have haTk : a ∈ tickets.keys := hkeyNew.ptrs row rd (Fin.castAdd 4 f) a hf10
      exact .inl (hn.ownedPartition.symm ▸ Finset.mem_union_left _ haTk)
    · rw [Finmap.lookup_insert_of_ne _ hjb] at rd
      exact hn.bkt.closedNonFleet6 j row rd hjNF f a hf
  have hbkt' : BucketRep S c e addr point owned' resSet slot m.db := by
    refine ⟨hreg', hn.bkt.regClosed, fun k ref href => hkeys' ▸ hn.bkt.regIn k ref href, hfleet',
      ?_, hn.bkt.pageInj, ?_, hn.bkt.pointInj, hn.bkt.disjRegFleet, hn.bkt.disjRegRes, hclosedNF'⟩
    · intro u hu
      obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hm, hp, hh⟩ := hn.bkt.pages u hu
      exact ⟨hrIn, ⟨hRow, (Finmap.lookup_insert_of_ne _ (hneReg none (.head u) hu)).trans hRd, h3⟩, hm, hp, hh⟩
    · intro idx hidx
      obtain ⟨lRow, lRd, l4, l5⟩ := hn.bkt.lines idx hidx
      exact ⟨lRow, (Finmap.lookup_insert_of_ne _ (hneReg none (.line idx) hidx)).trans lRd, l4, l5⟩
  have htree' : RootAt12 c addr loExt hiExt pgSlot tickets owned' m.tree.extents rootW m.tree.root := by
    cases hrt : m.tree.root with
    | empty => have := hn.tree; rw [hrt] at this; exact this
    | live h t =>
      have ht := hn.tree; rw [hrt] at ht
      refine ⟨ht.1, ht.2.mono (fun _ _ h => h) (fun u hu => ?_)⟩
      have huR : u ∈ rootNodes m.tree.root := by rw [hrt]; exact hu
      refine ⟨Finmap.lookup_insert_of_ne _ (hneNode u huR (addr u) (by simp [nodeOwnKeys])),
        Finmap.lookup_insert_of_ne _ (hneNode u huR (loExt u) (by simp [nodeOwnKeys])),
        Finmap.lookup_insert_of_ne _ (hneNode u huR (hiExt u) (by simp [nodeOwnKeys])),
        fun x row rd => ?_⟩
      rw [Finmap.lookup_insert_of_ne _ (hneNode u huR x (Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some rd)))]
      have aux : ∀ {h0 : ℕ} {t0 : RecordKeys.Tree h0},
          TreeAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents h0 t0 →
          u ∈ treeNodes h0 t0 → owned.lookup x = some row := by
        intro h0 t0
        induction h0 with
        | zero =>
          rintro ⟨_, hpg0, _⟩ hu0
          simp only [treeNodes, List.mem_singleton] at hu0
          subst hu0; rw [hpg0] at rd; simp at rd
        | succ h0 ih0 =>
          rintro ⟨_, _, _, _, hpgSub0, hch0⟩ hu0
          rcases List.mem_cons.mp hu0 with rfl | hrest
          · exact hpgSub0 x row rd
          · obtain ⟨ch, hchM, huCh⟩ := List.mem_flatMap.mp hrest
            exact ih0 (hch0 ch hchM).2.2 huCh
      exact aux ht.2 hu
  have _ := @h10
  have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, x ≠ bAddr) →
      Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
    intro xs
    induction xs with
    | nil => intro _ _; trivial
    | cons x xs' ih =>
      intro hne ⟨⟨r, rd, hr10⟩, tail⟩
      exact ⟨⟨r, (Finmap.lookup_insert_of_ne _ (hne x (.head _))).trans rd, hr10⟩,
        ih (fun y hy => hne y (.tail _ hy)) tail⟩
  refine ⟨⟨hbkt', htree', hn.nodesNd, hn.nodesFresh, hn.resEq, hn.liveHeads, hn.liveLines,
    fun x row rd => (Finmap.lookup_insert_of_ne _ (hneTk x (Finmap.mem_of_lookup_eq_some rd))).trans (hn.ticketsSub x row rd),
    hn.ticketsDisjFleet, hn.ticketsDisjStruct, hn.structDisjFleet, by rw [hkeys', hn.ownedPartition],
    hn.nodeOwnDisj, hn.nodePageDisjHdr, hn.nodeDisjBnd, hn.bndDisj, hn.bndDistinct,
    hn.nodeDisjReg, hn.bndDisjReg, ?_, hn.nodeOrderPerm, ?_, hn.nodeArHead, hn.lineOrderPerm, ?_, hn.lineArHead,
    hn.freshEmpty⟩, hkeys', by unfold nonFleet; rw [hkeys']⟩
  · intro j hj
    obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hpt, ⟨tkRow, tkRd, tk6⟩⟩ := hn.lineBounds j hj
    have hjLive : Incidence.Ref.line j ∈ c.nodes.live := (hn.liveLines j).mpr hj
    have htkMem : tkAddr j ∈ tickets.keys := by obtain ⟨r0, rd0, _⟩ := hpt; exact Finmap.mem_of_lookup_eq_some rd0
    refine ⟨⟨lRow, (Finmap.lookup_insert_of_ne _ (hneReg none (.line j) hjLive)).trans lRd, l6, l7⟩, ?_, ?_,
      hpt, ⟨tkRow, (Finmap.lookup_insert_of_ne _ (hneTk (tkAddr j) htkMem)).trans tkRd, tk6⟩⟩
    · by_cases hji : j = i
      · subst hji
        cases isHi with
        | false => simpa [b', bAddr] using hkeyNew
        | true =>
          simp only [Function.update_self, ite_true]
          exact hloB.mono (Finmap.lookup_insert_of_ne _ (hn.bndDistinct j hj))
      · simp only [Function.update_of_ne hji]
        exact hloB.mono (Finmap.lookup_insert_of_ne _ (hneOtherBnd j hj hji (loBnd j) (by simp)))
    · by_cases hji : j = i
      · subst hji
        cases isHi with
        | false =>
          simp only [Function.update_self, Bool.false_eq_true, ite_false]
          exact hhiB.mono (Finmap.lookup_insert_of_ne _ (hn.bndDistinct j hj).symm)
        | true => simpa [b', bAddr] using hkeyNew
      · simp only [Function.update_of_ne hji]
        exact hhiB.mono (Finmap.lookup_insert_of_ne _ (hneOtherBnd j hj hji (hiBnd j) (by simp)))
  · refine hsp _ (fun x hx => ?_) hn.nodeSpine
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hneNode u (List.mem_toFinset.mp (hn.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hu)) (addr u) (by simp [nodeOwnKeys])
  · refine hsp _ (fun x hx => ?_) hn.lineSpine
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hneReg none (.line j) ((hn.liveLines j).mpr (hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hj))

/-- Read `actual.owner i` (`head u` or `.nil`) from `nR 0 = ptr (line i)` into `nR 6`,
and read `targetHead` (`uNode[8]` or `.nil`) from `nR 1` into `nR 7`. -/
def writeLoadOwners (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).code (nR S 17))
    (.seq (nR S 17)
      (RegisterMap.program ((readOwner12 S .actual).code (hi S 15)) (embFl S))
      (.seq (nR S 17)
        ((assign (.copy (embFl S (hi S 1)) (nR S 6)) : Script (NavRegs S) 12).code (nR S 17))
        (.branch (.equal (nR S 1) (nR S 19))
          ((assign (.clear (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
          ((ops [.read (nR S 1) 8 (nR S 7)] : Script (NavRegs S) 12).code (nR S 17)))))

/-- Helper: invoke `polyPlace S` with `line = nR 0`, `head = nR 7`. -/
def navCallPlace (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
           .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).code (nR S 17))
    (RegisterMap.program (polyPlace S) (embFl S))

/-- Helper: invoke `polyErase S` with `line = nR 0`. -/
def navCallErase (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).code (nR S 17))
    (RegisterMap.program (polyErase S) (embFl S))

/-- Helper: invoke `polyEditHome S` with `line = nR 0`, `head = nR 7`. -/
def navCallEditHome (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
           .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).code (nR S 17))
    (RegisterMap.program (polyEditHome S) (embFl S))

/-- Helper: invoke `polyRepair S` with `head = nR 6`. -/
def navCallRepair (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((assign (.copy (nR S 6) (embFl S (hi S 1))) : Script (NavRegs S) 12).code (nR S 17))
    (RegisterMap.program (polyRepair S) (embFl S))

/-- Helper: test `Site.fits` on `nR 6 = ptr (head u)` against `aLo = nR 2`, `aHi = nR 3`;
sets `nR 9 = cmpWord (test aLo u.lo)`, `nR 10 = cmpWord (test u.hi aHi)`, `nR 8 = .scalar 0`. -/
def writeTestFits (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.read (nR S 6) 3 (nR S 8),
           .read (nR S 8) 5 (nR S 9),
           .read (nR S 8) 6 (nR S 10),
           .assignment (.copy (nR S 2) (embPage S (pReg 0))),
           .assignment (.copy (nR S 9) (embPage S (pReg 1))),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).code (nR S 17))
    (.seq (nR S 17) (RegisterMap.program (runCmpKK 0 1) (embPage S))
      (.seq (nR S 17)
        ((ops [.assignment (.copy (embPage S (pReg 15)) (nR S 9)),
               .assignment (.copy (nR S 10) (embPage S (pReg 0))),
               .assignment (.copy (nR S 3) (embPage S (pReg 1))),
               .assignment (.copy (nR S 18) (embPage S (pReg 18))),
               .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).code (nR S 17))
        (.seq (nR S 17) (RegisterMap.program (runCmpKK 0 1) (embPage S))
          ((ops [.assignment (.copy (embPage S (pReg 15)) (nR S 10)),
                 .assignment (.constant 0 (nR S 8))] : Script (NavRegs S) 12).code (nR S 17)))))

/-- Adjust step of `RecordKeys.write`: place or erase+place if `d = some` and current bucket does not fit. -/
def writeAdjust (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .branch (.equal (nR S 1) (nR S 19))
    (Routine.skip (NavRegs S) 12)
    (.branch (.equal (nR S 6) (nR S 19))
      (navCallPlace S)
      (.seq (nR S 17) (writeTestFits S)
        (.branch (.less (nR S 9) (nR S 8))
          (.seq (nR S 17) (navCallErase S) (navCallPlace S))
          (.branch (.less (nR S 10) (nR S 8))
            (.seq (nR S 17) (navCallErase S) (navCallPlace S))
            (Routine.skip (NavRegs S) 12)))))

/-- Update permanent bound keys `lPtr[6], lPtr[7]` in-place (`Key.zero` if `d = none`, else copy from `nR 4, nR 5`). -/
def writeUpdateBounds (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.read (nR S 0) 6 (nR S 9), .read (nR S 0) 7 (nR S 10)] : Script (NavRegs S) 12).code (nR S 17))
    (.branch (.equal (nR S 1) (nR S 19))
      (.seq (nR S 17) ((writeZeroKey S (nR S 9) (nR S 8)).code (nR S 17))
        ((writeZeroKey S (nR S 10) (nR S 8)).code (nR S 17)))
      (.seq (nR S 17) ((copyKeyFields S (nR S 4) (nR S 9) (nR S 8)).code (nR S 17))
        ((copyKeyFields S (nR S 5) (nR S 10) (nR S 8)).code (nR S 17))))

/-- Full polymorphic 12-field `RecordKeys.write`:
Inputs: `nR 0 = ptr (line i)`, `nR 1 = ptr (addr u)` or `.nil`, `nR 2, 3 = aLo, aHi` (if `some`),
`nR 4, 5 = cLo, cHi` (if `some`), `nR 18 = ptr uFb`, `nR 19 = .nil`.
Preserves `nR 11..16`, `nR 18`, `nR 19`, and disjoint `frame`. -/
def polyNavWrite (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (writeLoadOwners S)
    (.seq (nR S 17) (writeAdjust S)
      (.seq (nR S 17) (navCallEditHome S)
        (.seq (nR S 17)
          (.branch (.equal (nR S 6) (nR S 19)) (Routine.skip (NavRegs S) 12) (navCallRepair S))
          (writeUpdateBounds S))))

private theorem db_freshEmpty_of_active {m : RecordKeys.Mutable V} {c : Registry.Native.Directory}
    (hlive : ∀ u, Incidence.Ref.head u ∈ c.nodes.live ↔ u ∈ rootNodes m.tree.root)
    (hfresh : ∀ u, u ∉ rootNodes m.tree.root → m.db.heaps u = SecondaryStore.empty hp.toVerticalHeap)
    {v : ℕ} (hv : Incidence.Ref.head v ∈ c.nodes.live) (hNew : SecondaryStore.State V) :
    ∀ u, u ∉ rootNodes m.tree.root →
      (Function.update m.db.heaps v hNew) u = SecondaryStore.empty hp.toVerticalHeap := by
  intro u hu
  have hne : u ≠ v := fun eq => hu (eq ▸ (hlive v).mp hv)
  rw [Function.update_of_ne hne]; exact hfresh u hu

private theorem writeLoadOwners_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m i}
    {d : Option RecordKeys.Target}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hiMem : i ∈ lineSet)
    (hdNode : ∀ tg, d = some tg → tg.placement.node ∈ rootNodes m.tree.root)
    (r0 : s.reg (nR S 0) = .ptr (c.nodes.address (.line i)))
    (r1 : s.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)))
    (r19 : s.reg (nR S 19) = .nil) :
    ∃ t, (writeLoadOwners S).Runs s t 30 s.size ∧
      t.heap = s.heap ∧
      t.reg (nR S 6) = Registry.Native.page c (m.db.links.actual.owner i) ∧
      t.reg (nR S 7) = Registry.Native.page c ((d.map RecordKeys.Target.placement).map RecordKeys.Placement.node) ∧
      (∀ k : Fin 20, k ≠ 6 → k ≠ 7 → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) := by
  let s1 := s.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))
  have hev1 : (assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).exec s = some s1 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, r0, s1]
  have step1 := ((assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).sound (nR S 17) hev1).1
  obtain ⟨s2Sub, hev2, hs2h, hs2_1, _⟩ :=
    readOwner12_exec S .actual (RegisterMap.gather (embFl S) s1) hheap hn.bkt.reg ((hn.liveLines i).mpr hiMem)
      (by simp [RegisterMap.gather, s1, Store.put])
  have step2b := ((readOwner12 S .actual).sound (hi S 15) hev2).1
  have step2 := RegisterMap.runs ((readOwner12 S .actual).code (hi S 15)) (embFl S) s1.reg step2b
  rw [RegisterMap.store_gather] at step2
  let s2 := RegisterMap.store (embFl S) s1.reg s2Sub
  have hs2Heap : s2.heap = s.heap := hs2h
  have hs2nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k => by
    have h1' : s2.reg (nR S k) = s1.reg (nR S k) :=
      RegisterMap.outside (embFl S) s1.reg s2Sub.reg (fun j => (nR_ne_embFl S k j).symm)
    rw [h1']; simp [s1, Store.put, nR_ne_embFl]
  have hs2hi1 : s2.reg (embFl S (hi S 1)) = Registry.Native.page c (m.db.links.actual.owner i) := by
    have h1' : s2.reg (embFl S (hi S 1)) = s2Sub.reg (hi S 1) :=
      RegisterMap.inside (embFl S) s1.reg s2Sub.reg (hi S 1)
    exact h1'.trans hs2_1
  let s3 := s2.put (nR S 6) (Registry.Native.page c (m.db.links.actual.owner i))
  have hev3 : (assign (.copy (embFl S (hi S 1)) (nR S 6)) : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, hs2hi1, s3]
  have step3 := ((assign (.copy (embFl S (hi S 1)) (nR S 6)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
  have hcost2 : (readOwner12 S .actual).cost ≤ 10 := by simp [readOwner12, ops, Script.cost]
  have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs2Heap
  cases d with
  | none =>
    have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s3 = some true := by
      simp [Comparison.target, s3, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 6),
        nR_ne (by decide : (19 : Fin 20) ≠ 6), hs2nR 1, hs2nR 19, r1, r19]
    let t := s3.put (nR S 7) .nil
    have hev4 : (assign (.clear (nR S 7)) : Script (NavRegs S) 12).exec s3 = some t := rfl
    have step4 := Routine.branch_runs (Q := (ops [.read (nR S 1) 8 (nR S 7)] : Script (NavRegs S) 12).code (nR S 17))
      hbr (((assign (.clear (nR S 7)) : Script (NavRegs S) 12).sound (nR S 17) hev4).1)
    have hwhole := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) step2 (Routine.seq_runs (nR S 17) step3 step4))
    refine ⟨t, hwhole.mono (by simp [assign, Script.cost]; omega)
      (by simp [s3, s1, Store.size, Store.put, RegisterMap.gather, hs2Heap]), hs2Heap,
      by simp [t, s3, Store.put, nR_ne (by decide : (6 : Fin 20) ≠ 7)],
      by simp [t, Store.put, Registry.Native.page, Incidence.Native.ownerWord],
      fun k hk6 hk7 _ => by simp [t, s3, Store.put, nR_ne hk7, nR_ne hk6, hs2nR k]⟩
  | some tg =>
    have huMem : tg.placement.node ∈ rootNodes m.tree.root := hdNode tg rfl
    have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s3 = some false := by
      simp [Comparison.target, s3, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 6),
        nR_ne (by decide : (19 : Fin 20) ≠ 6), hs2nR 1, hs2nR 19, r1, r19]
    have hrowU : ∃ rowU, owned.lookup (addr tg.placement.node) = some rowU ∧
        rowU 8 = .ptr (c.nodes.address (.head tg.placement.node)) := by
      cases hrt : m.tree.root with
      | empty => rw [hrt] at huMem; simp [rootNodes] at huMem
      | live h t =>
        have ht := hn.tree; rw [hrt] at ht
        rw [hrt] at huMem
        obtain ⟨_, _, _, _, _, hndU, _⟩ := ht.2.node_mem huMem
        obtain ⟨rowU, rdU, _, _, _, _, _, _, r8, _⟩ := hndU.hdr
        exact ⟨rowU, rdU, r8⟩
    obtain ⟨rowU, rdU, r8⟩ := hrowU
    let t := s3.put (nR S 7) (.ptr (c.nodes.address (.head tg.placement.node)))
    have hlk2 : s2.heap.lookup (addr tg.placement.node) = some rowU := by
      rw [hs2Heap, hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdU)), rdU]
    have hev4 : (ops [.read (nR S 1) 8 (nR S 7)] : Script (NavRegs S) 12).exec s3 = some t := by
      simp [ops, Script.exec, Atom.exec, s3, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 6),
        hs2nR 1, r1, hlk2, r8, t]
    have step4 := Routine.branch_runs (P := (assign (.clear (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
      hbr (((ops [.read (nR S 1) 8 (nR S 7)] : Script (NavRegs S) 12).sound (nR S 17) hev4).1)
    have hwhole := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) step2 (Routine.seq_runs (nR S 17) step3 step4))
    refine ⟨t, hwhole.mono (by simp [assign, ops, Script.cost]; omega)
      (by simp [s3, s1, Store.size, Store.put, RegisterMap.gather, hs2Heap]), hs2Heap,
      by simp [t, s3, Store.put, nR_ne (by decide : (6 : Fin 20) ≠ 7)],
      by simp [t, Store.put, Registry.Native.page, Incidence.Native.ownerWord],
      fun k hk6 hk7 _ => by simp [t, s3, Store.put, nR_ne hk7, nR_ne hk6, hs2nR k]⟩

private theorem writeTestFits_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m u}
    {aLo aHi : RecordKeys.Key} {fb : RecordKeys.Row} {uALo uAHi uFb : ℕ}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hfbV : fb.Valid tag)
    (vlo : ∀ r ∈ aLo.origin, r.Valid tag) (vhi : ∀ r ∈ aHi.origin, r.Valid tag)
    (vextL : ∀ r ∈ (m.tree.extents u).lo.origin, r.Valid tag)
    (vextH : ∀ r ∈ (m.tree.extents u).hi.origin, r.Valid tag)
    (huMem : u ∈ rootNodes m.tree.root)
    (hALo : KeyAt12 s.heap uALo aLo) (hAHi : KeyAt12 s.heap uAHi aHi) (hfb : PointAt12 s.heap uFb fb)
    (r2 : s.reg (nR S 2) = .ptr uALo) (r3 : s.reg (nR S 3) = .ptr uAHi)
    (r6 : s.reg (nR S 6) = .ptr (c.nodes.address (.head u)))
    (r18 : s.reg (nR S 18) = .ptr uFb) (r19 : s.reg (nR S 19) = .nil) :
    let lOrd := (RecordKeys.test (.key aLo) (.key (m.tree.extents u).lo)).ret
    let rOrd := (RecordKeys.test (.key (m.tree.extents u).hi) (.key aHi)).ret
    ∃ t, (writeTestFits S).Runs s t (2 * cmpClock12 + 80) s.size ∧
      t.heap = s.heap ∧
      t.reg (nR S 8) = .scalar 0 ∧
      t.reg (nR S 9) = .scalar (Perturb.Sparse.Physical.encode lOrd) ∧
      t.reg (nR S 10) = .scalar (Perturb.Sparse.Physical.encode rOrd) ∧
      (∀ k : Fin 20, k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) := by
  have huLive : Incidence.Ref.head u ∈ c.nodes.live := (hn.liveHeads u).mpr huMem
  obtain ⟨_, ⟨hRow, hRd, h3⟩, _⟩ := hn.bkt.pages u huLive
  have hndU : ∃ dirW pgArW ar lo hi,
      NodeAt12 c addr loExt hiExt tickets owned u dirW pgArW ar lo hi ∧
      (m.tree.extents u).lo = lo ∧ (m.tree.extents u).hi = hi := by
    cases hrt : m.tree.root with
    | empty => rw [hrt] at huMem; simp [rootNodes] at huMem
    | live h t =>
      have ht := hn.tree; rw [hrt] at ht; rw [hrt] at huMem
      obtain ⟨dW, pW, ar, lo, hi, hnd, _, hloE, hhiE⟩ := ht.2.node_mem huMem
      exact ⟨dW, pW, ar, lo, hi, hnd, hloE, hhiE⟩
  obtain ⟨_, _, _, loU, hiU, hndU, hloEq, hhiEq⟩ := hndU
  obtain ⟨uRow, uRd, _, _, _, u5, u6, _⟩ := hndU.hdr
  have hsubO : ∀ i r, owned.lookup i = some r → s.heap.lookup i = some r := fun i r rd => by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd]
  have htkS : ∀ i r, tickets.lookup i = some r → s.heap.lookup i = some r :=
    fun i r rd => hsubO i r (hn.ticketsSub i r rd)
  have hkLoU : KeyAt12 s.heap (loExt u) (m.tree.extents u).lo := by
    rw [hloEq]; exact hndU.loKey.toKeyAt12 hsubO htkS
  have hkHiU : KeyAt12 s.heap (hiExt u) (m.tree.extents u).hi := by
    rw [hhiEq]; exact hndU.hiKey.toKeyAt12 hsubO htkS
  have hlkH : s.heap.lookup (c.nodes.address (.head u)) = some hRow := hsubO _ hRow hRd
  have hlkU : s.heap.lookup (addr u) = some uRow := hsubO _ uRow uRd
  -- Step 1: load `addr u, loExt u, hiExt u` and copy args for first `runCmpKK`
  let s1 := ((((((s.put (nR S 8) (.ptr (addr u))).put (nR S 9) (.ptr (loExt u))).put
    (nR S 10) (.ptr (hiExt u))).put (embPage S (pReg 0)) (.ptr uALo)).put
    (embPage S (pReg 1)) (.ptr (loExt u))).put (embPage S (pReg 18)) (.ptr uFb)).put
    (embPage S (pReg 19)) .nil
  have hev1 : (ops [.read (nR S 6) 3 (nR S 8),
           .read (nR S 8) 5 (nR S 9),
           .read (nR S 8) 6 (nR S 10),
           .assignment (.copy (nR S 2) (embPage S (pReg 0))),
           .assignment (.copy (nR S 9) (embPage S (pReg 1))),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      r6, hlkH, h3, hlkU, u5, u6, r2, r18, r19, nR_ne_embPage,
      nR_ne (by decide : (8 : Fin 20) ≠ 9), nR_ne (by decide : (2 : Fin 20) ≠ 10),
      nR_ne (by decide : (2 : Fin 20) ≠ 9), nR_ne (by decide : (2 : Fin 20) ≠ 8),
      nR_ne (by decide : (9 : Fin 20) ≠ 10),
      nR_ne (by decide : (18 : Fin 20) ≠ 10), nR_ne (by decide : (18 : Fin 20) ≠ 9), nR_ne (by decide : (18 : Fin 20) ≠ 8),
      nR_ne (by decide : (19 : Fin 20) ≠ 10), nR_ne (by decide : (19 : Fin 20) ≠ 9), nR_ne (by decide : (19 : Fin 20) ≠ 8),
      s1]
  have step1 := ((ops [.read (nR S 6) 3 (nR S 8),
           .read (nR S 8) 5 (nR S 9),
           .read (nR S 8) 6 (nR S 10),
           .assignment (.copy (nR S 2) (embPage S (pReg 0))),
           .assignment (.copy (nR S 9) (embPage S (pReg 1))),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).sound (nR S 17) hev1).1
  have hp01 : embPage S (pReg 0) ≠ embPage S (pReg 1) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
  have hp018 : embPage S (pReg 0) ≠ embPage S (pReg 18) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
  have hp019 : embPage S (pReg 0) ≠ embPage S (pReg 19) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
  have hp118 : embPage S (pReg 1) ≠ embPage S (pReg 18) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
  have hp119 : embPage S (pReg 1) ≠ embPage S (pReg 19) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
  have hp1819 : embPage S (pReg 18) ≠ embPage S (pReg 19) := fun eq => pReg_ne (by decide) ((embPage S).injective eq)
  -- Step 2: first `runCmpKK` (`aLo` vs `ext.lo`)
  obtain ⟨tC1, runC1, htC1h, htC1_15, _⟩ :=
    runCmpKK_runs 0 1 (RegisterMap.gather (embPage S) s1) aLo (m.tree.extents u).lo fb tag
      hfbV vlo vextL hALo hkLoU hfb
      (by simp [RegisterMap.gather, s1, Store.put, hp019, hp018, hp01])
      (by simp [RegisterMap.gather, s1, Store.put, hp119, hp118])
      (by simp [RegisterMap.gather, s1, Store.put, hp1819])
  have runC1L := RegisterMap.runs (runCmpKK 0 1) (embPage S) s1.reg runC1
  rw [RegisterMap.store_gather] at runC1L
  let s2 := RegisterMap.store (embPage S) s1.reg tC1
  have hs2h : s2.heap = s.heap := htC1h
  have hs2nR : ∀ k : Fin 20, s2.reg (nR S k) = s1.reg (nR S k) := fun k =>
    RegisterMap.outside (embPage S) s1.reg tC1.reg (fun j => (nR_ne_embPage S k j).symm)
  have hs2_15 : s2.reg (embPage S (pReg 15)) =
      .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key aLo) (.key (m.tree.extents u).lo)).ret) :=
    (RegisterMap.inside (embPage S) s1.reg tC1.reg (pReg 15)).trans htC1_15
  have hs1nRKeep : ∀ k : Fin 20, k ≠ 8 → k ≠ 9 → k ≠ 10 → s1.reg (nR S k) = s.reg (nR S k) := fun k h8 h9 h10 => by
    simp [s1, Store.put, nR_ne_embPage, nR_ne h10, nR_ne h9, nR_ne h8]
  have hs1_10 : s1.reg (nR S 10) = .ptr (hiExt u) := by simp [s1, Store.put, nR_ne_embPage]
  -- Step 3: save `lOrd` in `nR 9`, prep second `runCmpKK` (`ext.hi` vs `aHi`)
  let lW : Word := .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key aLo) (.key (m.tree.extents u).lo)).ret)
  let s3 := ((((s2.put (nR S 9) lW).put (embPage S (pReg 0)) (.ptr (hiExt u))).put
    (embPage S (pReg 1)) (.ptr uAHi)).put (embPage S (pReg 18)) (.ptr uFb)).put
    (embPage S (pReg 19)) .nil
  have hev3 : (ops [.assignment (.copy (embPage S (pReg 15)) (nR S 9)),
               .assignment (.copy (nR S 10) (embPage S (pReg 0))),
               .assignment (.copy (nR S 3) (embPage S (pReg 1))),
               .assignment (.copy (nR S 18) (embPage S (pReg 18))),
               .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs2_15, lW, hs2nR, hs1_10, hs1nRKeep, r3, r18, r19, nR_ne_embPage,
      nR_ne (by decide : (10 : Fin 20) ≠ 9), nR_ne (by decide : (3 : Fin 20) ≠ 9),
      nR_ne (by decide : (18 : Fin 20) ≠ 9), nR_ne (by decide : (19 : Fin 20) ≠ 9), s3]
  have step3 := ((ops [.assignment (.copy (embPage S (pReg 15)) (nR S 9)),
               .assignment (.copy (nR S 10) (embPage S (pReg 0))),
               .assignment (.copy (nR S 3) (embPage S (pReg 1))),
               .assignment (.copy (nR S 18) (embPage S (pReg 18))),
               .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).sound (nR S 17) hev3).1
  -- Step 4: second `runCmpKK` (`ext.hi` vs `aHi`)
  obtain ⟨tC2, runC2, htC2h, htC2_15, _⟩ :=
    runCmpKK_runs 0 1 (RegisterMap.gather (embPage S) s3) (m.tree.extents u).hi aHi fb tag
      hfbV vextH vhi (hs2h.symm ▸ hkHiU) (hs2h.symm ▸ hAHi) (hs2h.symm ▸ hfb)
      (by simp [RegisterMap.gather, s3, Store.put, hp019, hp018, hp01])
      (by simp [RegisterMap.gather, s3, Store.put, hp119, hp118])
      (by simp [RegisterMap.gather, s3, Store.put, hp1819])
  have runC2L := RegisterMap.runs (runCmpKK 0 1) (embPage S) s3.reg runC2
  rw [RegisterMap.store_gather] at runC2L
  let s4 := RegisterMap.store (embPage S) s3.reg tC2
  have hs4h : s4.heap = s.heap := htC2h.trans hs2h
  have hs4nR : ∀ k : Fin 20, s4.reg (nR S k) = s3.reg (nR S k) := fun k =>
    RegisterMap.outside (embPage S) s3.reg tC2.reg (fun j => (nR_ne_embPage S k j).symm)
  have hs4_15 : s4.reg (embPage S (pReg 15)) =
      .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key (m.tree.extents u).hi) (.key aHi)).ret) :=
    (RegisterMap.inside (embPage S) s3.reg tC2.reg (pReg 15)).trans htC2_15
  -- Step 5: save `rOrd` in `nR 10`, set `nR 8 := 0`
  let rW : Word := .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key (m.tree.extents u).hi) (.key aHi)).ret)
  let t := (s4.put (nR S 10) rW).put (nR S 8) (.scalar 0)
  have hev5 : (ops [.assignment (.copy (embPage S (pReg 15)) (nR S 10)),
                 .assignment (.constant 0 (nR S 8))] : Script (NavRegs S) 12).exec s4 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4_15, rW, t]
  have step5 := ((ops [.assignment (.copy (embPage S (pReg 15)) (nR S 10)),
                 .assignment (.constant 0 (nR S 8))] : Script (NavRegs S) 12).sound (nR S 17) hev5).1
  have hwhole := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) runC1L
      (Routine.seq_runs (nR S 17) step3 (Routine.seq_runs (nR S 17) runC2L step5)))
  refine ⟨t, hwhole.mono (by simp only [ops, Script.cost]; omega)
    (by simp [s3, s1, Store.size, Store.put, RegisterMap.gather, hs2h, hs4h]),
    hs4h,
    by simp [t, Store.put],
    by simp [t, Store.put, nR_ne (by decide : (9 : Fin 20) ≠ 8), nR_ne (by decide : (9 : Fin 20) ≠ 10),
        hs4nR 9, s3, nR_ne_embPage, lW],
    by simp [t, Store.put, nR_ne (by decide : (10 : Fin 20) ≠ 8), rW],
    fun k h8 h9 h10 _ => by
      simp [t, Store.put, nR_ne h8, nR_ne h10, hs4nR k, s3, nR_ne_embPage, nR_ne h9, hs2nR k, hs1nRKeep k h8 h9 h10]⟩

/-- Execution theorem for `polyNavWrite`: implements `RecordKeys.write` exactly, preserving `NavRep S`,
bounding physical work + credit by `polyNavRate S * zC.time`, and leaving `nR 11..16, 18, 19` and `frame` untouched. -/
theorem polyNavWrite_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m i}
    {d : Option RecordKeys.Target} {fb : RecordKeys.Row} {uALo uAHi uCLo uCHi uFb : ℕ}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hiMem : i ∈ lineSet)
    (hfbV : fb.Valid tag) (hfb : PointAt12 s.heap uFb fb)
    (vexts : ∀ u ∈ rootNodes m.tree.root,
      (∀ r ∈ (m.tree.extents u).lo.origin, r.Valid tag) ∧
      (∀ r ∈ (m.tree.extents u).hi.origin, r.Valid tag))
    (hd : match d with
      | none => True
      | some tg =>
        tg.placement.node ∈ rootNodes m.tree.root ∧
        (∀ r ∈ tg.placement.lo.origin, r.Valid tag) ∧
        (∀ r ∈ tg.placement.hi.origin, r.Valid tag) ∧
        KeyAt12 frame uALo tg.placement.lo ∧ KeyAt12 frame uAHi tg.placement.hi ∧
        KeyOwned12 tickets frame uCLo tg.chunk.1 ∧ KeyOwned12 tickets frame uCHi tg.chunk.2)
    (r0 : s.reg (nR S 0) = .ptr (c.nodes.address (.line i)))
    (r1 : s.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)))
    (r2 : ∀ tg, d = some tg → s.reg (nR S 2) = .ptr uALo)
    (r3 : ∀ tg, d = some tg → s.reg (nR S 3) = .ptr uAHi)
    (r4 : ∀ tg, d = some tg → s.reg (nR S 4) = .ptr uCLo)
    (r5 : ∀ tg, d = some tg → s.reg (nR S 5) = .ptr uCHi)
    (r18 : s.reg (nR S 18) = .ptr uFb) (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.write hp.toVerticalHeap point m i d
    ∃ t owned' slot' work,
      (polyNavWrite S).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot') +
          S.spaceC + (m.db.links.actual.owner i).elim 0 (fun u => m.db.links.actual.count u) + 6) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder z.ret.data ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot +
          polyNavRate S * (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ i d).time ∧
      (∀ k : Fin 20, (11 ≤ k.val ∧ k.val ≤ 16) ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  -- Step 1: `writeLoadOwners`
  have hdNode : ∀ tg, d = some tg → tg.placement.node ∈ rootNodes m.tree.root := fun tg htg => by
    subst htg; exact hd.1
  obtain ⟨s1, run1, hs1h, hs1_6, hs1_7, hs1keep⟩ :=
    writeLoadOwners_runs S s hheap hn hiMem hdNode r0 r1 r19
  have hs1Sz : s1.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
    change s1.heap.keys.card ≤ _
    rw [hs1h, hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  have hs1_0 : s1.reg (nR S 0) = .ptr (c.nodes.address (.line i)) := (hs1keep 0 (by decide) (by decide) (by decide)).trans r0
  have hs1_1 : s1.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)) :=
    (hs1keep 1 (by decide) (by decide) (by decide)).trans r1
  have hs1_18 : s1.reg (nR S 18) = .ptr uFb := (hs1keep 18 (by decide) (by decide) (by decide)).trans r18
  have hs1_19 : s1.reg (nR S 19) = .nil := (hs1keep 19 (by decide) (by decide) (by decide)).trans r19
  -- Step 2: `writeAdjust`
  let adj := RecordKeys.adjust hp.toVerticalHeap point m.tree m.db i (d.map RecordKeys.Target.placement)
  let adjC := RecordKeys.adjust (costHeap D) point m.tree (shadowDB m.db) i (d.map RecordKeys.Target.placement)
  have hshAdj : shadowDB adj.ret.data = adjC.ret.data := by
    cases d with
    | none => rfl
    | some tg =>
      cases hown : m.db.links.actual.owner i with
      | none =>
        simp only [adj, adjC, Option.map_some, RecordKeys.adjust, shadowDB, hown, BucketMemory.place]
        congr 1; funext v
        by_cases hvu : v = tg.placement.node
        · subst hvu; simpa using shadowStore_put hp.toVerticalHeap (m.db.heaps tg.placement.node) (hval.2.1 tg.placement.node).1 (point i)
        · simp [hvu]
      | some u =>
        simp only [adj, adjC, Option.map_some, RecordKeys.adjust, shadowDB, hown]
        split
        · rfl
        · have hshEr : shadowDB (BucketMemory.erase hp.toVerticalHeap point m.db i).ret =
              (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret := by
            simp only [BucketMemory.erase, shadowDB, hown]
            congr 1; funext v
            by_cases hvu : v = u
            · rw [hvu]
              have hmemP : point i ∈ Columns.Dictionary.contents (m.db.heaps u).members :=
                (hval.2.2 (point i) u).mpr ⟨i, hown, rfl⟩
              simpa using shadowStore_erase hp.toVerticalHeap (m.db.heaps u) (hval.2.1 u) (point i) hmemP
            · simp [hvu]
          have hvalEr := (BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i).1
          change shadowDB (BucketMemory.place hp.toVerticalHeap point
            (BucketMemory.erase hp.toVerticalHeap point m.db i).ret i (some tg.placement.node)).ret =
            (BucketMemory.place (costHeap D) point
              (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret i (some tg.placement.node)).ret
          rw [← hshEr]
          dsimp only [BucketMemory.place, shadowDB]
          congr 1; funext v
          by_cases hvu : v = tg.placement.node
          · subst hvu
            simpa using shadowStore_put hp.toVerticalHeap
              ((BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps tg.placement.node)
              (hvalEr.2.1 tg.placement.node).1 (point i)
          · simp [hvu]
  have hadjRun : ∃ s2 owned2 slot2 wAdj,
      (writeAdjust S).Runs s1 s2 wAdj
        (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot2) +
          (m.db.links.actual.owner i).elim 0 (fun u => m.db.links.actual.count u) + 2) ∧
      s2.heap = owned2 ∪ frame ∧ owned2.Disjoint frame ∧
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned2
        resSet lineSet slot2 rootW nodeArW lineArW nodeOrder lineOrder { m with db := adj.ret.data } ∧
      nonFleet owned2 resSet slot2 = nonFleet owned resSet slot ∧
      fleetCap resSet slot2 ≤ fleetCap resSet slot + S.spaceC ∧
      wAdj + fleetCredit resSet slot2 ≤ fleetCredit resSet slot + (polyRate S + 2 * cmpClock12 + 120) * adjC.time ∧
      (∀ k : Fin 20, k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → s2.reg (nR S k) = s1.reg (nR S k)) := by
    cases d with
    | none =>
      have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s1 = some true := by
        simp [Comparison.target, hs1_1, hs1_19]
      refine ⟨s1, owned, slot, 1,
        (Routine.branch_runs hbr (Routine.skip_runs s1)).mono le_rfl (by omega),
        hs1h.trans hheap, hdis, hn, rfl, by omega, by simp [adjC, RecordKeys.adjust]; omega, fun _ _ _ _ _ => rfl⟩
    | some tg =>
      obtain ⟨huTgt, vALo, vAHi, hALoF, hAHiF, _, _⟩ := hd
      have huTgtLive : Incidence.Ref.head tg.placement.node ∈ c.nodes.live := (hn.liveHeads _).mpr huTgt
      have hbr1 : (Comparison.equal (nR S 1) (nR S 19)).target s1 = some false := by
        simp [Comparison.target, hs1_1, hs1_19]
      cases hown : m.db.links.actual.owner i with
      | none =>
        have hbr2 : (Comparison.equal (nR S 6) (nR S 19)).target s1 = some true := by
          simp [Comparison.target, hs1_6, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_19]
        -- `navCallPlace`
        let s1a := (s1.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))).put
          (embFl S (hi S 1)) (.ptr (c.nodes.address (.head tg.placement.node)))
        have hev1a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
               .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).exec s1 = some s1a := by
          simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
            hs1_0, hs1_7, Registry.Native.page, Incidence.Native.ownerWord, nR_ne_embFl, s1a]
        have step1a := ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
               .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).sound (nR S 17) hev1a).1
        have hhi01 : embFl S (hi S 0) ≠ embFl S (hi S 1) := by
          intro eq; have := congrArg Fin.val ((embFl S).injective eq); simp [PolyFleet.hi] at this
        obtain ⟨tPl, owned2, slot2, wPl, runPl, htPlh, hdis2, hbkt2, hnf2, hkept2, hcap2, hcred2, _⟩ :=
          polyPlace_runs S (RegisterMap.gather (embFl S) s1a) (hs1h.trans hheap) hdis hn.bkt hval hown
            ((hn.liveLines i).mpr hiMem) huTgtLive
            (by simp [RegisterMap.gather, s1a, Store.put, hhi01])
            (by simp [RegisterMap.gather, s1a, Store.put])
        have runPlL := RegisterMap.runs (polyPlace S) (embFl S) s1a.reg runPl
        rw [RegisterMap.store_gather] at runPlL
        let s2 := RegisterMap.store (embFl S) s1a.reg tPl
        have hrun : (writeAdjust S).Runs s1 s2 _ _ :=
          Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr1
            (Routine.branch_runs hbr2 (Routine.seq_runs (nR S 17) step1a runPlL))
        have hfresh2 : ∀ u, u ∉ rootNodes m.tree.root →
            (BucketMemory.place hp.toVerticalHeap point m.db i (some tg.placement.node)).ret.heaps u =
              SecondaryStore.empty hp.toVerticalHeap :=
          db_freshEmpty_of_active hn.liveHeads hn.freshEmpty huTgtLive _
        have hn2 := hn.after_fleet hbkt2 hkept2 hfresh2
        have hcapUp2 : fleetCap resSet slot2 ≤ fleetCap resSet slot + S.spaceC := by
          -- `fleetCap` sums `S.spaceC * (1 + history)` over `resSet = nodes.image addr`
          have hsum : ∀ (st1 st2 : BucketMemory.State V) (sl1 sl2 : ℕ → Slot S),
              BucketRep S c e addr point owned resSet sl1 st1 →
              BucketRep S c e addr point owned2 resSet sl2 st2 →
              (∀ v ∈ rootNodes m.tree.root, (st2.heaps v).epoch.history ≤ (st1.heaps v).epoch.history +
                if v = tg.placement.node then 1 else 0) →
              fleetCap resSet sl2 ≤ fleetCap resSet sl1 + S.spaceC := by
            intro st1 st2 sl1 sl2 hb1 hb2 hle
            unfold fleetCap
            have h1 : ∑ r ∈ resSet, S.spaceC * (1 + S.history (sl2 r).state) ≤
                ∑ r ∈ resSet, (S.spaceC * (1 + S.history (sl1 r).state) +
                  if r = addr tg.placement.node then S.spaceC else 0) := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [hn.resEq] at hr
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
              have hvL : Incidence.Ref.head v ∈ c.nodes.live := (hn.liveHeads v).mpr (List.mem_toFinset.mp hv)
              have hh1 := (hb1.pages v hvL).2.2.2.2
              have hh2 := (hb2.pages v hvL).2.2.2.2
              have hvle := hle v (List.mem_toFinset.mp hv)
              rw [hh1, hh2]
              by_cases hvEq : v = tg.placement.node
              · subst hvEq; simp only [ite_true] at hvle ⊢
                have h1' := Nat.mul_le_mul_left S.spaceC (show 1 + (st2.heaps tg.placement.node).epoch.history ≤ (1 + (st1.heaps tg.placement.node).epoch.history) + 1 by omega)
                calc S.spaceC * (1 + (st2.heaps tg.placement.node).epoch.history)
                    ≤ S.spaceC * ((1 + (st1.heaps tg.placement.node).epoch.history) + 1) := h1'
                  _ = S.spaceC * (1 + (st1.heaps tg.placement.node).epoch.history) + S.spaceC := by rw [Nat.mul_add, Nat.mul_one]
              · have hrNe : addr v ≠ addr tg.placement.node := fun eq => hvEq (hb1.pageInj v tg.placement.node hvL huTgtLive eq)
                simp only [hvEq, hrNe, ite_false, Nat.add_zero] at hvle ⊢
                exact Nat.mul_le_mul_left S.spaceC (by omega)
            rw [Finset.sum_add_distrib] at h1
            have h2 : (∑ r ∈ resSet, if r = addr tg.placement.node then S.spaceC else 0) ≤ S.spaceC := by
              rw [Finset.sum_ite_eq']; split <;> omega
            omega
          refine hsum m.db (BucketMemory.place hp.toVerticalHeap point m.db i (some tg.placement.node)).ret slot slot2 hn.bkt hbkt2 ?_
          intro v _
          by_cases hv : v = tg.placement.node
          · subst hv; simp only [ite_true, BucketMemory.place, Function.update_self, SecondaryStore.put]
            split
            · dsimp only; omega
            · dsimp only [SecondaryStore.insert, Rebuild.Epoch.insert]; omega
          · simp [BucketMemory.place, hv]
        refine ⟨s2, owned2, slot2, _,
          hrun.mono le_rfl (by
            have hs1aSz : s1a.size = s1.size := rfl
            have hs1aSz' : (RegisterMap.gather (embFl S) s1a).size = s1.size := rfl
            omega),
          htPlh, hdis2, by simpa [adj, RecordKeys.adjust, hown] using hn2, hnf2, hcapUp2, ?_, ?_⟩
        · have hadjC : adjC.time = (BucketMemory.place (costHeap D) point (shadowDB m.db) i (some tg.placement.node)).time + 2 := by
            simp [adjC, RecordKeys.adjust, shadowDB, hown]
          have hcost1a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                 .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
          have hrate : S.rate + 180 ≤ polyRate S + 2 * cmpClock12 + 120 := by dsimp [polyRate]; omega
          have hmul := Nat.mul_le_mul_right (BucketMemory.place (costHeap D) point (shadowDB m.db) i (some tg.placement.node)).time hrate
          rw [hadjC, Nat.mul_add]
          have hpos : 1 ≤ polyRate S + 2 * cmpClock12 + 120 := by omega
          nlinarith only [hcred2, hcost1a, hmul, hpos]
        · intro k _ _ _ _
          have h1' : s2.reg (nR S k) = s1a.reg (nR S k) :=
            RegisterMap.outside (embFl S) s1a.reg tPl.reg (fun j => (nR_ne_embFl S k j).symm)
          rw [h1']; simp [s1a, Store.put, nR_ne_embFl]
      | some u =>
        have huLive : Incidence.Ref.head u ∈ c.nodes.live := hn.bkt.reg.room .actual i u hown
        have huMem : u ∈ rootNodes m.tree.root := (hn.liveHeads u).mp huLive
        have hbr2 : (Comparison.equal (nR S 6) (nR S 19)).target s1 = some false := by
          simp [Comparison.target, hs1_6, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_19]
        have hs1_6u : s1.reg (nR S 6) = .ptr (c.nodes.address (.head u)) := by
          simpa [hown, Registry.Native.page, Incidence.Native.ownerWord] using hs1_6
        have hsubF : ∀ j r, frame.lookup j = some r → s1.heap.lookup j = some r := fun j r rd => by
          rw [hs1h, hheap, Finmap.lookup_union_right (fun hm => hdis j hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd))), rd]
        obtain ⟨s1f, runF, hs1fh, hs1f_8, hs1f_9, hs1f_10, hs1fkeep⟩ :=
          writeTestFits_runs S s1 (hs1h.trans hheap) hn hfbV vALo vAHi (vexts u huMem).1 (vexts u huMem).2
            huMem (hALoF.mono hsubF) (hAHiF.mono hsubF) (hs1h.symm ▸ hfb)
            ((hs1keep 2 (by decide) (by decide) (by decide)).trans (r2 tg rfl))
            ((hs1keep 3 (by decide) (by decide) (by decide)).trans (r3 tg rfl))
            hs1_6u hs1_18 hs1_19
        have hltL : (Comparison.less (nR S 9) (nR S 8)).target s1f =
            some (decide ((RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret = .lt)) := by
          cases ho : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret <;>
            simp [Comparison.target, hs1f_9, hs1f_8, ho, Perturb.Sparse.Physical.encode]
        have hltR : (Comparison.less (nR S 10) (nR S 8)).target s1f =
            some (decide ((RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret = .lt)) := by
          cases ho : (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret <;>
            simp [Comparison.target, hs1f_10, hs1f_8, ho, Perturb.Sparse.Physical.encode]
        have hs1fSz : s1f.size = s1.size := congrArg (fun h : Rows 12 => h.keys.card) hs1fh
        by_cases hfits : ((m.tree.extents u).fits tg.placement.lo tg.placement.hi).ret = true
        · have hnotL : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret ≠ .lt := by
            simp [RecordKeys.Site.fits] at hfits; exact hfits.1
          have hnotR : (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret ≠ .lt := by
            simp [RecordKeys.Site.fits] at hfits; exact hfits.2
          have hbrL : (Comparison.less (nR S 9) (nR S 8)).target s1f = some false := by simpa [hnotL] using hltL
          have hbrR : (Comparison.less (nR S 10) (nR S 8)).target s1f = some false := by simpa [hnotR] using hltR
          have hrun : (writeAdjust S).Runs s1 s1f _ _ :=
            Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr1
              (Routine.branch_runs (P := navCallPlace S) hbr2
                (Routine.seq_runs (nR S 17) runF
                  (Routine.branch_runs hbrL (Routine.branch_runs hbrR (Routine.skip_runs s1f)))))
          refine ⟨s1f, owned, slot, _, hrun.mono le_rfl (by omega),
            hs1fh.trans (hs1h.trans hheap), hdis,
            by simpa [adj, RecordKeys.adjust, hown, hfits] using hn, rfl, by omega, ?_, hs1fkeep⟩
          have hadjC : adjC.time ≥ 5 := by simp [adjC, RecordKeys.adjust, shadowDB, hown, hfits]
          have h1 : 2 * cmpClock12 + 90 ≤ (polyRate S + 2 * cmpClock12 + 120) * 5 := by omega
          have h2 := Nat.mul_le_mul_left (polyRate S + 2 * cmpClock12 + 120) hadjC
          omega
        · -- `fits = false` → run `navCallErase` then `navCallPlace`!
          have hfitsF : ((m.tree.extents u).fits tg.placement.lo tg.placement.hi).ret = false :=
            Bool.eq_false_iff.mpr hfits
          have horLt : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret = .lt ∨
              (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret = .lt := by
            simp only [RecordKeys.Site.fits, decide_eq_true_eq, not_and_or, not_not] at hfits; exact hfits
          -- Step 2a: `navCallErase`
          have hs1f_0 : s1f.reg (nR S 0) = .ptr (c.nodes.address (.line i)) :=
            (hs1fkeep 0 (by decide) (by decide) (by decide) (by decide)).trans hs1_0
          have hs1f_7 : s1f.reg (nR S 7) = .ptr (c.nodes.address (.head tg.placement.node)) := by
            simpa [Registry.Native.page, Incidence.Native.ownerWord] using
              (hs1fkeep 7 (by decide) (by decide) (by decide) (by decide)).trans hs1_7
          let sEr0 := s1f.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))
          have hevEr0 : (assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).exec s1f = some sEr0 := by
            simp [assign, Script.exec, Atom.exec, Assignment.eval, hs1f_0, sEr0]
          have stepEr0 := ((assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).sound (nR S 17) hevEr0).1
          obtain ⟨tEr, ownedEr, slotEr, wEr, runEr, htErh, hdisEr, hbktEr, hnfEr, hkeptEr, hcapEr, hcredEr, _⟩ :=
            polyErase_runs S (RegisterMap.gather (embFl S) sEr0) (hs1fh.trans (hs1h.trans hheap)) hdis
              hn.bkt hval ((hn.liveLines i).mpr hiMem) (by simp [RegisterMap.gather, sEr0, Store.put])
          have runErL := RegisterMap.runs (polyErase S) (embFl S) sEr0.reg runEr
          rw [RegisterMap.store_gather] at runErL
          let sEr := RegisterMap.store (embFl S) sEr0.reg tEr
          have hsErnR : ∀ k : Fin 20, sEr.reg (nR S k) = s1f.reg (nR S k) := fun k => by
            have h1' : sEr.reg (nR S k) = sEr0.reg (nR S k) :=
              RegisterMap.outside (embFl S) sEr0.reg tEr.reg (fun j => (nR_ne_embFl S k j).symm)
            rw [h1']; simp [sEr0, Store.put, nR_ne_embFl]
          have hfreshEr : ∀ v, v ∉ rootNodes m.tree.root →
              (BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps v =
                SecondaryStore.empty hp.toVerticalHeap := by
            intro v hv; simp only [BucketMemory.erase, hown]
            exact db_freshEmpty_of_active hn.liveHeads hn.freshEmpty huLive _ v hv
          have hnEr := hn.after_fleet hbktEr hkeptEr hfreshEr
          have hvalEr := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
          -- Step 2b: `navCallPlace`
          let sPl0 := (sEr.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))).put
            (embFl S (hi S 1)) (.ptr (c.nodes.address (.head tg.placement.node)))
          have hevPl0 : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                 .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).exec sEr = some sPl0 := by
            simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hsErnR, hs1f_0, hs1f_7, nR_ne_embFl, sPl0]
          have stepPl0 := ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                 .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).sound (nR S 17) hevPl0).1
          have hhi01 : embFl S (hi S 0) ≠ embFl S (hi S 1) := by
            intro eq; have := congrArg Fin.val ((embFl S).injective eq); simp [PolyFleet.hi] at this
          obtain ⟨tPl, owned2, slot2, wPl, runPl, htPlh, hdis2, hbkt2, hnf2, hkept2, hcap2, hcred2, _⟩ :=
            polyPlace_runs S (RegisterMap.gather (embFl S) sPl0) htErh hdisEr hbktEr hvalEr.1
              (by rw [hvalEr.2.2.2.1, Function.update_self])
              ((hn.liveLines i).mpr hiMem) huTgtLive
              (by simp [RegisterMap.gather, sPl0, Store.put, hhi01])
              (by simp [RegisterMap.gather, sPl0, Store.put])
          have runPlL := RegisterMap.runs (polyPlace S) (embFl S) sPl0.reg runPl
          rw [RegisterMap.store_gather] at runPlL
          let s2 := RegisterMap.store (embFl S) sPl0.reg tPl
          have hfresh2 : ∀ v, v ∉ rootNodes m.tree.root →
              (BucketMemory.place hp.toVerticalHeap point (BucketMemory.erase hp.toVerticalHeap point m.db i).ret i
                (some tg.placement.node)).ret.heaps v = SecondaryStore.empty hp.toVerticalHeap :=
            db_freshEmpty_of_active (m := { m with db := (BucketMemory.erase hp.toVerticalHeap point m.db i).ret })
              hn.liveHeads hfreshEr huTgtLive _
          have hn2 := hnEr.after_fleet hbkt2 hkept2 hfresh2
          have hseqEP := Routine.seq_runs (nR S 17)
            (Routine.seq_runs (nR S 17) stepEr0 runErL)
            (Routine.seq_runs (nR S 17) stepPl0 runPlL)
          have hbrEP : ∃ wB,
              (Routine.branch (.less (nR S 9) (nR S 8))
                (.seq (nR S 17) (navCallErase S) (navCallPlace S))
                (.branch (.less (nR S 10) (nR S 8))
                  (.seq (nR S 17) (navCallErase S) (navCallPlace S))
                  (Routine.skip (NavRegs S) 12))).Runs s1f s2 wB
                (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot2) +
                  m.db.links.actual.count u + 2) ∧
              wB ≤ wEr + wPl + 14 := by
            have hsErSz : sEr.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
              change tEr.heap.keys.card ≤ _
              rw [htErh, Finmap.keys_union, Finset.card_union_of_disjoint]
              · have := hbktEr.owned_card_le; omega
              · rw [Finset.disjoint_left]; intro x h1 h2; exact hdisEr x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
            have hpk : max (max s1f.size (frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot +
                  (m.db.links.actual.owner i).elim 0 (fun v => m.db.links.actual.count v) + 1))
                (max sEr.size (frame.keys.card + nonFleet ownedEr resSet slotEr + fleetCap resSet slot2 + 1)) ≤
                frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot2) +
                  m.db.links.actual.count u + 2 := by
              simp only [hown, Option.elim_some, hnfEr]; omega
            have hcostEr0 : (assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
            have hcostPl0 : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                   .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
            have hsEr0Sz : (RegisterMap.gather (embFl S) sEr0).size = s1f.size := rfl
            have hsEr0Sz' : sEr0.size = s1f.size := rfl
            have hsPl0Sz : (RegisterMap.gather (embFl S) sPl0).size = sEr.size := rfl
            have hsPl0Sz' : sPl0.size = sEr.size := rfl
            by_cases hL : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret = .lt
            · have hbrL : (Comparison.less (nR S 9) (nR S 8)).target s1f = some true := by simpa [hL] using hltL
              exact ⟨_, (Routine.branch_runs hbrL hseqEP).mono le_rfl (by omega), by omega⟩
            · have hR : (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret = .lt :=
                horLt.elim (fun h => (hL h).elim) id
              have hbrL : (Comparison.less (nR S 9) (nR S 8)).target s1f = some false := by simpa [hL] using hltL
              have hbrR : (Comparison.less (nR S 10) (nR S 8)).target s1f = some true := by simpa [hR] using hltR
              exact ⟨_, (Routine.branch_runs hbrL (Routine.branch_runs hbrR hseqEP)).mono le_rfl (by omega), by omega⟩
          obtain ⟨wB, runB, hwB⟩ := hbrEP
          have hrun := Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr1
            (Routine.branch_runs (P := navCallPlace S) hbr2 (Routine.seq_runs (nR S 17) runF runB))
          have hshEr : shadowDB (BucketMemory.erase hp.toVerticalHeap point m.db i).ret =
              (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret := by
            simp only [BucketMemory.erase, shadowDB, hown]
            congr 1; funext v
            by_cases hvu : v = u
            · subst hvu
              have hmemP : point i ∈ Columns.Dictionary.contents (m.db.heaps v).members :=
                (hval.2.2 (point i) v).mpr ⟨i, hown, rfl⟩
              simpa using shadowStore_erase hp.toVerticalHeap (m.db.heaps v) (hval.2.1 v) (point i) hmemP
            · simp [hvu]
          have hcapUp2 : fleetCap resSet slot2 ≤ fleetCap resSet slot + S.spaceC := by
            have hcapPl : fleetCap resSet slot2 ≤ fleetCap resSet slotEr + S.spaceC := by
              unfold fleetCap
              have h1 : ∑ r ∈ resSet, S.spaceC * (1 + S.history (slot2 r).state) ≤
                  ∑ r ∈ resSet, (S.spaceC * (1 + S.history (slotEr r).state) +
                    if r = addr tg.placement.node then S.spaceC else 0) := by
                refine Finset.sum_le_sum fun r hr => ?_
                rw [hn.resEq] at hr
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
                have hvL : Incidence.Ref.head v ∈ c.nodes.live := (hn.liveHeads v).mpr (List.mem_toFinset.mp hv)
                have hh1 := (hbktEr.pages v hvL).2.2.2.2
                have hh2 := (hbkt2.pages v hvL).2.2.2.2
                rw [hh1, hh2]
                by_cases hvEq : v = tg.placement.node
                · subst hvEq; simp only [ite_true, BucketMemory.place, Function.update_self, SecondaryStore.put]
                  split
                  · dsimp only; omega
                  · dsimp only [SecondaryStore.insert, Rebuild.Epoch.insert]
                    have hEq : 1 + (((BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps tg.placement.node).epoch.history + 1) =
                        (1 + ((BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps tg.placement.node).epoch.history) + 1 := by omega
                    rw [hEq, Nat.mul_add, Nat.mul_one]
                · have hrNe : addr v ≠ addr tg.placement.node := fun eq => hvEq (hbktEr.pageInj v tg.placement.node hvL huTgtLive eq)
                  simp [hvEq, hrNe, BucketMemory.place]
              rw [Finset.sum_add_distrib] at h1
              have h2 : (∑ r ∈ resSet, if r = addr tg.placement.node then S.spaceC else 0) ≤ S.spaceC := by
                rw [Finset.sum_ite_eq']; split <;> omega
              omega
            omega
          refine ⟨s2, owned2, slot2, _,
            hrun.mono le_rfl (by simp only [Option.elim_some]; omega),
            htPlh, hdis2, by simpa [adj, RecordKeys.adjust, hown, hfitsF] using hn2,
            hnf2.trans hnfEr, hcapUp2, ?_, ?_⟩
          · have hadjC : adjC.time = (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).time +
                (BucketMemory.place (costHeap D) point (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret i
                  (some tg.placement.node)).time + ((m.tree.extents u).fits tg.placement.lo tg.placement.hi).time + 5 := by
              simp [adjC, RecordKeys.adjust, shadowDB, hown, hfitsF]
            rw [← hshEr] at hadjC
            have hR1 : polyRate S ≤ polyRate S + 2 * cmpClock12 + 120 := by omega
            have hR2 : S.rate + 180 ≤ polyRate S + 2 * cmpClock12 + 120 := by dsimp [polyRate]; omega
            have hm1 := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).time hR1
            have hm2 := Nat.mul_le_mul_right (BucketMemory.place (costHeap D) point
              (shadowDB (BucketMemory.erase hp.toVerticalHeap point m.db i).ret) i (some tg.placement.node)).time hR2
            rw [hadjC, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            omega
          · intro k hk8 hk9 hk10 hk17
            have h1' : s2.reg (nR S k) = sPl0.reg (nR S k) :=
              RegisterMap.outside (embFl S) sPl0.reg tPl.reg (fun j => (nR_ne_embFl S k j).symm)
            rw [h1']; simp only [sPl0, Store.put, Function.update_of_ne (nR_ne_embFl S k _)]
            exact (hsErnR k).trans (hs1fkeep k hk8 hk9 hk10 hk17)
  obtain ⟨s2, owned2, slot2, wAdj, run2, hs2h, hdis2, hn2, hnf2, hcapUp2, hcred2, hs2keep⟩ := hadjRun
  have hs2_0 : s2.reg (nR S 0) = .ptr (c.nodes.address (.line i)) :=
    (hs2keep 0 (by decide) (by decide) (by decide) (by decide)).trans hs1_0
  have hs2_1 : s2.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)) :=
    (hs2keep 1 (by decide) (by decide) (by decide) (by decide)).trans hs1_1
  have hs2_6 : s2.reg (nR S 6) = Registry.Native.page c (m.db.links.actual.owner i) :=
    (hs2keep 6 (by decide) (by decide) (by decide) (by decide)).trans hs1_6
  have hs2_7 : s2.reg (nR S 7) = Registry.Native.page c ((d.map RecordKeys.Target.placement).map RecordKeys.Placement.node) :=
    (hs2keep 7 (by decide) (by decide) (by decide) (by decide)).trans hs1_7
  have hs2_19 : s2.reg (nR S 19) = .nil :=
    (hs2keep 19 (by decide) (by decide) (by decide) (by decide)).trans hs1_19
  -- Step 3: `navCallEditHome` (`BucketMemory.editHome`)
  let destOpt := (d.map RecordKeys.Target.placement).map RecordKeys.Placement.node
  have hroomDest : Registry.Native.Room c destOpt := by
    intro v hv; cases d with
    | none => simp [destOpt] at hv
    | some tg => simp [destOpt] at hv; subst hv; exact (hn.liveHeads _).mpr hd.1
  let s2a := (s2.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))).put
    (embFl S (hi S 1)) (Registry.Native.page c destOpt)
  have hev3a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
         .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).exec s2 = some s2a := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_0, hs2_7, destOpt, nR_ne_embFl, s2a]
  have step3a := ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
         .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).sound (nR S 17) hev3a).1
  have hhi01 : embFl S (hi S 0) ≠ embFl S (hi S 1) := by
    intro eq; have := congrArg Fin.val ((embFl S).injective eq); simp [PolyFleet.hi] at this
  obtain ⟨tEh, owned3, runEh, htEhh, hdis3, hbkt3, hnf3, hkept3, _⟩ :=
    polyEditHome_runs S (RegisterMap.gather (embFl S) s2a) hs2h hdis2 hn2.bkt ((hn.liveLines i).mpr hiMem)
      hroomDest (by simp [RegisterMap.gather, s2a, Store.put, hhi01]) (by simp [RegisterMap.gather, s2a, Store.put])
  have runEhL := RegisterMap.runs (polyEditHome S) (embFl S) s2a.reg runEh
  rw [RegisterMap.store_gather] at runEhL
  let s3 := RegisterMap.store (embFl S) s2a.reg tEh
  have run3 := Routine.seq_runs (nR S 17) step3a runEhL
  have hn3 := hn2.after_fleet hbkt3 hkept3 hn2.freshEmpty
  have hs3nR : ∀ k : Fin 20, s3.reg (nR S k) = s2.reg (nR S k) := fun k => by
    have h1' : s3.reg (nR S k) = s2a.reg (nR S k) :=
      RegisterMap.outside (embFl S) s2a.reg tEh.reg (fun j => (nR_ne_embFl S k j).symm)
    rw [h1']; simp [s2a, Store.put, nR_ne_embFl]
  have hs2Sz : s2.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot2 := by
    change s2.heap.keys.card ≤ _
    rw [hs2h, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn2.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis2 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  have hs3Sz : s3.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot2 := by
    change tEh.heap.keys.card ≤ _
    rw [htEhh, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hbkt3.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis3 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  -- Step 4: `tidy` (`polyRepair` if `m.db.links.actual.owner i = some u`)
  have hvalAdj : BucketMemory.Valid hp.toVerticalHeap point adj.ret.data := by
    cases d with
    | none => exact hval
    | some tg =>
      cases hown : m.db.links.actual.owner i with
      | none =>
        simp only [adj, Option.map_some, RecordKeys.adjust, hown]
        exact (BucketMemory.place_ok hp.toVerticalHeap point m.db hval i hown (some tg.placement.node)).1
      | some u =>
        simp only [adj, Option.map_some, RecordKeys.adjust, hown]
        split
        · exact hval
        · have h1 := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
          exact (BucketMemory.place_ok hp.toVerticalHeap point _ h1.1 i
            (by rw [h1.2.2.2.1, Function.update_self]) (some tg.placement.node)).1
  have hval3 : BucketMemory.Valid hp.toVerticalHeap point (BucketMemory.editHome adj.ret.data i destOpt).ret :=
    (BucketMemory.editHome_ok hp.toVerticalHeap point adj.ret.data hvalAdj i destOpt).1
  let dbHome := (BucketMemory.editHome adj.ret.data i destOpt).ret
  let dbTidy := (BucketMemory.tidy hp.toVerticalHeap point dbHome (m.db.links.actual.owner i)).ret
  let tidyC := BucketMemory.tidy (costHeap D) point (shadowDB dbHome) (m.db.links.actual.owner i)
  have htidyRun : ∃ s4 owned4 slot4 wTidy,
      (Routine.branch (.equal (nR S 6) (nR S 19)) (Routine.skip (NavRegs S) 12) (navCallRepair S)).Runs s3 s4 wTidy
        (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot2) (fleetCap resSet slot4) +
          (m.db.links.actual.owner i).elim 0 (fun u => m.db.links.actual.count u) + 2) ∧
      s4.heap = owned4 ∪ frame ∧ owned4.Disjoint frame ∧
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned4
        resSet lineSet slot4 rootW nodeArW lineArW nodeOrder lineOrder { m with db := dbTidy } ∧
      nonFleet owned4 resSet slot4 = nonFleet owned resSet slot ∧
      wTidy + fleetCredit resSet slot4 ≤ fleetCredit resSet slot2 + polyRate S * tidyC.time + 10 ∧
      (∀ k : Fin 20, s4.reg (nR S k) = s3.reg (nR S k)) := by
    cases hown : m.db.links.actual.owner i with
    | none =>
      have hbr : (Comparison.equal (nR S 6) (nR S 19)).target s3 = some true := by
        simp [Comparison.target, hs3nR, hs2_6, hs2_19, hown, Registry.Native.page, Incidence.Native.ownerWord]
      refine ⟨s3, owned3, slot2, 1,
        (Routine.branch_runs hbr (Routine.skip_runs s3)).mono le_rfl (by omega),
        htEhh, hdis3, by simpa [dbTidy, BucketMemory.tidy, hown] using hn3,
        hnf3.trans hnf2, by simp [tidyC, BucketMemory.tidy, hown]; omega, fun _ => rfl⟩
    | some u =>
      have huLive : Incidence.Ref.head u ∈ c.nodes.live := hn.bkt.reg.room .actual i u hown
      have hbr : (Comparison.equal (nR S 6) (nR S 19)).target s3 = some false := by
        simp [Comparison.target, hs3nR, hs2_6, hs2_19, hown, Registry.Native.page, Incidence.Native.ownerWord]
      have hs3_6u : s3.reg (nR S 6) = .ptr (c.nodes.address (.head u)) := by
        simpa [hown, Registry.Native.page, Incidence.Native.ownerWord] using (hs3nR 6).trans hs2_6
      let s3a := s3.put (embFl S (hi S 1)) (.ptr (c.nodes.address (.head u)))
      have hev3r : (assign (.copy (nR S 6) (embFl S (hi S 1))) : Script (NavRegs S) 12).exec s3 = some s3a := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, hs3_6u, s3a]
      have step3r := ((assign (.copy (nR S 6) (embFl S (hi S 1))) : Script (NavRegs S) 12).sound (nR S 17) hev3r).1
      obtain ⟨tRp, owned4, slot4, wRp, runRp, htRph, hdis4, hbkt4, hnf4, hkept4, hcred4, _⟩ :=
        polyRepair_runs S (RegisterMap.gather (embFl S) s3a) htEhh hdis3 hbkt3 hval3 huLive
          (by simp [RegisterMap.gather, s3a, Store.put])
      have runRpL := RegisterMap.runs (polyRepair S) (embFl S) s3a.reg runRp
      rw [RegisterMap.store_gather] at runRpL
      let s4 := RegisterMap.store (embFl S) s3a.reg tRp
      have hcntLe : dbHome.links.actual.count u ≤ m.db.links.actual.count u := by
        have h1 : dbHome.links.actual = adj.ret.data.links.actual := rfl
        rw [h1]
        cases d with
        | none => exact le_rfl
        | some tg =>
          simp only [adj, Option.map_some, RecordKeys.adjust, hown]
          split
          · exact le_rfl
          · have hErOk := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
            have hPlOk := BucketMemory.place_ok hp.toVerticalHeap point
              (BucketMemory.erase hp.toVerticalHeap point m.db i).ret hErOk.1 i
              (by rw [hErOk.2.2.2.1, Function.update_self]) (some tg.placement.node)
            obtain ⟨hnd2, hlen2, hmem2, _⟩ := Registry.counts hPlOk.1.1 u
            obtain ⟨hnd0, hlen0, hmem0, _⟩ := Registry.counts hval.1 u
            rw [← hlen2, ← hlen0, ← List.toFinset_card_of_nodup hnd2, ← List.toFinset_card_of_nodup hnd0]
            refine Finset.card_le_card fun j hj => List.mem_toFinset.mpr ((hmem0 j).mpr ?_)
            have hj2 := (hmem2 j).mp (List.mem_toFinset.mp hj)
            rw [hPlOk.2.2.1] at hj2
            by_cases hji : j = i
            · subst hji; exact hown
            · rw [Function.update_of_ne hji, hErOk.2.2.2.1, Function.update_of_ne hji] at hj2
              exact hj2
      have hfresh4 : ∀ v, v ∉ rootNodes m.tree.root →
          (BucketMemory.repair hp.toVerticalHeap point dbHome u).ret.heaps v =
            SecondaryStore.empty hp.toVerticalHeap := by
        intro v hv
        simp only [BucketMemory.repair]
        split
        · have hcl := BucketMemory.clean_ok hp.toVerticalHeap point dbHome hval3 u
          -- `clean` only updates active buckets whose canonical owner is in `c.nodes.live`
          have hno : ∀ w, Incidence.Ref.head w ∈ c.nodes.live → w ≠ v := fun w hw eq => hv (eq ▸ (hn.liveHeads w).mp hw)
          have auxRep : ∀ (db0 : BucketMemory.State V) (is : List ℕ),
              (∀ w, w ∉ rootNodes m.tree.root → db0.heaps w = SecondaryStore.empty hp.toVerticalHeap) →
              (∀ j ∈ is, ∀ w, db0.links.canonical.owner j = some w → Incidence.Ref.head w ∈ c.nodes.live) →
              (BucketMemory.replenish hp.toVerticalHeap point db0 is).ret.heaps v = SecondaryStore.empty hp.toVerticalHeap := by
            intro db0 is
            induction is generalizing db0 with
            | nil => intro hf _; exact hf v hv
            | cons j js ih =>
              intro hf hcan
              simp only [BucketMemory.replenish]
              have hcanEq : (BucketMemory.place hp.toVerticalHeap point db0 j (db0.links.canonical.owner j)).ret.links.canonical =
                  db0.links.canonical := by
                cases db0.links.canonical.owner j <;> rfl
              refine ih _ (fun w hw => ?_) (fun x hx y hy => hcan x (.tail _ hx) y (hcanEq ▸ hy))
              cases hc0 : db0.links.canonical.owner j with
              | none => exact hf w hw
              | some u0 =>
                simp only [BucketMemory.place]
                have hne : w ≠ u0 := fun eq => hw (eq ▸ (hn.liveHeads u0).mp (hcan j (.head _) u0 hc0))
                rw [Function.update_of_ne hne]; exact hf w hw
          simp only [BucketMemory.clean]
          have hclrFr : ∀ w, w ∉ rootNodes m.tree.root →
              (BucketMemory.clear hp.toVerticalHeap dbHome u).ret.1.heaps w = SecondaryStore.empty hp.toVerticalHeap := by
            intro w hw; simp only [BucketMemory.clear]
            by_cases hwu : w = u
            · subst hwu; simp
            · rw [Function.update_of_ne hwu]; exact hn3.freshEmpty w hw
          have hremCan : ∀ (st : Registry.State) (xs : List ℕ),
              (BucketMemory.removeLinks st xs).ret.canonical = st.canonical := fun st xs => by
            induction xs generalizing st with
            | nil => rfl
            | cons x xs ih => exact (ih _).trans (by simp [Registry.edit])
          refine auxRep _ _ hclrFr (fun j _ w hw => hbkt3.reg.room .canonical j w ?_)
          simp only [BucketMemory.clear, hremCan] at hw
          exact hw
        · exact hn3.freshEmpty v hv
      have hn4 := hn3.after_fleet hbkt4 hkept4 hfresh4
      have hrun := Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr (Routine.seq_runs (nR S 17) step3r runRpL)
      refine ⟨s4, owned4, slot4, _,
        hrun.mono le_rfl (by
          have hs3aSz : (RegisterMap.gather (embFl S) s3a).size = s3.size := rfl
          have hs3aSz' : s3a.size = s3.size := rfl
          dsimp only [dbHome] at hcntLe
          simp only [Option.elim_some, hnf3, hnf2]; omega),
        htRph, hdis4, by simpa [dbTidy, BucketMemory.tidy, hown] using hn4,
        hnf4.trans (hnf3.trans hnf2), ?_, fun k => by
          have h1' : s4.reg (nR S k) = s3a.reg (nR S k) :=
            RegisterMap.outside (embFl S) s3a.reg tRp.reg (fun j => (nR_ne_embFl S k j).symm)
          rw [h1']; simp [s3a, Store.put, nR_ne_embFl]⟩
      have hcost3r : (assign (.copy (nR S 6) (embFl S (hi S 1))) : Script (NavRegs S) 12).cost ≤ 2 := by
        simp [assign, Script.cost]
      dsimp only [tidyC, dbHome]
      simp only [BucketMemory.tidy, hown] at hcred4 ⊢
      omega
  obtain ⟨s4, owned4, slot4, wTidy, run4, hs4h, hdis4, hn4, hnf4, hcred4, hs4nR⟩ := htidyRun
  -- Step 5: `writeUpdateBounds` (in-place overwrite of `loBnd i` and `hiBnd i`)
  obtain ⟨⟨lRow4, lRd4, l6_4, l7_4⟩, hloB4, hhiB4, _, _⟩ := hn4.lineBounds i hiMem
  have hs4_0 : s4.reg (nR S 0) = .ptr (c.nodes.address (.line i)) := (hs4nR 0).trans ((hs3nR 0).trans hs2_0)
  have hs4_1 : s4.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)) :=
    (hs4nR 1).trans ((hs3nR 1).trans hs2_1)
  have hs4_19 : s4.reg (nR S 19) = .nil := (hs4nR 19).trans ((hs3nR 19).trans hs2_19)
  have hlkL4 : s4.heap.lookup (c.nodes.address (.line i)) = some lRow4 := by
    rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lRd4)), lRd4]
  let s4a := (s4.put (nR S 9) (.ptr (loBnd i))).put (nR S 10) (.ptr (hiBnd i))
  have hev5a : (ops [.read (nR S 0) 6 (nR S 9), .read (nR S 0) 7 (nR S 10)] : Script (NavRegs S) 12).exec s4 = some s4a := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs4_0, hlkL4, l6_4, l7_4,
      nR_ne (by decide : (0 : Fin 20) ≠ 9), s4a]
  have step5a := ((ops [.read (nR S 0) 6 (nR S 9), .read (nR S 0) 7 (nR S 10)] : Script (NavRegs S) 12).sound (nR S 17) hev5a).1
  have hcost5a : (ops [.read (nR S 0) 6 (nR S 9), .read (nR S 0) 7 (nR S 10)] : Script (NavRegs S) 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  have hs4aSz : s4a.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot4 := by
    change s4.heap.keys.card ≤ _
    rw [hs4h, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn4.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis4 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  obtain ⟨rowLo4, rdLo4, _, dLo3, _, _, dLo6, dLo7, dLo8, dLo9, dLo11, _⟩ := hloB4
  obtain ⟨rowHi4, rdHi4, _, dHi3, _, _, dHi6, dHi7, dHi8, dHi9, dHi11, _⟩ := hhiB4
  have hlkLo4 : s4a.heap.lookup (loBnd i) = some rowLo4 := by
    change s4.heap.lookup (loBnd i) = some rowLo4
    rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdLo4)), rdLo4]
  have hdisOwn4 : ∀ x row, owned4.lookup x = some row → (owned4.insert x ·) = (owned4.insert x ·) := fun _ _ _ => rfl
  have hinsUnion : ∀ {a : ℕ} {r : Fin 12 → Word} {o : Rows 12},
      a ∈ o.keys → o.Disjoint frame →
      (o ∪ frame).insert a r = (o.insert a r) ∪ frame ∧ (o.insert a r).Disjoint frame := by
    intro a r o ha hd
    have hneF : a ∉ frame := fun hm => hd a (Finmap.mem_keys.mp ha) hm
    constructor
    · apply Finmap.ext_lookup; intro x
      by_cases hx : x = a
      · subst hx; simp [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      · by_cases hxo : x ∈ o
        · rw [Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_union_left hxo,
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hxo)), Finmap.lookup_insert_of_ne _ hx]
        · have hxno : x ∉ o.insert a r := fun m => (Finmap.mem_insert.mp m).elim hx hxo
          rw [Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_union_right hxo, Finmap.lookup_union_right hxno]
    · intro x hx1 hx2
      rcases Finmap.mem_insert.mp hx1 with rfl | hxo
      · exact hneF hx2
      · exact hd x hxo hx2
  let bNew : RecordKeys.Bounds := fun j => if j = i then d.elim (.zero, .zero) RecordKeys.Target.chunk else m.bounds j
  have hstep5 : ∃ t owned5 wBnd,
      (writeUpdateBounds S).Runs s4 t wBnd s4.size ∧
      t.heap = owned5 ∪ frame ∧ owned5.Disjoint frame ∧
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned5
        resSet lineSet slot4 rootW nodeArW lineArW nodeOrder lineOrder { m with db := dbTidy, bounds := bNew } ∧
      nonFleet owned5 resSet slot4 = nonFleet owned resSet slot ∧
      wBnd ≤ 60 ∧
      (∀ k : Fin 20, k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → t.reg (nR S k) = s4.reg (nR S k)) := by
    cases d with
    | none =>
      have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s4a = some true := by
        simp [Comparison.target, s4a, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 10),
          nR_ne (by decide : (1 : Fin 20) ≠ 9), nR_ne (by decide : (19 : Fin 20) ≠ 10),
          nR_ne (by decide : (19 : Fin 20) ≠ 9), hs4_1, hs4_19]
      obtain ⟨rLoN, hevLo, hkLoN, hLo10, _⟩ :=
        writeZeroKey_exec S (nR S 9) (nR S 8) (nR_ne (by decide)) s4a (tickets := tickets)
          (by simp [s4a, Store.put, nR_ne (by decide : (9 : Fin 20) ≠ 10)]) hlkLo4 dLo3 dLo6 dLo7 dLo8 dLo9 dLo11
      let s4b : Store (NavRegs S) 12 := ⟨Function.update s4a.reg (nR S 8) (.scalar 1), s4a.heap.insert (loBnd i) rLoN⟩
      have stepLo := ((writeZeroKey S (nR S 9) (nR S 8)).sound (nR S 17) hevLo).1
      obtain ⟨huLo, hdLo⟩ := hinsUnion (Finmap.mem_of_lookup_eq_some rdLo4) hdis4 (r := rLoN)
      have hs4bh : s4b.heap = (owned4.insert (loBnd i) rLoN) ∪ frame := by
        change s4.heap.insert (loBnd i) rLoN = _; rw [hs4h]; exact huLo
      have hkLoOwn : KeyOwned12 tickets (owned4.insert (loBnd i) rLoN) (loBnd i) .zero := by
        refine hkLoN.mono ?_
        rw [show s4a.heap.insert (loBnd i) rLoN = (owned4.insert (loBnd i) rLoN) ∪ frame from hs4bh,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn4b, hkeys4b, hnf4b⟩ := hn4.after_updateBoundCell hiMem (isHi := false) hkLoOwn
        (fun oR oRd => by cases Option.some.inj (oRd.symm.trans rdLo4); exact hLo10)
      have hlkHi4b : s4b.heap.lookup (hiBnd i) = some rowHi4 := by
        rw [hs4bh, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdHi4)))),
          Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm, rdHi4]
      obtain ⟨rHiN, hevHi, hkHiN, hHi10, _⟩ :=
        writeZeroKey_exec S (nR S 10) (nR S 8) (nR_ne (by decide)) s4b (tickets := tickets)
          (by simp [s4b, s4a, Store.put, nR_ne (by decide : (10 : Fin 20) ≠ 8)]) hlkHi4b dHi3 dHi6 dHi7 dHi8 dHi9 dHi11
      let t : Store (NavRegs S) 12 := ⟨Function.update s4b.reg (nR S 8) (.scalar 1), s4b.heap.insert (hiBnd i) rHiN⟩
      have stepHi := ((writeZeroKey S (nR S 10) (nR S 8)).sound (nR S 17) hevHi).1
      obtain ⟨huHi, hdHi⟩ := hinsUnion (by simp only [Bool.false_eq_true, ite_false] at hkeys4b; rw [hkeys4b]; exact Finmap.mem_of_lookup_eq_some rdHi4) hdLo (r := rHiN)
      have hth : t.heap = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame := by
        change s4b.heap.insert (hiBnd i) rHiN = _; rw [hs4bh]; exact huHi
      have hkHiOwn : KeyOwned12 tickets ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) (hiBnd i) .zero := by
        refine hkHiN.mono ?_
        rw [show s4b.heap.insert (hiBnd i) rHiN = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame from hth,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn5, hkeys5, hnf5⟩ := hn4b.after_updateBoundCell hiMem (isHi := true) hkHiOwn
        (fun oR oRd => by
          change Finmap.lookup (hiBnd i) (Finmap.insert (loBnd i) rLoN owned4) = some oR at oRd
          rw [Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm] at oRd
          cases Option.some.inj (oRd.symm.trans rdHi4); exact hHi10)
      have hbEq : Function.update m.bounds i (Key.zero, Key.zero) = bNew := by
        funext j; by_cases hj : j = i <;> simp [bNew, hj]
      have hwhole5 : (writeUpdateBounds S).Runs s4 t _ _ :=
        Routine.seq_runs (nR S 17) step5a (Routine.branch_runs hbr (Routine.seq_runs (nR S 17) stepLo stepHi))
      have hs4bSz : s4b.size = s4.size := by
        change s4b.heap.keys.card = s4.heap.keys.card
        rw [hs4bh, hs4h, Finmap.keys_union, Finmap.keys_union,
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdLo x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdis4 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          (show (owned4.insert (loBnd i) rLoN).keys = owned4.keys by simpa using hkeys4b)]
      have hcostZ : (writeZeroKey S (nR S 9) (nR S 8)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
      have hcostZ2 : (writeZeroKey S (nR S 10) (nR S 8)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
      have hs4aSz' : s4a.size = s4.size := rfl
      refine ⟨t, _, _, hwhole5.mono le_rfl (by omega),
        hth, hdHi, by simpa [hbEq] using hn5, hnf5.trans (hnf4b.trans hnf4), by omega,
        fun k h8 h9 h10 _ => by simp [t, s4b, s4a, Store.put, nR_ne h8, nR_ne h10, nR_ne h9]⟩
    | some tg =>
      obtain ⟨_, _, _, _, _, hCLoF, hCHiF⟩ := hd
      have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s4a = some false := by
        simp [Comparison.target, s4a, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 10),
          nR_ne (by decide : (1 : Fin 20) ≠ 9), nR_ne (by decide : (19 : Fin 20) ≠ 10),
          nR_ne (by decide : (19 : Fin 20) ≠ 9), hs4_1, hs4_19]
      have hs4_4 : s4.reg (nR S 4) = .ptr uCLo := (hs4nR 4).trans ((hs3nR 4).trans
        ((hs2keep 4 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs1keep 4 (by decide) (by decide) (by decide)).trans (r4 tg rfl))))
      have hs4_5 : s4.reg (nR S 5) = .ptr uCHi := (hs4nR 5).trans ((hs3nR 5).trans
        ((hs2keep 5 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs1keep 5 (by decide) (by decide) (by decide)).trans (r5 tg rfl))))
      have hCLoS : KeyOwned12 tickets s4a.heap uCLo tg.chunk.1 := by
        refine hCLoF.mono ?_
        obtain ⟨r0, rd0, _⟩ := hCLoF
        change s4.heap.lookup uCLo = frame.lookup uCLo
        rw [hs4h, Finmap.lookup_union_right (fun hm => hdis4 uCLo hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)))]
      have hneCLo : uCLo ≠ loBnd i := fun eq => by
        obtain ⟨r0, rd0, _⟩ := hCLoF
        exact hdis4 (loBnd i) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdLo4))
          (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0))
      obtain ⟨rLoN, hevLo, hkLoN, hLo10, _⟩ :=
        copyKeyFields_owned_exec S (nR S 4) (nR S 9) (nR S 8) (nR_ne (by decide)) (nR_ne (by decide)) s4a
          (by simp [s4a, Store.put, nR_ne (by decide : (4 : Fin 20) ≠ 10), nR_ne (by decide : (4 : Fin 20) ≠ 9), hs4_4])
          (by simp [s4a, Store.put, nR_ne (by decide : (9 : Fin 20) ≠ 10)])
          hCLoS hlkLo4 dLo3 dLo6 dLo7 dLo8 dLo9 dLo11 hneCLo
      let s4b : Store (NavRegs S) 12 := ⟨Function.update s4a.reg (nR S 8) (rLoN 5), s4a.heap.insert (loBnd i) rLoN⟩
      have stepLo := ((copyKeyFields S (nR S 4) (nR S 9) (nR S 8)).sound (nR S 17) hevLo).1
      obtain ⟨huLo, hdLo⟩ := hinsUnion (Finmap.mem_of_lookup_eq_some rdLo4) hdis4 (r := rLoN)
      have hs4bh : s4b.heap = (owned4.insert (loBnd i) rLoN) ∪ frame := by
        change s4.heap.insert (loBnd i) rLoN = _; rw [hs4h]; exact huLo
      have hkLoOwn : KeyOwned12 tickets (owned4.insert (loBnd i) rLoN) (loBnd i) tg.chunk.1 := by
        refine hkLoN.mono ?_
        rw [show s4a.heap.insert (loBnd i) rLoN = (owned4.insert (loBnd i) rLoN) ∪ frame from hs4bh,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn4b, hkeys4b, hnf4b⟩ := hn4.after_updateBoundCell hiMem (isHi := false) hkLoOwn
        (fun oR oRd => by cases Option.some.inj (oRd.symm.trans rdLo4); exact hLo10)
      have hCHiS : KeyOwned12 tickets s4b.heap uCHi tg.chunk.2 := by
        refine hCHiF.mono ?_
        obtain ⟨r0, rd0, _⟩ := hCHiF
        rw [hs4bh, Finmap.lookup_union_right (fun hm => hdLo uCHi hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)))]
      have hneCHi : uCHi ≠ hiBnd i := fun eq => by
        obtain ⟨r0, rd0, _⟩ := hCHiF
        exact hdis4 (hiBnd i) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdHi4))
          (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0))
      have hlkHi4b : s4b.heap.lookup (hiBnd i) = some rowHi4 := by
        rw [hs4bh, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdHi4)))),
          Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm, rdHi4]
      obtain ⟨rHiN, hevHi, hkHiN, hHi10, _⟩ :=
        copyKeyFields_owned_exec S (nR S 5) (nR S 10) (nR S 8) (nR_ne (by decide)) (nR_ne (by decide)) s4b
          (by simp [s4b, s4a, Store.put, nR_ne (by decide : (5 : Fin 20) ≠ 8),
              nR_ne (by decide : (5 : Fin 20) ≠ 10), nR_ne (by decide : (5 : Fin 20) ≠ 9), hs4_5])
          (by simp [s4b, s4a, Store.put, nR_ne (by decide : (10 : Fin 20) ≠ 8)])
          hCHiS hlkHi4b dHi3 dHi6 dHi7 dHi8 dHi9 dHi11 hneCHi
      let t : Store (NavRegs S) 12 := ⟨Function.update s4b.reg (nR S 8) (rHiN 5), s4b.heap.insert (hiBnd i) rHiN⟩
      have stepHi := ((copyKeyFields S (nR S 5) (nR S 10) (nR S 8)).sound (nR S 17) hevHi).1
      obtain ⟨huHi, hdHi⟩ := hinsUnion (by simp only [Bool.false_eq_true, ite_false] at hkeys4b; rw [hkeys4b]; exact Finmap.mem_of_lookup_eq_some rdHi4) hdLo (r := rHiN)
      have hth : t.heap = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame := by
        change s4b.heap.insert (hiBnd i) rHiN = _; rw [hs4bh]; exact huHi
      have hkHiOwn : KeyOwned12 tickets ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) (hiBnd i) tg.chunk.2 := by
        refine hkHiN.mono ?_
        rw [show s4b.heap.insert (hiBnd i) rHiN = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame from hth,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn5, hkeys5, hnf5⟩ := hn4b.after_updateBoundCell hiMem (isHi := true) hkHiOwn
        (fun oR oRd => by
          change Finmap.lookup (hiBnd i) (Finmap.insert (loBnd i) rLoN owned4) = some oR at oRd
          rw [Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm] at oRd
          cases Option.some.inj (oRd.symm.trans rdHi4); exact hHi10)
      have hbEq : Function.update m.bounds i tg.chunk = bNew := by
        funext j; by_cases hj : j = i <;> simp [bNew, hj]
      have hwhole5 : (writeUpdateBounds S).Runs s4 t _ _ :=
        Routine.seq_runs (nR S 17) step5a (Routine.branch_runs hbr (Routine.seq_runs (nR S 17) stepLo stepHi))
      have hs4bSz : s4b.size = s4.size := by
        change s4b.heap.keys.card = s4.heap.keys.card
        rw [hs4bh, hs4h, Finmap.keys_union, Finmap.keys_union,
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdLo x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdis4 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          (show (owned4.insert (loBnd i) rLoN).keys = owned4.keys by simpa using hkeys4b)]
      have hcostC1 : (copyKeyFields S (nR S 4) (nR S 9) (nR S 8)).cost ≤ 20 := by simp [copyKeyFields, ops, Script.cost]
      have hcostC2 : (copyKeyFields S (nR S 5) (nR S 10) (nR S 8)).cost ≤ 20 := by simp [copyKeyFields, ops, Script.cost]
      have hs4aSz' : s4a.size = s4.size := rfl
      refine ⟨t, _, _, hwhole5.mono le_rfl (by omega),
        hth, hdHi, by simpa [hbEq] using hn5, hnf5.trans (hnf4b.trans hnf4), by omega,
        fun k h8 h9 h10 _ => by simp [t, s4b, s4a, Store.put, nR_ne h8, nR_ne h10, nR_ne h9]⟩
  obtain ⟨t, owned5, wBnd, run5, hth, hdis5, hn5, hnf5, hwBnd, htkeep⟩ := hstep5
  have hwhole := Routine.seq_runs (nR S 17) run1
    (Routine.seq_runs (nR S 17) run2
      (Routine.seq_runs (nR S 17) run3
        (Routine.seq_runs (nR S 17) run4 run5)))
  have hshHome : shadowDB dbHome = (BucketMemory.editHome adjC.ret.data i destOpt).ret := by
    simp only [dbHome, BucketMemory.editHome, shadowDB, ← hshAdj]
  have hwC_eq : (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ i d).time =
      adjC.time + (BucketMemory.editHome adjC.ret.data i destOpt).time + (2 + tidyC.time + 2 + 2) := by
    simp only [RecordKeys.write, adjC, destOpt, tidyC, hshHome]; rfl
  have hcost3a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
         .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  have hposEh : 1 ≤ (BucketMemory.editHome adjC.ret.data i destOpt).time := by
    simp [BucketMemory.editHome, Registry.edit]
  have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  have hs4Sz : s4.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot4 := hs4aSz
  refine ⟨t, owned5, slot4, _,
    hwhole.mono le_rfl (by
      have h2aSz : (RegisterMap.gather (embFl S) s2a).size = s2.size := rfl
      have h2aSz' : s2a.size = s2.size := rfl
      omega),
    hth, hdis5, by simpa [RecordKeys.write, adj, destOpt, dbHome, dbTidy, bNew] using hn5, hnf5, ?_, ?_⟩
  · rw [hwC_eq, Nat.mul_add, Nat.mul_add]
    have hR1 : polyRate S + 2 * cmpClock12 + 120 ≤ polyNavRate S := by dsimp [polyNavRate]; omega
    have hR2 : polyRate S ≤ polyNavRate S := by dsimp [polyNavRate]; omega
    have hR3 : 1000 ≤ polyNavRate S := by dsimp [polyNavRate, polyRate]; omega
    have hm1 := Nat.mul_le_mul_right adjC.time hR1
    have hm2 := Nat.mul_le_mul_right tidyC.time hR2
    have hm3 : polyNavRate S * (2 + tidyC.time + 2 + 2) = polyNavRate S * tidyC.time + 6 * polyNavRate S := by ring
    rw [hm3]
    omega
  · intro k hk
    have h8 : k ≠ 8 := by rintro rfl; omega
    have h9 : k ≠ 9 := by rintro rfl; omega
    have h10 : k ≠ 10 := by rintro rfl; omega
    have h17 : k ≠ 17 := by rintro rfl; omega
    have h6 : k ≠ 6 := by rintro rfl; omega
    have h7 : k ≠ 7 := by rintro rfl; omega
    exact (htkeep k h8 h9 h10 h17).trans ((hs4nR k).trans ((hs3nR k).trans
      ((hs2keep k h8 h9 h10 h17).trans (hs1keep k h6 h7 h17))))

end WriteOps

end DCH.Unified.Bootstrap.PolyNav
