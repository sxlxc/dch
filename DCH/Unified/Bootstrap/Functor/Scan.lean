module

public import DCH.Unified.Bootstrap.Functor.Inspect
import Mathlib.Tactic

/-! Extract the exact kernel enumeration into a separately allocated
scan list. The old epoch stays reachable until the subsequent sweep. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {owned frame : Rows 12} {r a n : ℕ}

def scanMap (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Fin 8 ↪ Fin (Regs J S) :=
  route J S (by unfold WorkRegs TicketRegs; omega) (fun i => if i = 0 then some 4 else none)
    (by intro i k v hi hk; split at hi <;> split at hk <;> simp_all)

def scanEpoch (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  RegisterMap.program primaryScan12 (scanMap J S)

theorem scanMap_out (i : Fin (Cabinet.R 2)) (miss : i ≠ rBank 2 4) :
    low J S i ∉ Set.range (scanMap J S) := by
  rintro ⟨k, eq⟩
  by_cases e : k = 0
  · subst k
    exact miss ((low J S).injective eq.symm)
  · have h := congrArg Fin.val eq
    simp [scanMap, route, e, low, Cabinet.R] at h
    have := i.isLt
    unfold Cabinet.R at this
    omega

theorem scanEpoch_runs (s : Mem J S) (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (load : Loaded J S cp u n amount s r a owned) :
    ∃ v scan, (scanEpoch J S).Runs s v (21 * u.data.scan.ret.length + 8)
      (s.size + u.data.scan.ret.length) ∧
      v.heap = owned ∪ (scan ∪ frame) ∧ owned.Disjoint (scan ∪ frame) ∧ scan.Disjoint frame ∧
      scan.keys.card = u.data.scan.ret.length ∧ ScanList12 scan (v.reg (scanMap J S 1)) u.data.scan.ret ∧
      Active J S cp u n amount v.heap r a owned ∧ v.reg (low J S (rNode 2)) = .ptr r ∧
      v.reg (header J S) = .ptr a ∧ v.reg (saved J S 11) = .scalar j ∧
      v.reg (saved J S 12) = .scalar ((2 ^ (j+1) : ℕ) : ℝ) := by
  obtain ⟨y, cab, ids, row, pack, split, miss, _, args⟩ := load.values
  have fresh : a ∉ frame := sep _ (Finmap.mem_keys.mp load.valid.mem)
  have splitData : s.heap = y.prim ∪ (y.tickets ∪ (y.rest ∪ (cab ∪ frame.insert a row))) := by
    have df : (cab ∪ y.data).Disjoint frame := by
      intro i hi
      apply sep
      rw [split]
      exact Finmap.mem_insert.mpr (.inr hi)
    rw [heap, split, ← rows_insert_union fresh, insert_right df miss, rows_union_comm pack.dis,
      rows_union_assoc, Image.data, rows_union_comm pack.apart, Image.owned, rows_union_assoc, rows_union_assoc]
  have apart := rows_disjoint_comm (rows_disjoint_union_left.mp pack.apart).1
  obtain ⟨z, scan, run, out, d, card, list, _⟩ :=
    scan_exact pack.primary pack.order (RegisterMap.gather (scanMap J S) s) (args 4) splitData apart
  obtain ⟨v, go, hv, inside, outside⟩ := PolyNavAlloc.regMap_emb_runs _ (scanMap J S) s run
  change scan.Disjoint s.heap at d
  change z.heap = scan ∪ s.heap at out
  rw [heap, rows_disjoint_union_right] at d
  have dis := rows_disjoint_union_right.mpr ⟨rows_disjoint_comm d.1, sep⟩
  have final : v.heap = owned ∪ (scan ∪ frame) := by
    rw [hv, out, heap, ← rows_union_assoc, rows_union_comm d.1, rows_union_assoc]
  have link : Attached v.heap r a := by
    rw [final]
    exact Attached.append_left (Attached.append_left (load.valid.node heap) d.2) dis
  exact ⟨v, scan, go, final, dis, d.2, card, by rw [inside]; exact list,
    load.valid.reframe link, (outside _ (scanMap_out _ (by decide))).trans load.node,
    (outside _ (scanMap_out _ (by decide))).trans load.hdr,
    (outside _ (scanMap_out (rBank 2 11) (by decide))).trans (args 11),
    (outside _ (scanMap_out (rBank 2 12) (by decide))).trans (args 12)⟩

end DCH.Unified.Bootstrap.Functor
