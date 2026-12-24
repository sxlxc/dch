module

public import DCH.Unified.PhysMerger
public import DCH.JoinDelete.Cascade
import Mathlib.Tactic

/-! Physical `PointerMachine` contract used in the bootstrap (arbitrary-depth
Join–Delete forest with extractors, density checks, lazy deletion, and
`.release` reclamation) at uniform field width
`F = 10`, parameterized over any `PhysMerger`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified
open PointerMachine HeapFrame Merger
open JoinDelete.Physical (Directory)
open scoped Classical

/-- Ordered linked list of upper-chain vertices stored in a 10-field heap:
field `0` = base ptr, field `1` = next cell ptr, field `2` = prev cell ptr. -/
def UpperChainList10 (d : Directory) (h : Rows 10) (S : Finset Point) (w : Word) : Prop :=
  ∃ addrs : List ℕ, addrs.Nodup ∧ Packet10 d h w (UpperChain S) addrs

/-- A single finite (depth-independent) `PointerMachine` implementation of Join–Delete at `F = 10`
parameterized over an arbitrary `PhysMerger`. Join work and block space use historical
weights, which can exceed the live cardinalities in Paper Theorem 5.

Each live point `p ∈ S` has a stable block-owned descriptor address `handle p ∈ owned.keys`
allocated on `makeSet` and preserved across `join` and `delete`, allowing `O(1)`
entry to `delete` while keeping `frame` (including `d.base p`) strictly read-only. -/
structure PhysJoinDelete (M : PhysMerger) where
  regs : ℕ
  hregs : 10 ≤ regs
  makeSet : Routine regs 10
  join : Routine regs 10
  delete : Routine regs 10
  reclaim : Routine regs 10
  C : ℕ
  hC : 0 < C
  /-- Representation of a Join–Delete block rooted at `root`, with per-point
  mutable descriptor map `handle`, external directory domain `H`, live set `S`,
  historical weight `weight`, nonnegative potential `phi`, and exact owned
  10-field subheap `owned`. -/
  Rep : Directory → ℕ → (Point → ℕ) → Finset Point → Finset Point → ℕ → ℕ → Rows 10 → Prop
  live_sub_hist : ∀ {d root handle H S weight phi owned},
    Rep d root handle H S weight phi owned → S ⊆ H
  hist_le_weight : ∀ {d root handle H S weight phi owned},
    Rep d root handle H S weight phi owned → H.card ≤ weight
  live_space : ∀ {d root handle H S weight phi owned},
    Rep d root handle H S weight phi owned → owned.keys.card ≤ C * (1 + weight)
  base_disjoint : ∀ {d root handle H S weight phi owned},
    Rep d root handle H S weight phi owned →
    (∀ p ∈ H, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑H : Set Point)
  handle_mem : ∀ {d root handle H S weight phi owned},
    Rep d root handle H S weight phi owned →
    (∀ p ∈ S, handle p ∈ owned.keys) ∧ Set.InjOn handle (↑S : Set Point)
  /-- Directory congruence: extending `d` with fresh points outside `H` preserves `Rep`. -/
  rep_congr_dir : ∀ {d d' root handle H S weight phi owned},
    Rep d root handle H S weight phi owned →
    (∀ p ∈ H, d'.base p = d.base p) →
    Rep d' root handle H S weight phi owned
  /-- Pointer closure for `Barrier.widen_framed` and `Arena.runs`: every pointer in
  `owned` points either inside `owned` or to a base record `d.base p` for `p ∈ H`. -/
  closed_ptrs : ∀ {d root handle H S weight phi owned},
    Rep d root handle H S weight phi owned →
    ∀ i row, owned.lookup i = some row →
      ∀ f : Fin 10, ∀ addr, row f = .ptr addr →
        addr ∈ owned.keys ∨ ∃ p ∈ H, addr = d.base p
  /-- Root header exposes the current ordered `UpperChain S` in field `0`. -/
  root_chain : ∀ {d root handle H S weight phi owned},
    Rep d root handle H S weight phi owned →
    ∃ row, owned.lookup root = some row ∧ UpperChainList10 d owned S (row 0)
  /-- Create a singleton block for `p` (`reg 0 = ptr (d.base p)`).
  Returns `root` in `reg 9` and the stable block-owned descriptor `hnd` in `reg 8`. -/
  makeSet_runs : ∀ (d : Directory) (p : Point) (s : Store regs 10) (frame : Rows 10),
    s.heap = frame →
    DirStored10 d frame {p} →
    s.reg ⟨0, by omega⟩ = .ptr (d.base p) →
    ∃ t owned root hnd phi work,
      makeSet.Runs s t work (C + frame.keys.card) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg ⟨9, by omega⟩ = .ptr root ∧
      t.reg ⟨8, by omega⟩ = .ptr hnd ∧
      Rep d root (fun _ => hnd) {p} {p} 1 phi owned ∧
      work + phi ≤ C
  /-- Binary join of two blocks with disjoint live sets (`reg 0 = ptr r1`, `reg 1 = ptr r2`).
  Preserves each live descriptor and restricts the external directory domain to
  `S1 ∪ S2`. The internal base lists can retain hidden tombstones, including
  occurrences with the same coordinates as a live point in the other block.
  The new weight is `w1 + w2` even when these lists contain deletions. -/
  join_runs : ∀ (d : Directory) (r1 r2 : ℕ) (h1 h2 : Point → ℕ)
      (H1 S1 H2 S2 : Finset Point) (w1 w2 phi1 phi2 : ℕ)
      (s : Store regs 10) (own1 own2 frame : Rows 10),
    Rep d r1 h1 H1 S1 w1 phi1 own1 →
    Rep d r2 h2 H2 S2 w2 phi2 own2 →
    Disjoint S1 S2 →
    s.heap = own1 ∪ own2 ∪ frame →
    own1.Disjoint own2 → own1.Disjoint frame → own2.Disjoint frame →
    DirStored10 d frame (H1 ∪ H2) →
    s.reg ⟨0, by omega⟩ = .ptr r1 →
    s.reg ⟨1, by omega⟩ = .ptr r2 →
    let handle' := fun p => if p ∈ S1 then h1 p else h2 p
    ∃ t owned root phi work,
      join.Runs s t work (C * (1 + w1 + w2) + frame.keys.card) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg ⟨9, by omega⟩ = .ptr root ∧
      Rep d root handle' (S1 ∪ S2) (S1 ∪ S2) (w1 + w2) phi owned ∧
      work + phi ≤ phi1 + phi2 + C * (1 + w1 + w2)
  /-- Delete any live point `p ∈ S` (`reg 9 = ptr root`, `reg 0 = ptr (handle p)`).
  Handles hidden points (`O(1)` mark) and visible points at arbitrary depth
  (recursive merger replace, tombstone flushing at every level, even-depth
  `CheckExtractor` rebuilds, and full space reclamation). Preserves `handle q` for
  all surviving `q ∈ S.erase p`.
  Returns `reg 1 = .scalar 0` if hidden, `reg 1 = .scalar 1` if visible together
  with the newly exposed live vertices `outAddrs` in `reg 0`. -/
  delete_runs : ∀ (d : Directory) (root : ℕ) (handle : Point → ℕ)
      (H S : Finset Point) (weight phi : ℕ)
      (p : Point) (s : Store regs 10) (owned frame : Rows 10),
    Rep d root handle H S weight phi owned →
    p ∈ S →
    s.heap = owned ∪ frame → owned.Disjoint frame →
    DirStored10 d frame H →
    s.reg ⟨9, by omega⟩ = .ptr root →
    s.reg ⟨0, by omega⟩ = .ptr (handle p) →
    let report := JoinDelete.newlyVisible S (S.erase p)
    ∃ t owned' outRows H' phi' work outAddrs,
      delete.Runs s t work (C * (1 + weight) + frame.keys.card) ∧
      t.heap = owned' ∪ outRows ∪ frame ∧
      owned'.Disjoint frame ∧ outRows.Disjoint frame ∧ owned'.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg ⟨9, by omega⟩ = .ptr root ∧
      H' ⊆ H ∧
      Rep d root handle H' (S.erase p) weight phi' owned' ∧
      (p ∉ UpperChain S → t.reg ⟨1, by omega⟩ = .scalar 0 ∧ outAddrs = [] ∧ t.reg ⟨0, by omega⟩ = .nil) ∧
      (p ∈ UpperChain S → t.reg ⟨1, by omega⟩ = .scalar 1 ∧
        Packet10 d t.heap (t.reg ⟨0, by omega⟩) report outAddrs) ∧
      work + phi' ≤ phi + C * (1 + report.length)
  /-- Bulk-reclaim every row owned by the block. -/
  reclaim_runs : ∀ (d : Directory) (root : ℕ) (handle : Point → ℕ)
      (H S : Finset Point) (weight phi : ℕ)
      (s : Store regs 10) (owned frame : Rows 10),
    Rep d root handle H S weight phi owned →
    s.heap = owned ∪ frame → owned.Disjoint frame →
    s.reg ⟨9, by omega⟩ = .ptr root →
    ∃ t work,
      reclaim.Runs s t work s.size ∧
      t.heap = frame ∧
      work ≤ C * (1 + owned.keys.card)

end DCH.Unified
