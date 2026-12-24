module

public import DCH.Unified.Merger.PerturbCmp
public import DCH.Machine.ArenaSweep
public import DCH.Merger.ApplyShortcutCursor
public import DCH.Merger.CreateShortcuts
public import DCH.Merger.CreateTapeInterior
import Mathlib.Tactic

/-! A ten-field physical layout for a tagged clipped chain and its shortcuts.
The ownership thread in field 9 gives a real `.release` reclamation kernel.
The geometric plans are the already proved finite-list algorithms from the
merger layer; their predicate decisions are supplied by `PerturbCmp`. -/

@[expose] public section
noncomputable section

open DCH.PointerMachine
open DCH.PointerMachine.HeapFrame
open scoped Classical

namespace DCH.Unified.Merger.SymbolicClip

open DCH.Unified.Merger.PerturbCmp

/-! ### Ten-field rows -/

structure ClipVertex where
  point : TaggedPoint
  source : ℕ
  deriving DecidableEq

structure ClipShortcut where
  leftSource : ℕ
  rightSource : ℕ
  owner : ℕ
  extentLink : ℕ
  lo : ℝ
  hi : ℝ

/-- The clipped vertex chain uses fields 0--5 for coordinates, tag, previous,
next, and source.  The global ownership thread occupies field 9. -/
def VertexRows (h : Rows 10) : Word → List ClipVertex → List ℕ → Prop
  | _, [], [] => True
  | prev, v :: vs, a :: as_ =>
      ∃ row, h.lookup a = some row ∧
        row 0 = .scalar v.point.pt.1 ∧ row 1 = .scalar v.point.pt.2 ∧
        row 2 = .scalar (v.point.tag.code : ℝ) ∧ row 3 = prev ∧
        row 4 = (as_.head?.map Word.ptr).getD .nil ∧
        row 5 = .ptr v.source ∧ VertexRows h (.ptr a) vs as_
  | _, _, _ => False

/-- Active shortcut rows hold source endpoints, clipped x-extent, the owner,
their two extent-list links, and an extent-owner link. -/
def ShortcutRows (h : Rows 10) (vertexRows allShortcutRows : List ℕ) :
    Word → List ClipShortcut → List ℕ → Prop
  | _, [], [] => True
  | prev, k :: ks, a :: as_ =>
      k.leftSource ∈ vertexRows ∧ k.rightSource ∈ vertexRows ∧
      k.owner ∈ vertexRows ∧ k.extentLink ∈ allShortcutRows ∧
      ∃ row, h.lookup a = some row ∧ row 0 = .ptr k.leftSource ∧
        row 1 = .ptr k.rightSource ∧ row 2 = .scalar k.lo ∧
        row 3 = .scalar k.hi ∧ row 4 = .ptr k.owner ∧ row 5 = prev ∧
        row 6 = (as_.head?.map Word.ptr).getD .nil ∧
        row 7 = .ptr k.extentLink ∧ row 8 = .nil ∧
        ShortcutRows h vertexRows allShortcutRows (.ptr a) ks as_
  | _, _, _ => False

/-- All owned rows are threaded through field 9, independently of the two
semantic doubly-linked lists. -/
def OwnershipRows (h : Rows 10) (rows : List ℕ) : Prop :=
  DCH.PointerMachine.Arena.SpineAt (DCH.PointerMachine.Arena.after 8) h rows

structure ClipRep (h : Rows 10) (base : Finset ℕ) where
  vertices : List ClipVertex
  vertexRows : List ℕ
  shortcuts : List ClipShortcut
  shortcutRows : List ℕ
  sampleRows : List ℕ
  vertexRows_nodup : vertexRows.Nodup
  shortcutRows_nodup : shortcutRows.Nodup
  sampleRows_nodup : sampleRows.Nodup
  ownedRows_nodup : ((vertexRows ++ shortcutRows) ++ sampleRows).Nodup
  vertexRows_length : vertexRows.length = vertices.length
  shortcutRows_length : shortcutRows.length = shortcuts.length
  vertices_stored : VertexRows h .nil vertices vertexRows
  shortcuts_stored : ShortcutRows h vertexRows shortcutRows .nil shortcuts shortcutRows
  ownership_thread : OwnershipRows h ((vertexRows ++ shortcutRows) ++ sampleRows)
  source_live : ∀ v ∈ vertices, v.source ∈ base
  owned_live : ∀ a ∈ (vertexRows ++ shortcutRows) ++ sampleRows, a ∈ h.keys
  base_disjoint : Disjoint base ((vertexRows ++ shortcutRows) ++ sampleRows).toFinset
  closed_ptrs : ∀ i row, h.lookup i = some row →
    i ∈ ((vertexRows ++ shortcutRows) ++ sampleRows).toFinset →
    ∀ f addr, row f = .ptr addr → addr ∈ ((vertexRows ++ shortcutRows) ++ sampleRows).toFinset ∨ addr ∈ base
  shortcut_count : shortcuts.length ≤ vertices.length + 1
  sample_count : sampleRows.length ≤ 2 * (vertices.length + 1)

def ClipRep.ownedRows {h : Rows 10} {base : Finset ℕ} (c : ClipRep h base) :=
  (c.vertexRows ++ c.shortcutRows) ++ c.sampleRows

theorem ClipRep.linear_live_space {h : Rows 10} {base : Finset ℕ}
    (c : ClipRep h base) : c.ownedRows.toFinset.card ≤ 4 * (1 + c.vertices.length) := by
  change ((c.vertexRows ++ c.shortcutRows) ++ c.sampleRows).toFinset.card ≤
    4 * (1 + c.vertices.length)
  rw [List.toFinset_card_of_nodup c.ownedRows_nodup]
  simp only [List.length_append]
  rw [c.vertexRows_length, c.shortcutRows_length]
  have hcount := c.shortcut_count
  have hsample := c.sample_count
  omega

theorem ClipRep.pointer_closed {h : Rows 10} {base : Finset ℕ}
    (c : ClipRep h base) :
    ∀ i row, h.lookup i = some row → i ∈ c.ownedRows.toFinset →
      ∀ f addr, row f = .ptr addr → addr ∈ c.ownedRows.toFinset ∨ addr ∈ base := by
  simpa [ClipRep.ownedRows] using c.closed_ptrs

/-! ### Physical reclamation and allocation kernels -/

/-- Release a supplied ownership thread.  Its next address is fetched before
the current row is removed, so each iteration executes the hardware release. -/
def reclaimClipSym (R : ℕ) : Routine (R + 4) 10 :=
  DCH.PointerMachine.Arena.sweep R 8

/-- The physical retirement phase of ApplyShortcuts: release the rows listed
as broken by the symbolic splice plan. -/
def applyShortcutsSym (R : ℕ) : Routine (R + 4) 10 := reclaimClipSym R

theorem reclaimClipSym_runs (R : ℕ) (s : Store (R + 4) 10) (rows : List ℕ)
    (nd : rows.Nodup) (spine : OwnershipRows s.heap rows)
    (head : s.reg (DCH.PointerMachine.Arena.head R) = DCH.PointerMachine.Arena.front rows .nil)
    (nilReg : s.reg (DCH.PointerMachine.Arena.null R) = .nil) :
    ∃ t, (reclaimClipSym R).Runs s t (4 * rows.length + 1) s.size ∧
      t.heap = DCH.PointerMachine.Arena.clearedRows s.heap rows ∧
      t.heap.keys = s.heap.keys \ rows.toFinset ∧
      t.reg (DCH.PointerMachine.Arena.head R) = .nil ∧
      t.reg (DCH.PointerMachine.Arena.null R) = .nil ∧
      ∀ r : Fin R, t.reg (DCH.PointerMachine.Arena.port r) = s.reg (DCH.PointerMachine.Arena.port r) := by
  obtain ⟨t, run, heap, outHead, outNil, ports⟩ :=
    DCH.PointerMachine.Arena.sweep_runs (R := R) (F := 8) s rows nd spine head nilReg
  exact ⟨t, by simpa [reclaimClipSym] using run, heap,
    by rw [heap, DCH.PointerMachine.Arena.clearedRows_keys], outHead, outNil, ports⟩

abbrev applyShortcutsSym_runs := @reclaimClipSym_runs

theorem applyShortcutsSym_linear (R : ℕ) (s : Store (R + 4) 10) (rows : List ℕ)
    (nd : rows.Nodup) (spine : OwnershipRows s.heap rows)
    (head : s.reg (DCH.PointerMachine.Arena.head R) = DCH.PointerMachine.Arena.front rows .nil)
    (nilReg : s.reg (DCH.PointerMachine.Arena.null R) = .nil)
    (L : List Point) (window : rows.length ≤ L.length + 2) :
    ∃ t, (applyShortcutsSym R).Runs s t (9 * (1 + L.length)) s.size ∧
      t.heap = DCH.PointerMachine.Arena.clearedRows s.heap rows := by
  obtain ⟨t, run, heap, _, _, _⟩ :=
    reclaimClipSym_runs R s rows nd spine head nilReg
  refine ⟨t, ?_, heap⟩
  have bound : 4 * rows.length + 1 ≤ 9 * (1 + L.length) := by omega
  simpa [applyShortcutsSym, reclaimClipSym] using run.mono bound le_rfl

/-- Allocate one blank ten-field shortcut row in the caller's final register.
The caller fills its endpoint and extent fields from the sampled source rows. -/
def createShortcutsSym (R : ℕ) : Routine (R + 1) 10 :=
  DCH.Unified.Barrier.allocReg (R := R + 1) (F := 10) (Fin.last R)

theorem createShortcutsSym_runs (R : ℕ) (s : Store (R + 1) 10) :
    let a := s.heap.keys.sup Nat.succ
    (createShortcutsSym R).Runs s
      ⟨Function.update s.reg (Fin.last R) (.ptr a), s.heap.insert a (fun _ => .nil)⟩
      1 (s.size + 1) := by
  simpa [createShortcutsSym] using
    (DCH.Unified.Barrier.allocReg_runs s (Fin.last R))

/-! ### Pure splice and creation plans -/

abbrev ApplyPlan := DCH.Merger.ApplyShortcuts.Result

def applyShortcutsPlan (c : DCH.Merger.ApplyShortcuts.Cursor) (L : List Point) : ApplyPlan :=
  DCH.Merger.ApplyShortcuts.apply c L

abbrev applyShortcutsPlan_correct := @DCH.Merger.ApplyShortcuts.apply_correct

abbrev CreatePlan := DCH.Merger.CreateShortcuts.Result

def createShortcutsPlan (guards : List DCH.Merger.Overlay.CutGuard) (markers vertices : List Point)
    (gaps : List (ℝ × ℝ)) : CreatePlan :=
  DCH.Merger.CreateShortcuts.create guards markers vertices gaps

abbrev createShortcutsPlan_correct := @DCH.Merger.CreateShortcuts.create_correct
abbrev sampled_create_interiors := @DCH.Merger.CreateShortcuts.Renewed.sampled

/-- The compiled ten-field predicate suite decides the geometric signs on one
eventual parameter set for every finite source pool. -/
abbrev symbolic_predicates_agree := DCH.Unified.Merger.PerturbCmp.suite_agrees

end DCH.Unified.Merger.SymbolicClip

end
end
