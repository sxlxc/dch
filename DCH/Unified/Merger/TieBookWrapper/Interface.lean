module
public import DCH.Unified.Merger.TieBookWrapper.Base
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

def payload (v : Data) (h : Heap) (p : Point) (i : ℕ) : Prop :=
  ∃ r, h.lookup i = some r ∧ r 0 = .ptr (v p).base ∧
    r 3 = .ptr (v p).inner ∧ r 4 = bit (v p).side

structure Tape (v : Data) (h : Heap) (w : Word) (ps : List Point) : Prop where
  rows : ∃ ids, h.keys = ids.toFinset ∧ ids.Nodup ∧ Spine 1 h w ids ∧
    List.Forall₂ (payload v h) ps ids

def delivered (I J : Inputs) (p : Point) : List Point :=
  if p ∈ J.points then [p] else I.report J

abbrev volume (I : Inputs) := 1 + I.left.length + I.right.length

/-- The report owns its cells, independently of the core and the caller. -/
structure Returned (v : Data) (h core f : Heap) (w : Word) (ps : List Point) : Prop where
  parts : ∃ a, h = a ∪ (core ∪ f) ∧ a.Disjoint (core ∪ f) ∧ core.Disjoint f ∧ Tape v a w ps

/-- The low flag can also be present on a shared pivot during a prepared edit.
The witness H in replaceCore_runs records the stable flags before preparation. -/
structure DisjointPaddedMerger where
  regs : ℕ
  hregs : 10 ≤ regs
  C : ℕ
  hC : 0 < C
  createCore : Routine regs 10
  flipCore : Bool → Routine regs 10
  replaceCore : Bool → Routine regs 10
  reclaimCore : Routine regs 10
  CoreRep : Directory → ℕ → Inputs → Finset Point → Name → ℕ → Heap → Prop
  root_mem : ∀ {d r I H u k h}, CoreRep d r I H u k h → r ∈ h.keys
  live_space : ∀ {d r I H u k h}, CoreRep d r I H u k h → h.keys.card ≤ C * volume I
  base_disjoint : ∀ {d r I H u k h}, CoreRep d r I H u k h →
    (∀ p ∈ I.points, d.base p ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)
  locator_base : ∀ {d r I H u k h}, CoreRep d r I H u k h →
    ∀ p ∈ I.visible, ∃ row, h.lookup (u p) = some row ∧
      row 0 = .ptr (d.base p) ∧ row 4 = bit (Tie.leader I H p)
  inj_loc : ∀ {d r I H u k h}, CoreRep d r I H u k h → Set.InjOn u (Tie.Book.scope I)
  closed_ptrs : ∀ {d r I H u k h}, CoreRep d r I H u k h →
    ∀ i row, h.lookup i = some row → ∀ j : Fin 10, ∀ a, row j = .ptr a →
      a ∈ h.keys ∨ ∃ p ∈ I.points, a = d.base p
  rep_congr_dir : ∀ {d e r I H u k h}, CoreRep d r I H u k h →
    (∀ p ∈ I.points, e.base p = d.base p) → CoreRep e r I H u k h
  createCore_runs : ∀ (d : Directory) (I : Inputs) (s : Store regs 10) (f : Heap) (a b : List ℕ),
    I.Legal → s.heap = f → DirStored10 d f I.points →
    Packet10 d f (s.reg ⟨0,by omega⟩) I.left a → Packet10 d f (s.reg ⟨1,by omega⟩) I.right b →
    a.Nodup → b.Nodup →
    ∃ t r u k h w, createCore.Runs s t w (C * volume I + f.keys.card) ∧
      t.reg ⟨9,by omega⟩ = .ptr r ∧ CoreRep d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by omega⟩) I.visible ∧ w+k ≤ C * volume I
  flipCore_runs : ∀ {d r I H u k h} (side : Bool) (p : Point) (s : Store regs 10) (f : Heap),
    CoreRep d r I H u k h → I.Legal → Tie.Flags I H → p ∈ I.visible →
    p ∈ I.left → p ∈ I.right → Tie.leader I H p = side →
    s.heap = h ∪ f → h.Disjoint f → DirStored10 d f I.points →
    s.reg ⟨9,by omega⟩ = .ptr r → s.reg ⟨0,by omega⟩ = .ptr (u p) →
    ∃ t u' k' h' w, (flipCore side).Runs s t w (C * volume I + f.keys.card) ∧
      t.heap = h' ∪ f ∧ h'.Disjoint f ∧ t.reg ⟨9,by omega⟩ = .ptr r ∧
      t.reg ⟨0,by omega⟩ = .ptr (u' p) ∧ CoreRep d r I (Tie.prepare I H (!side) p) u' k' h' ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧ w+k' ≤ k+C
  replaceCore_runs : ∀ {d r I H u k h} (side : Bool) (p : Point) (L : List Point)
      (s : Store regs 10) (f : Heap) (a : List ℕ),
    let K := Tie.prepare I H side p
    CoreRep d r I K u k h → I.Legal → Tie.Flags I H → LegalReplace I side p L → p ∉ L →
    Tie.leader I K p = side → s.heap = h ∪ f → h.Disjoint f →
    DirStored10 d f (I.points ∪ L.toFinset) → s.reg ⟨9,by omega⟩ = .ptr r →
    s.reg ⟨0,by omega⟩ = .ptr (u p) → Packet10 d f (s.reg ⟨1,by omega⟩) L a → a.Nodup →
    let J := I.replace side p L
    let G := Tie.retire K side p
    ∃ t u' k' h' w, (replaceCore side).Runs s t w (C * (volume I + L.length) + f.keys.card) ∧
      t.reg ⟨9,by omega⟩ = .ptr r ∧ CoreRep d r J G u' k' h' ∧
      Returned (values d J G u') t.heap h' f (t.reg ⟨0,by omega⟩) (delivered I J p) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧ w+k' ≤ k+C*(1+L.length+(I.report J).length)
  reclaimCore_runs : ∀ {d r I H u k h} (s : Store regs 10) (f : Heap),
    CoreRep d r I H u k h → s.heap = h ∪ f → h.Disjoint f → s.reg ⟨9,by omega⟩ = .ptr r →
    ∃ t w, reclaimCore.Runs s t w s.size ∧ t.heap = f ∧ w ≤ C*(1+h.keys.card)

end DCH.Unified.Merger.TieBookWrapper
