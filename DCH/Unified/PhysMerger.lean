module

public import DCH.Unified.Barrier
public import DCH.Merger.Interface
public import DCH.JoinDelete.BaseRecords
import Mathlib.Tactic

/-! Clean physical `PointerMachine` contract for Paper Theorem 4 (the amortized
$O(1 + |L| + |L'|)$ two-source Merger) at uniform field width `F = 10` with real
hardware `.release` and linear live/peak space (zero ultrafilters). -/

@[expose] public section
noncomputable section
namespace DCH.Unified
open PointerMachine HeapFrame Merger
open JoinDelete.Physical (Directory)
open scoped Classical

/-- A base directory stored inside a 10-field heap: every point in `S` has a
readable base record whose first two fields hold its exact real coordinates. -/
def DirStored10 (d : Directory) (h : Rows 10) (S : Finset Point) : Prop :=
  (∀ p ∈ S, ∃ row, h.lookup (d.base p) = some row ∧
    row 0 = .scalar p.1 ∧ row 1 = .scalar p.2) ∧
  Set.InjOn d.base (↑S : Set Point)

/-- A singly-linked packet of points in a 10-field heap:
field `0` points to `d.base p`, field `1` points to the next packet cell. -/
def Packet10 (d : Directory) (h : Rows 10) : Word → List Point → List ℕ → Prop
  | w, [], [] => w = .nil
  | w, p :: ps, addr :: addrs =>
    w = .ptr addr ∧
    ∃ row, h.lookup addr = some row ∧
      row 0 = .ptr (d.base p) ∧
      Packet10 d h (row 1) ps addrs
  | _, _, _ => False

/-- An output report packet whose cells carry stable caller bases (field `0`),
next links (field `1`), and published merger locators (field `3`). The packet
cells `outAddrs` are disjoint from both `owned` and `frame` so the caller owns
and can release them directly. -/
def ReportPacket10 (d : Directory) (h : Rows 10) (loc : LocatorTable) :
    Word → List Point → List ℕ → Prop
  | w, [], [] => w = .nil
  | w, p :: ps, addr :: addrs =>
    w = .ptr addr ∧
    ∃ row, h.lookup addr = some row ∧
      row 0 = .ptr (d.base p) ∧
      row 3 = .ptr (loc.locate p) ∧
      ReportPacket10 d h loc (row 1) ps addrs
  | _, _, _ => False

/-- A single concrete finite `PointerMachine` implementation of Paper Theorem 4
at record width `F = 10`, with real hardware `.release` reclamation and framed
linear peak space. -/
structure PhysMerger where
  regs : ℕ
  hregs : 10 ≤ regs
  create : Routine regs 10
  replace : Bool → Routine regs 10
  reclaim : Routine regs 10
  C : ℕ
  hC : 0 < C
  /-- Representation of an active merger rooted at `dir` owning exactly `owned`,
  with nonnegative potential `phi`. -/
  Rep : Directory → ℕ → Inputs → LocatorTable → ℕ → Rows 10 → Prop
  valid_loc : ∀ {d dir I loc phi owned},
    Rep d dir I loc phi owned → loc.Valid I
  live_space : ∀ {d dir I loc phi owned},
    Rep d dir I loc phi owned →
    owned.keys.card ≤ C * (1 + I.left.length + I.right.length)
  base_disjoint : ∀ {d dir I loc phi owned},
    Rep d dir I loc phi owned →
    (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)
  locator_base : ∀ {d dir I loc phi owned},
    Rep d dir I loc phi owned →
    ∀ p ∈ I.visible, ∃ row, owned.lookup (loc.locate p) = some row ∧
      row 0 = .ptr (d.base p)
  closed_ptrs : ∀ {d dir I loc phi owned},
    Rep d dir I loc phi owned →
    ∀ i row, owned.lookup i = some row →
      ∀ f : Fin 10, ∀ addr, row f = .ptr addr →
        addr ∈ owned.keys ∨ ∃ p ∈ I.points, addr = d.base p
  rep_congr_dir : ∀ {d d' dir I loc phi owned},
    Rep d dir I loc phi owned →
    (∀ p ∈ I.points, d'.base p = d.base p) →
    Rep d' dir I loc phi owned
  create_runs : ∀ (d : Directory) (I : Inputs) (s : Store regs 10)
      (frame : Rows 10) (aAddrs bAddrs : List ℕ),
    I.Legal →
    s.heap = frame →
    DirStored10 d frame I.points →
    Packet10 d frame (s.reg ⟨0, by omega⟩) I.left aAddrs →
    Packet10 d frame (s.reg ⟨1, by omega⟩) I.right bAddrs →
    aAddrs.Nodup → bAddrs.Nodup →
    ∃ t owned outRows dir loc phi work outAddrs,
      create.Runs s t work (C * (1 + I.left.length + I.right.length) + frame.keys.card) ∧
      t.heap = owned ∪ outRows ∪ frame ∧
      owned.Disjoint frame ∧ outRows.Disjoint frame ∧ owned.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg ⟨9, by omega⟩ = .ptr dir ∧
      Rep d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0, by omega⟩) I.visible outAddrs ∧
      work + phi ≤ C * (1 + I.left.length + I.right.length)
  replace_runs : ∀ (d d' : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
      (phi : ℕ) (side : Bool) (p : Point) (L : List Point)
      (s : Store regs 10) (owned frame : Rows 10) (lAddrs : List ℕ),
    Rep d dir I loc phi owned →
    (∀ q ∈ I.points, d'.base q = d.base q) →
    LegalReplace I side p L →
    s.heap = owned ∪ frame → owned.Disjoint frame →
    DirStored10 d' frame (I.points ∪ L.toFinset) →
    s.reg ⟨9, by omega⟩ = .ptr dir →
    s.reg ⟨0, by omega⟩ = .ptr (loc.locate p) →
    Packet10 d' frame (s.reg ⟨1, by omega⟩) L lAddrs →
    lAddrs.Nodup →
    let I' := I.replace side p L
    let report := I.report I'
    ∃ t owned' outRows loc' phi' work outAddrs,
      (replace side).Runs s t work
        (C * (1 + I.left.length + I.right.length + L.length) + frame.keys.card) ∧
      t.heap = owned' ∪ outRows ∪ frame ∧
      owned'.Disjoint frame ∧ outRows.Disjoint frame ∧ owned'.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg ⟨9, by omega⟩ = .ptr dir ∧
      Rep d' dir I' loc' phi' owned' ∧
      (∀ q ∈ I.visible, q ∈ I'.visible → loc'.locate q = loc.locate q) ∧
      ReportPacket10 d' t.heap loc' (t.reg ⟨0, by omega⟩) report outAddrs ∧
      work + phi' ≤ phi + C * (1 + L.length + report.length)
  reclaim_runs : ∀ (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
      (phi : ℕ) (s : Store regs 10) (owned frame : Rows 10),
    Rep d dir I loc phi owned →
    s.heap = owned ∪ frame → owned.Disjoint frame →
    s.reg ⟨9, by omega⟩ = .ptr dir →
    ∃ t work,
      reclaim.Runs s t work s.size ∧
      t.heap = frame ∧
      work ≤ C * (1 + owned.keys.card)

namespace PhysMerger

/-- State packaged for the abstract `Merger.Spec` interface (zero ultrafilter). -/
structure AbstractState (M : PhysMerger) where
  dir : Directory
  root : ℕ
  owned : Rows 10
  inputs : Inputs
  loc : LocatorTable
  phi : ℕ

private def baseRow10 (p : Point) : Fin 10 → Word :=
  Function.update (Function.update (fun _ => .nil) 0 (.scalar p.1)) 1 (.scalar p.2)

private def packetRow10 (baseAddr : ℕ) (next : Word) : Fin 10 → Word :=
  Function.update (Function.update (fun _ => .nil) 0 (.ptr baseAddr)) 1 next

private theorem packet10_mono {d : Directory} {h1 h2 : Rows 10} {w : Word}
    {ps : List Point} {as_ : List ℕ} (hp : Packet10 d h1 w ps as_)
    (heq : ∀ a ∈ as_, h2.lookup a = h1.lookup a) : Packet10 d h2 w ps as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp
    | cons a rest =>
      obtain ⟨hw, row, rd, r0, tail⟩ := hp
      exact ⟨hw, row, (heq a (.head _)).trans rd, r0, ih tail (fun b hb => heq b (.tail _ hb))⟩

private theorem build_dir_map (d : Directory) (S : Finset Point)
    (hinj : Set.InjOn d.base (↑S : Set Point)) :
    ∃ h : Rows 10,
      h.keys = S.image d.base ∧
      ∀ p ∈ S, h.lookup (d.base p) = some (baseRow10 p) := by
  induction S using Finset.induction with
  | empty => exact ⟨∅, by simp, fun _ hp => (Finset.notMem_empty _ hp).elim⟩
  | @insert p S hp ih =>
    have hinjS : Set.InjOn d.base (↑S : Set Point) :=
      hinj.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    obtain ⟨h, hkeys, hlk⟩ := ih hinjS
    refine ⟨h.insert (d.base p) (baseRow10 p), ?_, ?_⟩
    · ext a
      rw [Finmap.mem_keys, Finmap.mem_insert, ← Finmap.mem_keys, hkeys]
      simp
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · simp
      · have hne : d.base q ≠ d.base p := fun eq =>
          hp (hinj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hqS))
            (Finset.mem_coe.mpr (Finset.mem_insert_self ..)) eq ▸ hqS)
        rw [Finmap.lookup_insert_of_ne _ hne]
        exact hlk q hqS

private theorem build_packet_rows (d : Directory) (xs : List Point) (k : ℕ) :
    ∃ (h : Rows 10) (w : Word),
      h.keys = ((List.range xs.length).map (k + ·)).toFinset ∧
      Packet10 d h w xs ((List.range xs.length).map (k + ·)) := by
  induction xs generalizing k with
  | nil => exact ⟨∅, .nil, by simp, rfl⟩
  | cons x xs ih =>
    obtain ⟨h, w, hkeys, hpkt⟩ := ih (k + 1)
    refine ⟨h.insert k (packetRow10 (d.base x) w), .ptr k, ?_, ?_⟩
    · ext a
      rw [Finmap.mem_keys, Finmap.mem_insert, ← Finmap.mem_keys, hkeys]
      simp only [List.mem_toFinset, List.mem_map, List.mem_range, List.length_cons]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨0, Nat.zero_lt_succ _, by omega⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        cases j with
        | zero => exact .inl (by omega)
        | succ j => exact .inr ⟨j, Nat.lt_of_succ_lt_succ hj, by omega⟩
    · have hrange : (List.range (xs.length + 1)).map (k + ·) =
          k :: (List.range xs.length).map ((k + 1) + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by omega) ?_
        apply List.map_congr_left; intro j _; simp only [Function.comp_apply]; omega
      rw [List.length_cons, hrange]
      refine ⟨rfl, packetRow10 (d.base x) w, Finmap.lookup_insert _, by simp [packetRow10], ?_⟩
      have r1 : packetRow10 (d.base x) w 1 = w := by simp [packetRow10]
      rw [r1]
      apply packet10_mono hpkt
      intro a ha
      rw [List.mem_map] at ha
      obtain ⟨j, _, rfl⟩ := ha
      exact Finmap.lookup_insert_of_ne _ (by omega)

/-- Extend an existing partial directory `d` (defined on `old`, disjoint from `avoid`)
to `old ∪ fresh`, plus build two linked packets `A, B` in a frame disjoint from `avoid`. -/
private theorem exists_extended_frame (d : Directory) (old fresh : Finset Point)
    (A B : List Point) (avoid : Finset ℕ)
    (hold : (∀ p ∈ old, d.base p ∉ avoid) ∧ Set.InjOn d.base (↑old : Set Point)) :
    ∃ (d' : Directory) (frame : Rows 10) (wA wB : Word) (aAddrs bAddrs : List ℕ),
      (∀ p ∈ old, d'.base p = d.base p) ∧
      Disjoint frame.keys avoid ∧
      DirStored10 d' frame (old ∪ fresh) ∧
      Packet10 d' frame wA A aAddrs ∧
      Packet10 d' frame wB B bAddrs ∧
      aAddrs.Nodup ∧ bAddrs.Nodup ∧
      frame.keys.card ≤ (old ∪ fresh).card + A.length + B.length := by
  let used := avoid ∪ old.image d.base
  let start := used.sup Nat.succ
  let diff := (fresh \ old).toList
  let d' : Directory := ⟨fun p => if p ∈ old then d.base p else start + diff.idxOf p, fun _ => 0, fun _ => none⟩
  have hagree : ∀ p ∈ old, d'.base p = d.base p := fun p hp => by simp [d', hp]
  have hgt_used : ∀ x ∈ used, x < start := fun x hx => Finset.le_sup (f := Nat.succ) hx
  have hinj' : Set.InjOn d'.base (↑(old ∪ fresh) : Set Point) := by
    intro p hp q hq eq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    by_cases hpo : p ∈ old <;> by_cases hqo : q ∈ old
    · exact hold.2 (Finset.mem_coe.mpr hpo) (Finset.mem_coe.mpr hqo)
        ((hagree p hpo).symm.trans (eq.trans (hagree q hqo)))
    · exfalso
      have hlt : d.base p < start := hgt_used _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpo))
      simp only [d', hpo, hqo, ↓reduceIte] at eq; omega
    · exfalso
      have hlt : d.base q < start := hgt_used _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqo))
      simp only [d', hpo, hqo, ↓reduceIte] at eq; omega
    · simp only [d', hpo, hqo, ↓reduceIte] at eq
      have hpd : p ∈ diff := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp hp').resolve_left hpo, hpo⟩)
      have hqd : q ∈ diff := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp hq').resolve_left hqo, hqo⟩)
      have eqi : diff.idxOf p = diff.idxOf q := by omega
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hpd)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hqd)
      rw [← h1, ← h2]; simp [eqi]
  obtain ⟨hD, hDkeys, hDlk⟩ := build_dir_map d' (old ∪ fresh) hinj'
  let aStart := (avoid ∪ hD.keys).sup Nat.succ
  let bStart := aStart + A.length
  obtain ⟨hA_, wA, hAkeys, hApkt⟩ := build_packet_rows d' A aStart
  obtain ⟨hB_, wB, hBkeys, hBpkt⟩ := build_packet_rows d' B bStart
  have hgt_D : ∀ x ∈ avoid ∪ hD.keys, x < aStart := fun x hx => Finset.le_sup (f := Nat.succ) hx
  have disDA : hD.Disjoint hA_ := by
    intro x hx1 hx2
    have hlt : x < aStart := hgt_D x (Finset.mem_union_right _ (Finmap.mem_keys.mpr hx1))
    rw [← Finmap.mem_keys, hAkeys, List.mem_toFinset, List.mem_map] at hx2
    obtain ⟨j, _, rfl⟩ := hx2; omega
  have disDB : hD.Disjoint hB_ := by
    intro x hx1 hx2
    have hlt : x < aStart := hgt_D x (Finset.mem_union_right _ (Finmap.mem_keys.mpr hx1))
    rw [← Finmap.mem_keys, hBkeys, List.mem_toFinset, List.mem_map] at hx2
    obtain ⟨j, _, rfl⟩ := hx2; omega
  have disAB : hA_.Disjoint hB_ := by
    intro x hx1 hx2
    rw [← Finmap.mem_keys, hAkeys, List.mem_toFinset, List.mem_map] at hx1
    rw [← Finmap.mem_keys, hBkeys, List.mem_toFinset, List.mem_map] at hx2
    obtain ⟨i, hi, rfl⟩ := hx1; obtain ⟨j, _, eq⟩ := hx2
    simp only [List.mem_range] at hi; omega
  let frame := hD ∪ (hA_ ∪ hB_)
  have hnodup : ∀ k n, ((List.range n).map (k + ·)).Nodup := fun k n =>
    List.nodup_range.map (fun _ _ h => by omega)
  refine ⟨d', frame, wA, wB, (List.range A.length).map (aStart + ·),
    (List.range B.length).map (bStart + ·), hagree, ?_, ?_, ?_, ?_,
    hnodup aStart A.length, hnodup bStart B.length, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxa
    simp only [frame, Finmap.keys_union, Finset.mem_union] at hx
    rcases hx with hxD | hxA | hxB
    · rw [hDkeys, Finset.mem_image] at hxD
      obtain ⟨p, hp, rfl⟩ := hxD
      by_cases hpo : p ∈ old
      · rw [hagree p hpo] at hxa; exact hold.1 p hpo hxa
      · have hlt : d'.base p < start := by
          have := hgt_used _ (Finset.mem_union_left _ hxa)
          exact this
        simp only [d', hpo, ↓reduceIte] at hlt; omega
    · have hlt : x < aStart := hgt_D x (Finset.mem_union_left _ hxa)
      rw [hAkeys, List.mem_toFinset, List.mem_map] at hxA
      obtain ⟨j, _, rfl⟩ := hxA; omega
    · have hlt : x < aStart := hgt_D x (Finset.mem_union_left _ hxa)
      rw [hBkeys, List.mem_toFinset, List.mem_map] at hxB
      obtain ⟨j, _, rfl⟩ := hxB; omega
  · refine ⟨?_, hinj'⟩
    intro p hp
    have hmem : d'.base p ∈ hD := by
      rw [← Finmap.mem_keys, hDkeys]; exact Finset.mem_image_of_mem _ hp
    refine ⟨baseRow10 p, ?_, by simp [baseRow10], by simp [baseRow10]⟩
    rw [Finmap.lookup_union_left hmem]
    exact hDlk p hp
  · apply packet10_mono hApkt
    intro a ha
    have hmA : a ∈ hA_ := by rw [← Finmap.mem_keys, hAkeys]; exact List.mem_toFinset.mpr ha
    rw [Finmap.lookup_union_right (fun h => disDA a h hmA), Finmap.lookup_union_left hmA]
  · apply packet10_mono hBpkt
    intro a ha
    have hmB : a ∈ hB_ := by rw [← Finmap.mem_keys, hBkeys]; exact List.mem_toFinset.mpr ha
    rw [Finmap.lookup_union_right (fun h => disDB a h hmB),
      Finmap.lookup_union_right (fun h => disAB a h hmB)]
  · calc frame.keys.card
        ≤ hD.keys.card + (hA_ ∪ hB_).keys.card := by
          simp only [frame, Finmap.keys_union]; exact Finset.card_union_le ..
      _ ≤ hD.keys.card + (hA_.keys.card + hB_.keys.card) := by
          simp only [Finmap.keys_union]; exact Nat.add_le_add_left (Finset.card_union_le ..) _
      _ ≤ (old ∪ fresh).card + (A.length + B.length) := by
          rw [hDkeys, hAkeys, hBkeys,
            List.toFinset_card_of_nodup (hnodup aStart A.length),
            List.toFinset_card_of_nodup (hnodup bStart B.length)]
          simp only [List.length_map, List.length_range]
          exact Nat.add_le_add_right Finset.card_image_le _
      _ = (old ∪ fresh).card + A.length + B.length := by omega

/-- Any `PhysMerger` automatically yields a standard `Merger.Spec` (with zero
ultrafilter!), plugging directly into `OptimalHull`, `ChartBootstrap`, `Kinetic`,
and `Parametric`. -/
def abstractOps (M : PhysMerger) : Merger.Operations (AbstractState M) where
  create A B r :=
    ∃ (I : Inputs), I.left = A ∧ I.right = B ∧ I.Legal ∧
      r.state.inputs = I ∧
      M.Rep r.state.dir r.state.root I r.state.loc r.state.phi r.state.owned ∧
      r.output = I.visible.map r.state.loc.locate ∧
      r.time + r.state.phi ≤ M.C * (1 + I.left.length + I.right.length) ∧
      r.peak ≤ (M.C + 3) * (1 + I.left.length + I.right.length)
  replace s side addr L r :=
    ∃ (p : Point),
      s.loc.locate p = addr ∧
      LegalReplace s.inputs side p L ∧
      let I' := s.inputs.replace side p L
      r.state.root = s.root ∧
      r.state.inputs = I' ∧
      M.Rep r.state.dir r.state.root I' r.state.loc r.state.phi r.state.owned ∧
      r.output = (s.inputs.report I').map r.state.loc.locate ∧
      (∀ q ∈ s.inputs.visible, q ∈ I'.visible → r.state.loc.locate q = s.loc.locate q) ∧
      r.time + r.state.phi ≤ s.phi + M.C * (1 + L.length + r.output.length) ∧
      r.peak ≤ (M.C + 3) * (1 + s.inputs.left.length + s.inputs.right.length + L.length)
  space s := s.owned.keys.card
  read s i := s.loc.deref i

def abstractRep (M : PhysMerger) (s : AbstractState M) (I : Inputs) (loc : LocatorTable) : Prop :=
  s.inputs = I ∧ s.loc = loc ∧ M.Rep s.dir s.root I loc s.phi s.owned

theorem toMergerSpec (M : PhysMerger) :
    Merger.Spec (abstractOps M) (abstractRep M) (fun s => s.phi) (M.C + 3) where
  locators := by
    rintro s I loc ⟨rfl, rfl, hrep⟩
    exact ⟨M.valid_loc hrep, fun p hp => M.valid_loc hrep p hp⟩
  live := by
    rintro s I loc ⟨rfl, rfl, hrep⟩
    exact (M.live_space hrep).trans (Nat.mul_le_mul_right _ (by omega))
  create_total := by
    intro I legal
    obtain ⟨d, frame, wA, wB, aAddrs, bAddrs, _, _, hdir, hA, hB, ndA, ndB, hcard⟩ :=
      exists_extended_frame ⟨fun _ => 0, fun _ => 0, fun _ => none⟩ ∅ I.points I.left I.right ∅
        ⟨fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
    rw [Finset.empty_union] at hdir hcard
    let reg : Fin M.regs → Word :=
      Function.update (Function.update (fun _ => .nil) ⟨0, by have := M.hregs; omega⟩ wA)
        ⟨1, by have := M.hregs; omega⟩ wB
    let s : Store M.regs 10 := ⟨reg, frame⟩
    have r0 : s.reg ⟨0, by have := M.hregs; omega⟩ = wA := by simp [s, reg]
    have r1 : s.reg ⟨1, by have := M.hregs; omega⟩ = wB := by simp [s, reg]
    obtain ⟨t, owned, outRows, dir, loc, phi, work, outAddrs, _, _, _, _, _, _, _, _, hrep, _, htime⟩ :=
      M.create_runs d I s frame aAddrs bAddrs legal rfl hdir (r0 ▸ hA) (r1 ▸ hB) ndA ndB
    have hpts : I.points.card ≤ I.left.length + I.right.length :=
      (Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _))
    have hpeak : M.C * (1 + I.left.length + I.right.length) + frame.keys.card ≤
        (M.C + 3) * (1 + I.left.length + I.right.length) := by
      nlinarith
    exact ⟨⟨⟨d, dir, owned, I, loc, phi⟩, I.visible.map loc.locate, work,
      M.C * (1 + I.left.length + I.right.length) + frame.keys.card⟩,
      I, rfl, rfl, legal, rfl, hrep, rfl, htime, hpeak⟩
  create_correct := by
    intro I _ r ⟨J, hL, hR, _, hI, hrep, hout, htime, hpeak⟩
    have hEq : J = I := by cases I; cases J; simp_all
    subst hEq
    exact ⟨r.state.loc, ⟨hI, rfl, hrep⟩, hout,
      htime.trans (Nat.mul_le_mul_right _ (by omega)), hpeak⟩
  replace_total := by
    rintro s I loc ⟨rfl, rfl, hrep⟩ side p L legal
    obtain ⟨d', frame, wL, _, lAddrs, _, hagree, hdis, hdir, hL, _, ndL, _, hcard⟩ :=
      exists_extended_frame s.dir s.inputs.points L.toFinset L [] s.owned.keys (M.base_disjoint hrep)
    have hDis : s.owned.Disjoint frame := by
      intro x hx1 hx2
      exact Finset.disjoint_right.mp hdis (Finmap.mem_keys.mpr hx1) (Finmap.mem_keys.mpr hx2)
    let reg : Fin M.regs → Word :=
      Function.update
        (Function.update (Function.update (fun _ => .nil) ⟨9, by have := M.hregs; omega⟩ (.ptr s.root))
          ⟨0, by have := M.hregs; omega⟩ (.ptr (s.loc.locate p)))
        ⟨1, by have := M.hregs; omega⟩ wL
    let st : Store M.regs 10 := ⟨reg, s.owned ∪ frame⟩
    have r9 : st.reg ⟨9, by have := M.hregs; omega⟩ = .ptr s.root := by simp [st, reg]
    have r0 : st.reg ⟨0, by have := M.hregs; omega⟩ = .ptr (s.loc.locate p) := by simp [st, reg]
    have r1 : st.reg ⟨1, by have := M.hregs; omega⟩ = wL := by simp [st, reg]
    obtain ⟨t, owned', outRows, loc', phi', work, outAddrs, _, _, _, _, _, _, _, _, hrep', hkeep, _, htime⟩ :=
      M.replace_runs s.dir d' s.root s.inputs s.loc s.phi side p L st s.owned frame lAddrs
        hrep hagree legal rfl hDis hdir r9 r0 (r1 ▸ hL) ndL
    have hpts : (s.inputs.points ∪ L.toFinset).card ≤ s.inputs.left.length + s.inputs.right.length + L.length := by
      calc (s.inputs.points ∪ L.toFinset).card
          ≤ s.inputs.points.card + L.toFinset.card := Finset.card_union_le ..
        _ ≤ (s.inputs.left.length + s.inputs.right.length) + L.length :=
            Nat.add_le_add ((Finset.card_union_le ..).trans
              (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
              (List.toFinset_card_le _)
    have hpeak : M.C * (1 + s.inputs.left.length + s.inputs.right.length + L.length) + frame.keys.card ≤
        (M.C + 3) * (1 + s.inputs.left.length + s.inputs.right.length + L.length) := by
      simp only [List.length_nil, Nat.add_zero] at hcard; nlinarith
    let I' := s.inputs.replace side p L
    let out := (s.inputs.report I').map loc'.locate
    have hlen : out.length = (s.inputs.report I').length := List.length_map ..
    exact ⟨⟨⟨d', s.root, owned', I', loc', phi'⟩, out, work,
      M.C * (1 + s.inputs.left.length + s.inputs.right.length + L.length) + frame.keys.card⟩,
      p, rfl, legal, rfl, rfl, hrep', rfl, hkeep, hlen ▸ htime, hpeak⟩
  replace_correct := by
    rintro s I loc ⟨rfl, rfl, hrep⟩ side p L legal r
      ⟨q, haddr, hlegQ, hroot, hI', hrep', hout, hkeep, htime, hpeak⟩
    have hv := M.valid_loc hrep
    have hpq : q = p :=
      Option.some.inj ((hv q hlegQ.exposed).symm.trans ((congrArg s.loc.deref haddr).trans (hv p legal.exposed)))
    subst hpq
    exact ⟨r.state.loc, ⟨hI', rfl, hrep'⟩, hout, hkeep,
      htime.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), hpeak⟩

end PhysMerger
end DCH.Unified
