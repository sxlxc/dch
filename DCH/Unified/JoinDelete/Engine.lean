module

public import DCH.Unified.JoinDelete.Routines
import Mathlib.Tactic

/-! The single finite, depth-independent `PointerMachine` engine for Join–Delete
deletions, tombstone flushing, and `CheckExtractor` rebuilding, together with its
verified single-step transition lemmas and compositional amortized + peak-space
theorems (`delAt_runs`, `check_runs`, `engine_delAt_top`, `engine_check_top`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-! ### Section 1: Potential, Peak-Space Constants, Bank Wrappers & Algebraic Helpers -/

/-- Credit units released to a caller upon completing `delAt` on a subtree of form `f`. -/
def remUnits : Form → ℕ
  | .leaf => 5
  | .branch _ _ _ => 17

/-- Combined real potential of a tagged tree: merger potential + weighted credit. -/
def treePhi (M : PhysMerger) (live : ℕ → Bool) (t : TNode M) : ℕ :=
  t.mergerPhi + unitWeight M * (t.totalCredit live).toNat

-- Peak-space constants matching `peak_fork_step_both` in `Block.lean`.
def pkC0 (M : PhysMerger) : ℕ := M.C + 1
def pkC1 (M : PhysMerger) : ℕ := M.C + 1
def pkC3 (M : PhysMerger) : ℕ := 6 * M.C + 30
def pkBeta (M : PhysMerger) : ℕ := 6 * M.C + 20
def pkAlpha (M : PhysMerger) : ℕ := 2 * pkBeta M
def pkL (M : PhysMerger) : ℕ := 2 * pkAlpha M + 7 * pkC1 M + pkC3 M
def pkK (M : PhysMerger) : ℕ := 4 * pkC0 M + pkC3 M

/-- Inductive peak own-space bound for a proper subtree `t` of weight `n`. -/
def ownPeak (M : PhysMerger) (n : ℕ) (t : TNode M) : ℕ :=
  pkK M * n + pkL M * t.elems.card - pkAlpha M * (vertexFinset t.pts).card

theorem vertexFinset_card_le_elems {M : PhysMerger} (t : TNode M) :
    (vertexFinset t.pts).card ≤ t.elems.card :=
  (Finset.card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))).trans Finset.card_image_le

theorem alpha_vis_le_own {M : PhysMerger} (n : ℕ) (t : TNode M) :
    pkAlpha M * (vertexFinset t.pts).card ≤ pkK M * n + pkL M * t.elems.card := by
  have h1 := vertexFinset_card_le_elems t
  have h2 : pkAlpha M ≤ pkL M := by unfold pkL; omega
  have h3 := Nat.mul_le_mul h2 h1
  omega

theorem treeRep_live_bound {M : PhysMerger} {f : Form} {n : ℕ} {t : TNode M}
    {rNode : ℕ} {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)}
    {headOpt : Option ℕ} {th : Rows 10}
    (hg : Generated f n) (hv : t.Valid M) (hf : TNode.Fits f true t)
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    th.keys.card ≤ 4 * pkC0 M * n + 7 * pkC1 M * t.elems.card ∧
    th.keys.card ≤ ownPeak M n t := by
  have hcard := hr.card_eq
  have hcache := TNode.cache_space hv
  obtain ⟨hnodes, hent⟩ := TNode.generated_entries hg t hv hf
  have hvis := vertexFinset_card_le_elems t
  have h1 : th.keys.card ≤ pkC0 M * t.nodes + pkC1 M * t.entries := by
    unfold pkC0 pkC1; rw [hcard]; nlinarith
  have hlive : th.keys.card ≤ 4 * pkC0 M * n + 7 * pkC1 M * t.elems.card := by
    have hmulN := Nat.mul_le_mul_left (pkC0 M) (show t.nodes ≤ 4 * n by omega)
    have hmulE := Nat.mul_le_mul_left (pkC1 M) (show t.entries ≤ 7 * t.elems.card by omega)
    nlinarith
  refine ⟨hlive, ?_⟩
  have hle : th.keys.card + pkAlpha M * (vertexFinset t.pts).card ≤ pkK M * n + pkL M * t.elems.card := by
    have hK : 4 * pkC0 M ≤ pkK M := by unfold pkK; omega
    have hL : 7 * pkC1 M + pkAlpha M ≤ pkL M := by unfold pkL; omega
    nlinarith
  unfold ownPeak; omega

/-- Version of `peak_fork_step_both` without `hdens` (used for `join`'s top-level `CheckExtractor`). -/
theorem peak_fork_step_nodens {K L α β c0 c1 c3 na nb ea ea' eb eb' ex va' vb' : ℕ}
    (hsubA : ea' ≤ ea) (hsubB : eb' ≤ eb)
    (hva' : va' ≤ ea') (hvb' : vb' ≤ eb')
    (hα : 2 * β ≤ α)
    (hL : 2 * α + 7 * c1 + c3 ≤ L)
    (hK : 4 * c0 + c3 ≤ K)
    (hnb : 1 ≤ nb) :
    (K * na + L * ea' - α * va') + (4 * c0 * nb + 7 * c1 * eb') +
      (c3 + β * (va' + vb' + ex + (ea - ea') + (eb - eb'))) ≤
    K * (na + nb) + L * (ea + eb + ex) := by
  have hαva : α * va' ≤ K * na + L * ea' := by
    have : α * va' ≤ L * ea' := Nat.mul_le_mul (by omega) hva'
    omega
  zify [hsubA, hsubB, hαva]
  zify at hva' hvb' hα hL hK hnb
  nlinarith

/-! ### Banked `PhysMerger` Wrappers on `Store (Regs M) 10` -/

theorem bank_reclaim_runs (M : PhysMerger) {d : Directory} {dir : ℕ} {I : Inputs}
    {loc : LocatorTable} {phi : ℕ} {s : Store (Regs M) 10} {owned frame : Rows 10}
    (hrep : M.Rep d dir I loc phi owned)
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hr9 : s.reg (pubReg M 9) = .ptr dir) :
    ∃ t work,
      (M.reclaim.bank 24).Runs s t work s.size ∧
      t.heap = frame ∧
      work ≤ M.C * (1 + owned.keys.card) ∧
      ∀ i : Fin 24, t.reg (cReg M i) = s.reg (cReg M i) := by
  have hr9' : s.base.reg ⟨9, by have := M.hregs; omega⟩ = .ptr dir := hr9
  obtain ⟨tb, work, hrun, htHeap, hwork⟩ :=
    M.reclaim_runs d dir I loc phi s.base owned frame hrep hheap hdis hr9'
  have hbank := Routine.bank_runs M.reclaim s.extra hrun
  rw [Store.extend_base] at hbank
  exact ⟨tb.extend s.extra, work, hbank, htHeap, hwork, fun i => by simp [cReg, Store.extend, Store.extra]⟩

theorem bank_create_runs (M : PhysMerger) {d : Directory} {I : Inputs}
    {s : Store (Regs M) 10} {frame : Rows 10} {aAddrs bAddrs : List ℕ}
    (hleg : I.Legal) (hheap : s.heap = frame)
    (hdir : DirStored10 d frame I.points)
    (hpA : Packet10 d frame (s.reg (pubReg M 0)) I.left aAddrs)
    (hpB : Packet10 d frame (s.reg (pubReg M 1)) I.right bAddrs)
    (hndA : aAddrs.Nodup) (hndB : bAddrs.Nodup) :
    ∃ t owned outRows dir loc phi work outAddrs,
      (M.create.bank 24).Runs s t work (M.C * (1 + I.left.length + I.right.length) + frame.keys.card) ∧
      t.heap = owned ∪ outRows ∪ frame ∧
      owned.Disjoint frame ∧ outRows.Disjoint frame ∧ owned.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg (pubReg M 9) = .ptr dir ∧
      M.Rep d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg (pubReg M 0)) I.visible outAddrs ∧
      work + phi ≤ M.C * (1 + I.left.length + I.right.length) ∧
      ∀ i : Fin 24, t.reg (cReg M i) = s.reg (cReg M i) := by
  obtain ⟨tb, owned, outRows, dir, loc, phi, work, outAddrs, hrun, htHeap, hdOF, hdRF, hdOR,
      hkeys, hnd, hr9, hrep, hrepPkt, hwork⟩ :=
    M.create_runs d I s.base frame aAddrs bAddrs hleg hheap hdir hpA hpB hndA hndB
  have hbank := Routine.bank_runs M.create s.extra hrun
  rw [Store.extend_base] at hbank
  let t := tb.extend s.extra
  have hpub : ∀ j : Fin 10, t.reg (pubReg M j) = tb.reg ⟨j.val, by have := M.hregs; omega⟩ := fun j => by
    rw [pubReg_castAdd]; simp only [t, Store.extend, Fin.addCases_left]
  exact ⟨t, owned, outRows, dir, loc, phi, work, outAddrs, hbank, htHeap, hdOF, hdRF, hdOR,
    hkeys, hnd, (hpub 9).trans hr9, hrep, by rw [hpub 0]; exact hrepPkt, hwork,
    fun i => by simp [t, cReg, Store.extend, Store.extra]⟩

theorem bank_replace_runs (M : PhysMerger) {d d' : Directory} {dir : ℕ} {I : Inputs}
    {loc : LocatorTable} {phi : ℕ} {side : Bool} {p : Point} {L : List Point}
    {s : Store (Regs M) 10} {owned frame : Rows 10} {lAddrs : List ℕ}
    (hrep : M.Rep d dir I loc phi owned)
    (hcongr : ∀ q ∈ I.points, d'.base q = d.base q)
    (hleg : LegalReplace I side p L)
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hdir : DirStored10 d' frame (I.points ∪ L.toFinset))
    (hr9 : s.reg (pubReg M 9) = .ptr dir)
    (hr0 : s.reg (pubReg M 0) = .ptr (loc.locate p))
    (hpL : Packet10 d' frame (s.reg (pubReg M 1)) L lAddrs)
    (hndL : lAddrs.Nodup) :
    let I' := I.replace side p L
    let report := I.report I'
    ∃ t owned' outRows loc' phi' work outAddrs,
      ((M.replace side).bank 24).Runs s t work
        (M.C * (1 + I.left.length + I.right.length + L.length) + frame.keys.card) ∧
      t.heap = owned' ∪ outRows ∪ frame ∧
      owned'.Disjoint frame ∧ outRows.Disjoint frame ∧ owned'.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg (pubReg M 9) = .ptr dir ∧
      M.Rep d' dir I' loc' phi' owned' ∧
      (∀ q ∈ I.visible, q ∈ I'.visible → loc'.locate q = loc.locate q) ∧
      ReportPacket10 d' t.heap loc' (t.reg (pubReg M 0)) report outAddrs ∧
      work + phi' ≤ phi + M.C * (1 + L.length + report.length) ∧
      ∀ i : Fin 24, t.reg (cReg M i) = s.reg (cReg M i) := by
  obtain ⟨tb, owned', outRows, loc', phi', work, outAddrs, hrun, htHeap, hdOF, hdRF, hdOR,
      hkeys, hnd, hr9', hrep', hlocEq, hrepPkt, hwork⟩ :=
    M.replace_runs d d' dir I loc phi side p L s.base owned frame lAddrs
      hrep hcongr hleg hheap hdis hdir hr9 hr0 hpL hndL
  have hbank := Routine.bank_runs (M.replace side) s.extra hrun
  rw [Store.extend_base] at hbank
  let t := tb.extend s.extra
  have hpub : ∀ j : Fin 10, t.reg (pubReg M j) = tb.reg ⟨j.val, by have := M.hregs; omega⟩ := fun j => by
    rw [pubReg_castAdd]; simp only [t, Store.extend, Fin.addCases_left]
  exact ⟨t, owned', outRows, loc', phi', work, outAddrs, hbank, htHeap, hdOF, hdRF, hdOR,
    hkeys, hnd, (hpub 9).trans hr9', hrep', hlocEq, by rw [hpub 0]; exact hrepPkt, hwork,
    fun i => by simp [t, cReg, Store.extend, Store.extra]⟩

/-! ### Packet & Directory Congruence Helpers -/

theorem packet10_length {d : Directory} {h : Rows 10} {w : Word} {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d h w ps as_) : ps.length = as_.length := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => rfl | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest => obtain ⟨_, _, _, _, tl⟩ := hp; simp [ih tl]

theorem packet10_head_eq {d : Directory} {h : Rows 10} {w : Word} {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d h w ps as_) : w = optPtr as_.head? := by
  cases ps with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons _ _ => cases as_ with | nil => exact hp.elim | cons _ _ => exact hp.1

theorem reportPacket10_head_eq {d : Directory} {h : Rows 10} {loc : LocatorTable} {w : Word}
    {ps : List Point} {as_ : List ℕ} (hp : ReportPacket10 d h loc w ps as_) :
    w = optPtr as_.head? := by
  cases ps with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons _ _ => cases as_ with | nil => exact hp.elim | cons _ _ => exact hp.1

theorem packet10_congr_dir {d1 d2 : Directory} {h : Rows 10} {w : Word} {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d1 h w ps as_) (heq : ∀ q ∈ ps, d2.base q = d1.base q) :
    Packet10 d2 h w ps as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, r0, tl⟩ := hp
      exact ⟨rfl, row, lk, by rw [heq q (.head _)]; exact r0, ih tl (fun x hx => heq x (.tail _ hx))⟩

theorem reportPacket10_congr_dir {d1 d2 : Directory} {h : Rows 10} {loc : LocatorTable} {w : Word}
    {ps : List Point} {as_ : List ℕ} (hp : ReportPacket10 d1 h loc w ps as_)
    (heq : ∀ q ∈ ps, d2.base q = d1.base q) :
    ReportPacket10 d2 h loc w ps as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, r0, r3, tl⟩ := hp
      exact ⟨rfl, row, lk, by rw [heq q (.head _)]; exact r0, r3, ih tl (fun x hx => heq x (.tail _ hx))⟩

theorem packet10_mono {d : Directory} {h1 h2 : Rows 10} {w : Word} {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d h1 w ps as_) (heq : ∀ a ∈ as_, h2.lookup a = h1.lookup a) :
    Packet10 d h2 w ps as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, r0, tl⟩ := hp
      exact ⟨rfl, row, (heq a (.head _)).trans lk, r0, ih tl (fun b hb => heq b (.tail _ hb))⟩

theorem reportPacket10_restrict {d : Directory} {h1 h2 : Rows 10} {loc : LocatorTable} {w : Word}
    {ps : List Point} {as_ : List ℕ} (hp : ReportPacket10 d h1 loc w ps as_)
    (heq : ∀ a ∈ as_, h2.lookup a = h1.lookup a) :
    ReportPacket10 d h2 loc w ps as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, r0, r3, tl⟩ := hp
      exact ⟨rfl, row, (heq a (.head _)).trans lk, r0, r3, ih tl (fun b hb => heq b (.tail _ hb))⟩

theorem reportPacket10_to_packet10 {d : Directory} {h : Rows 10} {loc : LocatorTable} {w : Word}
    {ps : List Point} {as_ : List ℕ} (hp : ReportPacket10 d h loc w ps as_) :
    Packet10 d h w ps as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, r0, _, tl⟩ := hp
      exact ⟨rfl, row, lk, r0, ih tl⟩

/-- Rebuilding `Packet10` after `reverseSpine 1`: if field `0` is preserved on every cell of `cells`
and `cells'` forms a `Spine 1` for `as_.reverse`, then `cells'` is a `Packet10` for `ps.reverse`! -/
theorem packet10_of_reverse {d : Directory} {cells cells' : Rows 10} {w w' : Word}
    {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d cells w ps as_)
    (hsp : Spine 1 cells' w' as_.reverse)
    (hpres : ∀ a row, cells.lookup a = some row →
      ∃ row', cells'.lookup a = some row' ∧ ∀ f : Fin 10, f ≠ 1 → row' f = row f) :
    Packet10 d cells' w' ps.reverse as_.reverse := by
  have hmap : ∀ i (hi : i < as_.length),
      ∃ row, cells.lookup as_[i] = some row ∧ row 0 = .ptr (d.base (ps[i]'(packet10_length hp ▸ hi))) := by
    clear hsp hpres w'
    induction ps generalizing w as_ with
    | nil => intro i hi; cases as_ with | nil => simp at hi | cons _ _ => exact hp.elim
    | cons q qs ih =>
      cases as_ with
      | nil => exact hp.elim
      | cons a rest =>
        obtain ⟨_, row, lk, r0, tl⟩ := hp
        intro i hi
        cases i with
        | zero => exact ⟨row, lk, r0⟩
        | succ j => exact ih tl j (Nat.lt_of_succ_lt_succ hi)
  have hlen : ps.length = as_.length := packet10_length hp
  have aux : ∀ (qs : List Point) (bs : List ℕ) (u : Word) (hle : qs.length = bs.length),
      Spine 1 cells' u bs →
      (∀ j (hj : j < bs.length), ∃ row, cells.lookup bs[j] = some row ∧ row 0 = .ptr (d.base (qs[j]'(hle ▸ hj)))) →
      Packet10 d cells' u qs bs := by
    intro qs bs
    induction qs generalizing bs with
    | nil =>
      intro u hle hsp_ _
      cases bs with
      | nil => exact hsp_
      | cons _ _ => simp at hle
    | cons q qrest ih =>
      intro u hle hsp_ hrow
      cases bs with
      | nil => simp at hle
      | cons b brest =>
        obtain ⟨rfl, row', lk', tail'⟩ := hsp_
        obtain ⟨row, lk, r0⟩ := hrow 0 (Nat.zero_lt_succ _)
        obtain ⟨row'', lk'', hf⟩ := hpres b row lk
        have hrEq : row'' = row' := Option.some.inj (lk''.symm.trans lk')
        subst hrEq
        refine ⟨rfl, row'', lk', (hf 0 (by decide)).trans r0,
          ih brest (row'' 1) (by simpa using hle) tail' (fun j hj => hrow (j + 1) (Nat.succ_lt_succ hj))⟩
  apply aux ps.reverse as_.reverse w' (by simp [hlen]) hsp
  intro j hj
  have hj' : j < as_.length := by simpa using hj
  have hidx : as_.length - 1 - j < as_.length := by omega
  obtain ⟨row, lk, r0⟩ := hmap (as_.length - 1 - j) hidx
  have h1 : as_.reverse[j] = as_[as_.length - 1 - j] := List.getElem_reverse hj
  have h2 : ps.reverse[j]'(by simp [hlen]; exact hj') = ps[as_.length - 1 - j]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [h1, h2]
  exact ⟨row, lk, r0⟩

/-- Bridge directory for `M.replace_runs`: agrees with `dOld` on `I.points` and `dNew` outside! -/
def midDir (I : Inputs) (dOld dNew : Directory) : Directory :=
  ⟨fun q => if q ∈ I.points then dOld.base q else dNew.base q, fun _ => 0, fun _ => none⟩

/-- Updating child `above` maps from `A ++ B` to `A ++ segList ++ B` after `spliceReport_runs`! -/
theorem ab_after_splice {M : PhysMerger} {l r : TNode M} {dir loc phiM ownM}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    {A segList B : List (ℕ × Point)} {abL abL' : ℕ → Option ℕ}
    (hU : (A ++ segList ++ B).map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hOld : ∀ b, abL b = if b ∈ l.addrs then
      ((A ++ B).find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b)).map Prod.fst else none)
    (hNew : ∀ b, abL' b = match segList.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) with
      | some eq_ => if b ∈ l.addrs then some eq_.1 else abL b
      | none => abL b) :
    abL' = fun b => if b ∈ l.addrs then
      ((A ++ segList ++ B).find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b)).map Prod.fst
      else none := by
  let t : TNode M := .fork l r dir loc phiM ownM
  have hndQ : ((A ++ segList ++ B).map Prod.snd).Nodup := by
    rw [hU]; exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  have hpred : ∀ eq_ ∈ A ++ segList ++ B,
      (TNode.forkDir l r).base eq_.2 = t.handleOf eq_.2 := fun eq_ heq =>
    hv.forkDir_eq_handleOf (mem_vertexFinset.mpr (mem_upperChain.mp (hU ▸ List.mem_map_of_mem heq)))
  have hfindEq : ∀ (xs : List (ℕ × Point)) (b : ℕ), (∀ eq_ ∈ xs, (TNode.forkDir l r).base eq_.2 = t.handleOf eq_.2) →
      xs.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) =
      xs.find? (fun eq_ => t.handleOf eq_.2 == b) := by
    intro xs b hEq
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.find?_cons, hEq x (.head _)]
      cases t.handleOf x.2 == b
      · exact ih (fun y hy => hEq y (.tail _ hy))
      · rfl
  have hdisAS : ∀ x ∈ A, ∀ y ∈ segList, t.handleOf x.2 ≠ t.handleOf y.2 := by
    intro x hx y hy eq
    have hxV : x.2 ∈ vertexFinset t.pts := by rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hU ▸ List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hx))))
    have hyV : y.2 ∈ vertexFinset t.pts := by rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hU ▸ List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hy))))
    have hxy := hv.handleOf_injOn (Finset.mem_coe.mpr hxV) (Finset.mem_coe.mpr hyV) eq
    rw [List.map_append, List.map_append, List.nodup_append] at hndQ
    have hnd1 := (List.nodup_append.mp hndQ.1).2.2
    exact hnd1 x.2 (List.mem_map_of_mem hx) y.2 (List.mem_map_of_mem hy) hxy
  funext b
  rw [hNew b]
  by_cases hbl : b ∈ l.addrs
  · simp only [hbl, ↓reduceIte]
    rw [List.find?_append, List.find?_append,
      hfindEq segList b (fun x hx => hpred x (List.mem_append_left _ (List.mem_append_right _ hx)))]
    have hOld' : abL b = ((A ++ B).find? (fun eq_ => t.handleOf eq_.2 == b)).map Prod.fst := by
      rw [hOld b]; simp only [hbl, ↓reduceIte]
      rw [hfindEq (A ++ B) b (fun x hx => hpred x (by
        rcases List.mem_append.mp hx with hA | hB
        · exact List.mem_append_left _ (List.mem_append_left _ hA)
        · exact List.mem_append_right _ hB))]
    cases hs : segList.find? (fun eq_ => t.handleOf eq_.2 == b) with
    | some eq_ =>
      have hmS : eq_ ∈ segList := List.mem_of_find?_eq_some hs
      have hbe : t.handleOf eq_.2 = b := beq_iff_eq.mp (by simpa using List.find?_some hs)
      have hAnone : A.find? (fun x => t.handleOf x.2 == b) = none := by
        apply List.find?_eq_none.mpr; intro x hx
        simp only [beq_iff_eq]
        exact fun eq => hdisAS x hx eq_ hmS (eq.trans hbe.symm)
      change some eq_.1 = (((A.find? (fun x => t.handleOf x.2 == b)).or (some eq_)).or _).map Prod.fst
      simp [hAnone]
    | none =>
      change abL b = (((A.find? (fun x => t.handleOf x.2 == b)).or none).or (B.find? (fun x => t.handleOf x.2 == b))).map Prod.fst
      rw [hOld', List.find?_append]; cases A.find? (fun x => t.handleOf x.2 == b) <;> simp
  · simp only [hbl, ↓reduceIte, hOld b]
    cases segList.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) <;> rfl

theorem ab_after_splice_right {M : PhysMerger} {l r : TNode M} {dir loc phiM ownM}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    {A segList B : List (ℕ × Point)} {abR abR' : ℕ → Option ℕ}
    (hU : (A ++ segList ++ B).map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hOld : ∀ b, abR b = if b ∈ r.addrs then
      ((A ++ B).find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b)).map Prod.fst else none)
    (hNew : ∀ b, abR' b = match segList.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) with
      | some eq_ => if b ∈ r.addrs then some eq_.1 else abR b
      | none => abR b) :
    abR' = fun b => if b ∈ r.addrs then
      ((A ++ segList ++ B).find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b)).map Prod.fst
      else none := by
  let t : TNode M := .fork l r dir loc phiM ownM
  have hndQ : ((A ++ segList ++ B).map Prod.snd).Nodup := by
    rw [hU]; exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  have hpred : ∀ eq_ ∈ A ++ segList ++ B,
      (TNode.forkDir l r).base eq_.2 = t.handleOf eq_.2 := fun eq_ heq =>
    hv.forkDir_eq_handleOf (mem_vertexFinset.mpr (mem_upperChain.mp (hU ▸ List.mem_map_of_mem heq)))
  have hfindEq : ∀ (xs : List (ℕ × Point)) (b : ℕ), (∀ eq_ ∈ xs, (TNode.forkDir l r).base eq_.2 = t.handleOf eq_.2) →
      xs.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) =
      xs.find? (fun eq_ => t.handleOf eq_.2 == b) := by
    intro xs b hEq
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.find?_cons, hEq x (.head _)]
      cases t.handleOf x.2 == b
      · exact ih (fun y hy => hEq y (.tail _ hy))
      · rfl
  have hdisAS : ∀ x ∈ A, ∀ y ∈ segList, t.handleOf x.2 ≠ t.handleOf y.2 := by
    intro x hx y hy eq
    have hxV : x.2 ∈ vertexFinset t.pts := by rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hU ▸ List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hx))))
    have hyV : y.2 ∈ vertexFinset t.pts := by rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hU ▸ List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hy))))
    have hxy := hv.handleOf_injOn (Finset.mem_coe.mpr hxV) (Finset.mem_coe.mpr hyV) eq
    rw [List.map_append, List.map_append, List.nodup_append] at hndQ
    exact (List.nodup_append.mp hndQ.1).2.2 x.2 (List.mem_map_of_mem hx) y.2 (List.mem_map_of_mem hy) hxy
  funext b
  rw [hNew b]
  by_cases hbr : b ∈ r.addrs
  · simp only [hbr, ↓reduceIte]
    rw [List.find?_append, List.find?_append,
      hfindEq segList b (fun x hx => hpred x (List.mem_append_left _ (List.mem_append_right _ hx)))]
    have hOld' : abR b = ((A ++ B).find? (fun eq_ => t.handleOf eq_.2 == b)).map Prod.fst := by
      rw [hOld b]; simp only [hbr, ↓reduceIte]
      rw [hfindEq (A ++ B) b (fun x hx => hpred x (by
        rcases List.mem_append.mp hx with hA | hB
        · exact List.mem_append_left _ (List.mem_append_left _ hA)
        · exact List.mem_append_right _ hB))]
    cases hs : segList.find? (fun eq_ => t.handleOf eq_.2 == b) with
    | some eq_ =>
      have hmS : eq_ ∈ segList := List.mem_of_find?_eq_some hs
      have hbe : t.handleOf eq_.2 = b := beq_iff_eq.mp (by simpa using List.find?_some hs)
      have hAnone : A.find? (fun x => t.handleOf x.2 == b) = none := by
        apply List.find?_eq_none.mpr; intro x hx
        simp only [beq_iff_eq]
        exact fun eq => hdisAS x hx eq_ hmS (eq.trans hbe.symm)
      change some eq_.1 = (((A.find? (fun x => t.handleOf x.2 == b)).or (some eq_)).or _).map Prod.fst
      simp [hAnone]
    | none =>
      change abR b = (((A.find? (fun x => t.handleOf x.2 == b)).or none).or (B.find? (fun x => t.handleOf x.2 == b))).map Prod.fst
      rw [hOld', List.find?_append]; cases A.find? (fun x => t.handleOf x.2 == b) <;> simp
  · simp only [hbr, ↓reduceIte, hOld b]
    cases segList.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) <;> rfl

/-! ### Section 2: The Single Finite Depth-Independent `engine` Routine -/

/-- Mode `0 (ENTER)`: delete `rBase` (at `rLoc`) from subtree `rNode`.
On a leaf (`tag = 0`), unlinks & frees `b[7]`, clears `b[6..8]`, returns `rRet := nil` (`mode = 1`).
On a fork (`tag ≠ 0`), detaches `rLoc`, pushes a `WAIT_FORK (0)` stack frame, and descends into the child. -/
def enterStep (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rRead (rNode M) 0 (rA0 M),
    rConst 0 (rA1 M),
    ifEq (rA0 M) (rA1 M)
      -- Leaf branch
      (seqList (rNil M) [
        rCopy (rNode M) (rA0 M),
        rRead (rBase M) 7 (rA1 M),
        unlinkDllCode M,
        rWrite (rBase M) 6 (rNil M),
        rWrite (rBase M) 7 (rNil M),
        rWrite (rBase M) 8 (rNil M),
        rClear (rRet M),
        rConst 1 (rMode M)
      ])
      -- Fork branch
      (seqList (rNil M) [
        rRead (rLoc M) 5 (rA0 M),
        rRead (rLoc M) 6 (rA1 M),
        rWrite (rLoc M) 6 (rNil M),
        ifEq (rA1 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA1 M) 7 (rNil M)),
        rWrite (rBase M) 8 (rA1 M),
        rConst 0 (rA3 M),
        ifEq (rA0 M) (rA3 M) (rRead (rNode M) 3 (rA2 M)) (rRead (rNode M) 4 (rA2 M)),
        rAlloc (rA3 M),
        rConst 0 (rA4 M),
        rWrite (rA3 M) 0 (rA4 M),
        rWrite (rA3 M) 1 (rStk M),
        rWrite (rA3 M) 2 (rNode M),
        rWrite (rA3 M) 3 (rLoc M),
        rCopy (rA3 M) (rStk M),
        rCopy (rA2 M) (rNode M),
        rCopy (rA1 M) (rLoc M)
      ])
  ]

/-- Mode `1 (RETURN)`: pop top stack frame (or halt with `rMode := 5` if stack empty).
- `kind = 0 (WAIT_FORK)`: pop frame, run `M.replace side`, free `rRet`, unlink `e_u`, splice report, enter `CLEAN (2)`.
- `kind = 1 (WAIT_EXTRACT)`: free `rRet`, pop frame, restore `b[8] := oldTop`, advance cursor, enter `EXTRACT (4)`. -/
def returnStep (M : PhysMerger) : Routine (Regs M) 10 :=
  ifEq (rStk M) (rNil M)
    (rConst 5 (rMode M))
    (seqList (rNil M) [
      rRead (rStk M) 0 (rA0 M),
      rConst 0 (rA1 M),
      ifEq (rA0 M) (rA1 M)
        -- WAIT_FORK (0)
        (seqList (rNil M) [
          rCopy (rStk M) (rA0 M),
          rRead (rA0 M) 1 (rStk M),
          rRead (rA0 M) 2 (rNode M),
          rRead (rA0 M) 3 (rA1 M),
          rRead (rA0 M) 4 (rPend M),
          rRead (rA0 M) 5 (rOut M),
          rFree (rA0 M),
          rRead (rNode M) 5 (pubReg M 9),
          rRead (rA1 M) 3 (pubReg M 0),
          rCopy (rRet M) (pubReg M 1),
          rRead (rA1 M) 5 (rA2 M),
          rConst 0 (rA3 M),
          ifEq (rA2 M) (rA3 M) ((M.replace false).bank 24) ((M.replace true).bank 24),
          freeSpine 1 (rRet M) (rA2 M) (rNil M),
          rCopy (pubReg M 0) (rRet M),
          rCopy (rNode M) (rA0 M),
          unlinkDllCode M,
          rCopy (rRet M) (rA1 M),
          rCopy (rPend M) (rA4 M),
          spliceReportCode M,
          rCopy (rA4 M) (rPend M),
          rConst 2 (rMode M)
        ])
        -- WAIT_EXTRACT (1)
        (seqList (rNil M) [
          freeSpine 1 (rRet M) (rA0 M) (rNil M),
          rCopy (rStk M) (rA0 M),
          rRead (rA0 M) 1 (rStk M),
          rRead (rA0 M) 2 (rNode M),
          rRead (rA0 M) 3 (rA1 M),
          rRead (rA0 M) 4 (rA2 M),
          rRead (rA0 M) 5 (rA3 M),
          rRead (rA0 M) 6 (rRet M),
          rFree (rA0 M),
          rWrite (rA2 M) 8 (rA3 M),
          rRead (rA1 M) 1 (rPend M),
          rConst 4 (rMode M)
        ])
    ])

/-- Mode `2 (CLEAN)`: flush newly visible dead tombstones on `rPend` at fork `rNode`.
- `rPend == nil`: reverse `rOut` into `rRet`, transition to `CHECK (3)` if proper fork else `RETURN (1)`.
- Live head: move cell in-place onto `rOut`.
- Dead head: free cell, detach `e_u = b[8]`, push `WAIT_FORK (0)` frame, recurse `ENTER (0)` into child. -/
def cleanStep (M : PhysMerger) : Routine (Regs M) 10 :=
  ifEq (rPend M) (rNil M)
    (seqList (rNil M) [
      reverseSpine 1 (rOut M) (rRet M) (rA0 M) (rNil M),
      rRead (rNode M) 0 (rA0 M),
      rConst 2 (rA1 M),
      ifEq (rA0 M) (rA1 M) (rConst 3 (rMode M)) (rConst 1 (rMode M))
    ])
    (seqList (rNil M) [
      rCopy (rPend M) (rA0 M),
      rRead (rA0 M) 1 (rPend M),
      rRead (rA0 M) 0 (rA1 M),
      rRead (rA1 M) 3 (rA2 M),
      ifEq (rA2 M) (rNil M)
        -- Live cell
        (seqList (rNil M) [
          rWrite (rA0 M) 1 (rOut M),
          rCopy (rA0 M) (rOut M)
        ])
        -- Dead cell
        (seqList (rNil M) [
          rFree (rA0 M),
          rRead (rA1 M) 8 (rA2 M),
          rRead (rA2 M) 5 (rA3 M),
          rRead (rA2 M) 6 (rA4 M),
          rWrite (rA2 M) 6 (rNil M),
          ifEq (rA4 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA4 M) 7 (rNil M)),
          rWrite (rA1 M) 8 (rA4 M),
          rConst 0 (rA6 M),
          ifEq (rA3 M) (rA6 M) (rRead (rNode M) 3 (rA5 M)) (rRead (rNode M) 4 (rA5 M)),
          rAlloc (rA6 M),
          rConst 0 (rA7 M),
          rWrite (rA6 M) 0 (rA7 M),
          rWrite (rA6 M) 1 (rStk M),
          rWrite (rA6 M) 2 (rNode M),
          rWrite (rA6 M) 3 (rA2 M),
          rWrite (rA6 M) 4 (rPend M),
          rWrite (rA6 M) 5 (rOut M),
          rCopy (rA6 M) (rStk M),
          rCopy (rA5 M) (rNode M),
          rCopy (rA1 M) (rBase M),
          rCopy (rA4 M) (rLoc M),
          rConst 0 (rMode M)
        ])
    ])

/-- Mode `3 (CHECK)`: exact density test `|V(c)| + 3|X| < 2|V(u)|` at proper fork `rNode`. -/
def checkStep (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rRead (rNode M) 1 (rA0 M),
    rRead (rNode M) 3 (rA1 M),
    rRead (rNode M) 4 (rA2 M),
    rRead (rA1 M) 1 (rA3 M),
    rRead (rA2 M) 1 (rA4 M),
    rConst 3 (rA5 M),
    rArith .mul (rA5 M) (rA4 M) (rA4 M),
    rArith .add (rA3 M) (rA4 M) (rA3 M),
    rConst 2 (rA5 M),
    rArith .mul (rA5 M) (rA0 M) (rA0 M),
    ifLt (rA3 M) (rA0 M)
      (seqList (rNil M) [
        rRead (rNode M) 2 (rPend M),
        rConst 4 (rMode M)
      ])
      (rConst 1 (rMode M))
  ]

/-- Mode `4 (EXTRACT)`: walk `u[2]` (`rPend`) moving every `side = 0` vertex out of `c` via `delAt(c)`,
then reclaim old merger, rebuild extractor leaf `X`, run `M.create`, update `u[2]` locators in-place. -/
def extractStep (M : PhysMerger) : Routine (Regs M) 10 :=
  ifEq (rPend M) (rNil M)
    -- Finish extraction
    (seqList (rNil M) [
      rRead (rNode M) 5 (pubReg M 9),
      M.reclaim.bank 24,
      rRead (rNode M) 2 (rA0 M),
      rRead (rNode M) 4 (rA1 M),
      rebuildExtractorLeafCode M,
      rRead (rNode M) 3 (rA0 M),
      rRead (rA0 M) 2 (pubReg M 0),
      rRead (rNode M) 4 (rA1 M),
      rRead (rA1 M) 2 (pubReg M 1),
      M.create.bank 24,
      rWrite (rNode M) 5 (pubReg M 9),
      rRead (rNode M) 2 (rA0 M),
      rCopy (pubReg M 0) (rA1 M),
      lockstepUpdateLocsCode M,
      rConst 1 (rMode M)
    ])
    -- Inspect one entry `cur = rPend`
    (seqList (rNil M) [
      rRead (rPend M) 5 (rA0 M),
      rConst 0 (rA1 M),
      ifEq (rA0 M) (rA1 M)
        -- Move branch (`side == 0`)
        (seqList (rNil M) [
          rRead (rPend M) 0 (rA0 M),
          rRead (rPend M) 6 (rA1 M),
          rRead (rA0 M) 8 (rA2 M),
          rRead (rNode M) 3 (rA3 M),
          rWrite (rPend M) 6 (rNil M),
          ifEq (rA1 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA1 M) 7 (rNil M)),
          rWrite (rA0 M) 8 (rA1 M),
          rAlloc (rA4 M),
          rConst 1 (rA5 M),
          rWrite (rA4 M) 0 (rA5 M),
          rWrite (rA4 M) 1 (rStk M),
          rWrite (rA4 M) 2 (rNode M),
          rWrite (rA4 M) 3 (rPend M),
          rWrite (rA4 M) 4 (rA0 M),
          rWrite (rA4 M) 5 (rA2 M),
          rWrite (rA4 M) 6 (rRet M),
          rCopy (rA4 M) (rStk M),
          rCopy (rA3 M) (rNode M),
          rCopy (rA0 M) (rBase M),
          rCopy (rA1 M) (rLoc M),
          rConst 0 (rMode M)
        ])
        -- Skip branch (`side ≠ 0`)
        (rRead (rPend M) 1 (rPend M))
    ])

/-- Single dispatch step of the Join–Delete state machine. -/
def stepBody (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rConst 0 (rA0 M),
    ifEq (rMode M) (rA0 M) (enterStep M) (seqList (rNil M) [
      rConst 1 (rA0 M),
      ifEq (rMode M) (rA0 M) (returnStep M) (seqList (rNil M) [
        rConst 2 (rA0 M),
        ifEq (rMode M) (rA0 M) (cleanStep M) (seqList (rNil M) [
          rConst 3 (rA0 M),
          ifEq (rMode M) (rA0 M) (checkStep M) (extractStep M)
        ])
      ])
    ])
  ]

/-- THE single finite, depth-independent Join–Delete engine routine. -/
def engine (M : PhysMerger) : Routine (Regs M) 10 :=
  repeatWhileNeq (rMode M) (rDone M) (rNil M) (stepBody M)

/-! ### Mode Dispatch Lemmas (lifting each step into `LoopRunsTo (engine M)`) -/

theorem dispatch_mode0 {M : PhysMerger} {s t : Store (Regs M) 10} {k p : ℕ}
    (hmode : s.reg (rMode M) = .scalar 0) (hdone : s.reg (rDone M) = .scalar 5)
    (hrun : (enterStep M).Runs (s.put (rA0 M) (.scalar 0)) t k p) :
    LoopRunsTo (engine M) s t (k + 15) (max (max s.size p) t.size) := by
  have p0 := rConst_runs s 0 (rA0 M)
  let s1 := s.put (rA0 M) (.scalar 0)
  have heq : s1.reg (rMode M) = s1.reg (rA0 M) := by simp [s1, Store.put, hmode]
  have hb : (stepBody M).Runs s t _ _ := seqList_pair (rNil M) p0 (ifEq_true heq hrun)
  have hne : s.reg (rMode M) ≠ s.reg (rDone M) := by rw [hmode, hdone]; norm_num
  have hstep := whileNeq_step_to (g := rNil M) hne hb
  exact hstep.mono (by omega) (by change max (max s.size (max s.size (max s.size p))) t.size ≤ _; simp [max_assoc])

theorem dispatch_mode1 {M : PhysMerger} {s t : Store (Regs M) 10} {k p : ℕ}
    (hmode : s.reg (rMode M) = .scalar 1) (hdone : s.reg (rDone M) = .scalar 5)
    (hrun : (returnStep M).Runs (s.put (rA0 M) (.scalar 1)) t k p) :
    LoopRunsTo (engine M) s t (k + 15) (max (max s.size p) t.size) := by
  have p0 := rConst_runs s 0 (rA0 M); let s1 := s.put (rA0 M) (.scalar 0)
  have hne0 : s1.reg (rMode M) ≠ s1.reg (rA0 M) := by simp [s1, Store.put, hmode]
  have p1 := rConst_runs s1 1 (rA0 M)
  let s2 := s.put (rA0 M) (.scalar 1)
  have hs2 : s1.put (rA0 M) (.scalar 1) = s2 := by simp [Store.put, s1, s2]
  rw [hs2] at p1
  have heq1 : s2.reg (rMode M) = s2.reg (rA0 M) := by simp [s2, Store.put, hmode]
  have hb : (stepBody M).Runs s t _ _ :=
    seqList_pair (rNil M) p0 (ifEq_false hne0 (seqList_pair (rNil M) p1 (ifEq_true heq1 hrun)))
  have hne : s.reg (rMode M) ≠ s.reg (rDone M) := by rw [hmode, hdone]; norm_num
  have hstep := whileNeq_step_to (g := rNil M) hne hb
  exact hstep.mono (by omega) (by change max (max s.size (max s.size (max s.size (max s.size (max s.size p))))) t.size ≤ _; simp [max_assoc])

theorem dispatch_mode2 {M : PhysMerger} {s t : Store (Regs M) 10} {k p : ℕ}
    (hmode : s.reg (rMode M) = .scalar 2) (hdone : s.reg (rDone M) = .scalar 5)
    (hrun : (cleanStep M).Runs (s.put (rA0 M) (.scalar 2)) t k p) :
    LoopRunsTo (engine M) s t (k + 15) (max (max s.size p) t.size) := by
  have p0 := rConst_runs s 0 (rA0 M); let s1 := s.put (rA0 M) (.scalar 0)
  have hne0 : s1.reg (rMode M) ≠ s1.reg (rA0 M) := by simp [s1, Store.put, hmode]
  have p1 := rConst_runs s1 1 (rA0 M); let s2 := s.put (rA0 M) (.scalar 1)
  have hs2 : s1.put (rA0 M) (.scalar 1) = s2 := by simp [Store.put, s1, s2]
  rw [hs2] at p1
  have hne1 : s2.reg (rMode M) ≠ s2.reg (rA0 M) := by simp [s2, Store.put, hmode]
  have p2 := rConst_runs s2 2 (rA0 M); let s3 := s.put (rA0 M) (.scalar 2)
  have hs3 : s2.put (rA0 M) (.scalar 2) = s3 := by simp [Store.put, s2, s3]
  rw [hs3] at p2
  have heq2 : s3.reg (rMode M) = s3.reg (rA0 M) := by simp [s3, Store.put, hmode]
  have hb : (stepBody M).Runs s t _ _ := seqList_pair (rNil M) p0 (ifEq_false hne0 (seqList_pair (rNil M) p1
    (ifEq_false hne1 (seqList_pair (rNil M) p2 (ifEq_true heq2 hrun)))))
  have hne : s.reg (rMode M) ≠ s.reg (rDone M) := by rw [hmode, hdone]; norm_num
  have hstep := whileNeq_step_to (g := rNil M) hne hb
  exact hstep.mono (by omega) (by change max (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size p))))))) t.size ≤ _; simp [max_assoc])

theorem dispatch_mode3 {M : PhysMerger} {s t : Store (Regs M) 10} {k p : ℕ}
    (hmode : s.reg (rMode M) = .scalar 3) (hdone : s.reg (rDone M) = .scalar 5)
    (hrun : (checkStep M).Runs (s.put (rA0 M) (.scalar 3)) t k p) :
    LoopRunsTo (engine M) s t (k + 15) (max (max s.size p) t.size) := by
  have p0 := rConst_runs s 0 (rA0 M); let s1 := s.put (rA0 M) (.scalar 0)
  have hne0 : s1.reg (rMode M) ≠ s1.reg (rA0 M) := by simp [s1, Store.put, hmode]
  have p1 := rConst_runs s1 1 (rA0 M); let s2 := s.put (rA0 M) (.scalar 1)
  have hs2 : s1.put (rA0 M) (.scalar 1) = s2 := by simp [Store.put, s1, s2]
  rw [hs2] at p1
  have hne1 : s2.reg (rMode M) ≠ s2.reg (rA0 M) := by simp [s2, Store.put, hmode]
  have p2 := rConst_runs s2 2 (rA0 M); let s3 := s.put (rA0 M) (.scalar 2)
  have hs3 : s2.put (rA0 M) (.scalar 2) = s3 := by simp [Store.put, s2, s3]
  rw [hs3] at p2
  have hne2 : s3.reg (rMode M) ≠ s3.reg (rA0 M) := by simp [s3, Store.put, hmode]
  have p3 := rConst_runs s3 3 (rA0 M); let s4 := s.put (rA0 M) (.scalar 3)
  have hs4 : s3.put (rA0 M) (.scalar 3) = s4 := by simp [Store.put, s3, s4]
  rw [hs4] at p3
  have heq3 : s4.reg (rMode M) = s4.reg (rA0 M) := by simp [s4, Store.put, hmode]
  have hb : (stepBody M).Runs s t _ _ := seqList_pair (rNil M) p0 (ifEq_false hne0 (seqList_pair (rNil M) p1
    (ifEq_false hne1 (seqList_pair (rNil M) p2 (ifEq_false hne2 (seqList_pair (rNil M) p3 (ifEq_true heq3 hrun)))))))
  have hne : s.reg (rMode M) ≠ s.reg (rDone M) := by rw [hmode, hdone]; norm_num
  have hstep := whileNeq_step_to (g := rNil M) hne hb
  exact hstep.mono (by omega) (by change max (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size p))))))))) t.size ≤ _; simp [max_assoc])

theorem dispatch_mode4 {M : PhysMerger} {s t : Store (Regs M) 10} {k p : ℕ}
    (hmode : s.reg (rMode M) = .scalar 4) (hdone : s.reg (rDone M) = .scalar 5)
    (hrun : (extractStep M).Runs (s.put (rA0 M) (.scalar 3)) t k p) :
    LoopRunsTo (engine M) s t (k + 15) (max (max s.size p) t.size) := by
  have p0 := rConst_runs s 0 (rA0 M); let s1 := s.put (rA0 M) (.scalar 0)
  have hne0 : s1.reg (rMode M) ≠ s1.reg (rA0 M) := by simp [s1, Store.put, hmode]
  have p1 := rConst_runs s1 1 (rA0 M); let s2 := s.put (rA0 M) (.scalar 1)
  have hs2 : s1.put (rA0 M) (.scalar 1) = s2 := by simp [Store.put, s1, s2]
  rw [hs2] at p1
  have hne1 : s2.reg (rMode M) ≠ s2.reg (rA0 M) := by simp [s2, Store.put, hmode]
  have p2 := rConst_runs s2 2 (rA0 M); let s3 := s.put (rA0 M) (.scalar 2)
  have hs3 : s2.put (rA0 M) (.scalar 2) = s3 := by simp [Store.put, s2, s3]
  rw [hs3] at p2
  have hne2 : s3.reg (rMode M) ≠ s3.reg (rA0 M) := by simp [s3, Store.put, hmode]
  have p3 := rConst_runs s3 3 (rA0 M); let s4 := s.put (rA0 M) (.scalar 3)
  have hs4 : s3.put (rA0 M) (.scalar 3) = s4 := by simp [Store.put, s3, s4]
  rw [hs4] at p3
  have hne3 : s4.reg (rMode M) ≠ s4.reg (rA0 M) := by simp [s4, Store.put, hmode]
  have hb : (stepBody M).Runs s t _ _ := seqList_pair (rNil M) p0 (ifEq_false hne0 (seqList_pair (rNil M) p1
    (ifEq_false hne1 (seqList_pair (rNil M) p2 (ifEq_false hne2 (seqList_pair (rNil M) p3 (ifEq_false hne3 hrun)))))))
  have hne : s.reg (rMode M) ≠ s.reg (rDone M) := by rw [hmode, hdone]; norm_num
  have hstep := whileNeq_step_to (g := rNil M) hne hb
  exact hstep.mono (by omega) (by change max (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size (max s.size p))))))))) t.size ≤ _; simp [max_assoc])

/-! ### Section 3: Verified Single-Step Execution Lemmas -/

/-- Helper: `rMode = 1` with `rStk = nil` transitions to `rMode = 5 (DONE)` in ≤ 20 steps. -/
theorem returnDone_step (M : PhysMerger) {s : Store (Regs M) 10}
    (hmode : s.reg (rMode M) = .scalar 1) (hstk : s.reg (rStk M) = .nil)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ t,
      LoopRunsTo (engine M) s t 20 s.size ∧
      t.heap = s.heap ∧
      t.reg (rMode M) = .scalar 5 ∧
      t.reg (rRet M) = s.reg (rRet M) ∧
      t.reg (rNil M) = .nil ∧
      t.reg (rDone M) = .scalar 5 := by
  let s0 := s.put (rA0 M) (.scalar 1)
  have heq : s0.reg (rStk M) = s0.reg (rNil M) := by simp [s0, Store.put, hstk, hnil]
  have p1 := rConst_runs s0 5 (rMode M)
  have hr : (returnStep M).Runs s0 (s0.put (rMode M) (.scalar 5)) 2 s.size :=
    (ifEq_true heq p1).mono (by omega) (by simp [s0, Store.size, Store.put])
  have hstep := dispatch_mode1 hmode hdone hr
  refine ⟨s0.put (rMode M) (.scalar 5), hstep.mono (by omega) (by simp [s0, Store.size, Store.put]),
    rfl, by simp [Store.put], by simp [s0, Store.put], by simp [s0, Store.put, hnil], by simp [s0, Store.put, hdone]⟩

/-- Helper: Mode `0 (ENTER)` on a leaf node unlinks & frees `b[7]`, clears `b[6..8]`, sets
`rRet := nil`, `rMode := 1 (RETURN)`, and yields exact `TreeRep`, `SubBase`, `BaseDelta`, `TRemoval`. -/
theorem enterLeaf_step (M : PhysMerger) {live : ℕ → Bool} {xs : List Elem} {leafNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th baseRows frame : Rows 10} {b : ℕ} {p : Point}
    (hv : (TNode.leaf (M := M) xs).Valid M)
    (hr : TreeRep M .leaf (.leaf xs) leafNode above topIn leafMap headOpt th)
    (hsb : SubBase live (.leaf (M := M) xs) above topIn leafMap baseRows)
    (hpMem : p ∈ UpperChain (TNode.leaf (M := M) xs).pts)
    (hbEq : b = (TNode.leaf (M := M) xs).handleOf p)
    (habNone : above b = none)
    (hdisTB : th.Disjoint baseRows) (hdisTF : th.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 0) (hnode : s.reg (rNode M) = .ptr leafNode)
    (hbase : s.reg (rBase M) = .ptr b) (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ (t : Store (Regs M) 10) (xs' : List Elem) (th' baseRows' : Rows 10)
        (leafMap' : ℕ → Option (ℕ × ℕ)) (headOpt' : Option ℕ),
      LoopRunsTo (engine M) s t 65 s.size ∧
      t.heap = th' ∪ baseRows' ∪ frame ∧
      th'.keys ⊆ th.keys ∧ baseRows'.keys = baseRows.keys ∧
      th'.Disjoint baseRows' ∧ th'.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      (TNode.leaf (M := M) xs').Valid M ∧
      TNode.Fits .leaf true (.leaf (M := M) xs') ∧
      TreeClean live (.leaf (M := M) xs') ∧
      TNode.TRemoval live (.leaf (M := M) xs) (.leaf (M := M) xs') p ∧
      newlyVisible (TNode.leaf (M := M) xs).pts (TNode.leaf (M := M) xs').pts = [] ∧
      TreeRep M .leaf (.leaf xs') leafNode above (fun _ => none) leafMap' headOpt' th' ∧
      SubBase live (.leaf (M := M) xs') above (fun _ => none) leafMap' baseRows' ∧
      BaseDelta (.leaf (M := M) xs) (.leaf (M := M) xs') above baseRows baseRows' ∧
      (TNode.leaf (M := M) xs').totalCredit live + 6 ≤ (TNode.leaf (M := M) xs).totalCredit live ∧
      t.reg (rMode M) = .scalar 1 ∧ t.reg (rStk M) = s.reg (rStk M) ∧
      t.reg (rRet M) = .nil ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  cases hr with
  | @leaf _ cells _ _ _ cellRows hMatch hDll hNotIn hAbove =>
    have hbpMem : (b, p) ∈ xs := List.mem_toFinset.mp (hbEq ▸ TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hpMem)))
    have hbpCells : (b, p) ∈ cells.map Prod.snd := hMatch.symm ▸ hbpMem
    obtain ⟨⟨lc, e_⟩, hlcMem, rfl⟩ := List.mem_map.mp hbpCells
    obtain ⟨A, B, hCellsEq⟩ := List.append_of_mem hlcMem
    let xs' := (A ++ B).map Prod.snd
    have hxsEq : xs = A.map Prod.snd ++ (b, p) :: B.map Prod.snd := by
      rw [← hMatch, hCellsEq, List.map_append, List.map_cons]
    have hndB : (xs.map Prod.fst).Nodup := hv.2
    have hfind : cells.find? (fun ce => ce.2.1 == b) = some (lc, (b, p)) := by
      rw [hCellsEq, List.find?_append]
      have hAnone : A.find? (fun ce => ce.2.1 == b) = none := by
        apply List.find?_eq_none.mpr; intro ce hce
        simp only [beq_iff_eq]
        intro eq
        rw [hxsEq, List.map_append, List.map_cons, List.nodup_append] at hndB
        exact hndB.2.2 b (List.mem_map.mpr ⟨ce.2, List.mem_map_of_mem hce, eq⟩) b (.head _) rfl
      simp [hAnone]
    obtain ⟨bRow, hlkB, hb0, hb1, hb3, hb6, hb7, hb8⟩ := hsb (b, p) (List.mem_toFinset.mpr hbpMem)
    simp only [hfind, Option.map_some] at hb6 hb7
    have hbInB : b ∈ baseRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkB)
    have hbNotF : b ∉ frame := fun m => hdisBF b hbInB m
    -- Execute `enterStep` (leaf branch) from `s0 = s.put (rA0 M) (.scalar 0)`
    let s0 := s.put (rA0 M) (.scalar 0)
    have hlkL : s0.heap.lookup leafNode = some (leafNodeRow xs.length headOpt) := by
      change s.heap.lookup leafNode = _; rw [hheap]
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    have p1 := rRead_runs s0 (rNode M) 0 (rA0 M) (by simp [s0, Store.put, hnode]) hlkL
    let s1 := s0.put (rA0 M) (.scalar 0)
    have hp1 : s0.put (rA0 M) (leafNodeRow xs.length headOpt 0) = s1 := rfl
    rw [hp1] at p1
    have p2 := rConst_runs s1 0 (rA1 M); let s2 := s1.put (rA1 M) (.scalar 0)
    have heqTag : s2.reg (rA0 M) = s2.reg (rA1 M) := by simp [s2, s1, Store.put]
    -- Leaf branch
    have q1 := rCopy_runs s2 (rNode M) (rA0 M); let s3 := s2.put (rA0 M) (.ptr leafNode)
    have hq1 : s2.put (rA0 M) (s2.reg (rNode M)) = s3 := by simp [s3, s2, s1, s0, Store.put, hnode]
    rw [hq1] at q1
    have hbNotT : b ∉ cellRows.insert leafNode (leafNodeRow xs.length headOpt) := fun m => hdisTB b m hbInB
    have hlkBS3 : s3.heap.lookup b = some bRow := by
      change s.heap.lookup b = _; rw [hheap]
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotT, hlkB]
    have q2 := rRead_runs s3 (rBase M) 7 (rA1 M) (by simp [s3, s2, s1, s0, Store.put, hbase]) hlkBS3
    let s4 := s3.put (rA1 M) (.ptr lc)
    have hq2 : s3.put (rA1 M) (bRow 7) = s4 := by simp [s4, hb7, optPtr]
    rw [hq2] at q2
    have hlenEq : xs.length = (A ++ (lc, (b, p)) :: B).length := by rw [← hMatch, hCellsEq, List.length_map]
    have hdisT_BF : (cellRows.insert leafNode (leafNodeRow xs.length headOpt)).Disjoint (baseRows ∪ frame) :=
      rows_disjoint_union_right.mpr ⟨hdisTB, hdisTF⟩
    have hh4 : s4.heap = cellRows.insert leafNode (leafNodeRow xs.length headOpt) ∪ (baseRows ∪ frame) := by
      change s.heap = _; rw [hheap, rows_union_assoc]
    obtain ⟨s5, cellRows', q3, hs5Heap, hdisT'BF, hleafNot', hDll', _, _, _, hpres5⟩ :=
      unlinkDll_runs M (mkRowFn := fun (e : Elem) n p_ => leafCellRow e.1 n p_)
        (fun e n n' p_ => by funext k; fin_cases k <;> simp [leafCellRow, mkRow])
        (fun e n p_ p' => by funext k; fin_cases k <;> simp [leafCellRow, mkRow])
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (hCellsEq ▸ hDll) hNotIn (by simp [leafNodeRow, mkRow, hlenEq]) (by simp [leafNodeRow, mkRow])
        hdisT_BF hh4 (by simp [s4, s3, Store.put]) (by simp [s4, Store.put])
        (by simp [s4, s3, s2, s1, s0, Store.put, hnil])
    let headOpt' := (A ++ B).head?.map Prod.fst
    have hnodeRow' : Function.update (Function.update (leafNodeRow xs.length headOpt) 2 (optPtr headOpt')) 1 (.scalar ((A ++ B).length : ℝ)) =
        leafNodeRow xs'.length headOpt' := by
      have hlen' : (A ++ B).length = xs'.length := by simp [xs']
      rw [hlen']; funext k; fin_cases k <;> simp [leafNodeRow, mkRow]
    let th' := cellRows'.insert leafNode (leafNodeRow xs'.length headOpt')
    rw [hnodeRow'] at hs5Heap hdisT'BF
    have hsz5 : s5.size ≤ s.size := q3.output_size
    -- Clear b[6..8]
    have hdisT'B : th'.Disjoint baseRows := fun k hk hb => hdisT'BF k hk (Finmap.mem_union.mpr (.inl hb))
    have hdisT'F : th'.Disjoint frame := fun k hk hf => hdisT'BF k hk (Finmap.mem_union.mpr (.inr hf))
    have hbNotT' : b ∉ th' := fun m => hdisT'B b m hbInB
    have hlkB5 : s5.heap.lookup b = some bRow := by
      rw [hs5Heap, Finmap.lookup_union_right hbNotT', Finmap.lookup_union_left hbInB, hlkB]
    have hs5Base : s5.reg (rBase M) = .ptr b := by
      have := hpres5 ⟨3, by decide⟩; dsimp only at this
      change s5.reg (cReg M ⟨3, by omega⟩) = _; rw [this]; simp [s4, s3, s2, s1, s0, Store.put, hbase]
    have hs5Nil : s5.reg (rNil M) = .nil := by
      have := hpres5 ⟨8, by decide⟩; dsimp only at this
      change s5.reg (cReg M ⟨8, by omega⟩) = _; rw [this]; simp [s4, s3, s2, s1, s0, Store.put, hnil]
    have q4 := rWrite_runs s5 (rBase M) 6 (rNil M) hs5Base hlkB5
    let br1 := Function.update bRow 6 .nil
    let br2 := Function.update br1 7 .nil
    let br3 := Function.update br2 8 .nil
    have hq4h : s5.heap.insert b (Function.update bRow 6 (s5.reg (rNil M))) = th' ∪ baseRows.insert b br1 ∪ frame := by
      rw [hs5Nil, hs5Heap, ← rows_union_assoc, rows_insert_union hbNotF, rows_insert_union_right hbNotT']
    rw [hq4h] at q4
    let s6 : Store (Regs M) 10 := ⟨s5.reg, th' ∪ baseRows.insert b br1 ∪ frame⟩
    have hsz6 : s6.size ≤ s.size := by
      have : s6.heap.keys.card = s5.heap.keys.card := by simp only [s6]; rw [← hq4h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB5)
      exact this.trans_le hsz5
    have hlkB6 : s6.heap.lookup b = some br1 := by
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_right hbNotT', Finmap.lookup_insert]
    have q5 := rWrite_runs s6 (rBase M) 7 (rNil M) hs5Base hlkB6
    have hq5h : s6.heap.insert b (Function.update br1 7 (s6.reg (rNil M))) = th' ∪ baseRows.insert b br2 ∪ frame := by
      change (th' ∪ baseRows.insert b br1 ∪ frame).insert b _ = _
      rw [show s6.reg (rNil M) = .nil from hs5Nil, rows_insert_union hbNotF, rows_insert_union_right hbNotT', rows_insert_insert]
    rw [hq5h] at q5
    let s7 : Store (Regs M) 10 := ⟨s5.reg, th' ∪ baseRows.insert b br2 ∪ frame⟩
    have hsz7 : s7.size ≤ s.size := by
      have : s7.heap.keys.card = s6.heap.keys.card := by simp only [s7]; rw [← hq5h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB6)
      exact this.trans_le hsz6
    have hlkB7 : s7.heap.lookup b = some br2 := by
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_right hbNotT', Finmap.lookup_insert]
    have q6 := rWrite_runs s7 (rBase M) 8 (rNil M) hs5Base hlkB7
    let baseRows' := baseRows.insert b br3
    have hq6h : s7.heap.insert b (Function.update br2 8 (s7.reg (rNil M))) = th' ∪ baseRows' ∪ frame := by
      change (th' ∪ baseRows.insert b br2 ∪ frame).insert b _ = _
      rw [show s7.reg (rNil M) = .nil from hs5Nil, rows_insert_union hbNotF, rows_insert_union_right hbNotT', rows_insert_insert]
    rw [hq6h] at q6
    let s8 : Store (Regs M) 10 := ⟨s5.reg, th' ∪ baseRows' ∪ frame⟩
    have hsz8 : s8.size ≤ s.size := by
      have : s8.heap.keys.card = s7.heap.keys.card := by simp only [s8]; rw [← hq6h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB7)
      exact this.trans_le hsz7
    have q7 := rClear_runs s8 (rRet M); let s9 := s8.put (rRet M) .nil
    have q8 := rConst_runs s9 1 (rMode M); let t := s9.put (rMode M) (.scalar 1)
    have hleafBody : (seqList (rNil M) [rCopy (rNode M) (rA0 M), rRead (rBase M) 7 (rA1 M),
        unlinkDllCode M, rWrite (rBase M) 6 (rNil M), rWrite (rBase M) 7 (rNil M),
        rWrite (rBase M) 8 (rNil M), rClear (rRet M), rConst 1 (rMode M)]).Runs s2 t 42 s.size := by
      have c : _ :=
        seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (q2.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (q3.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (q4.mono le_rfl hsz5)
        (seqList_cons_le (rNil M) (q5.mono le_rfl hsz6)
        (seqList_cons_le (rNil M) (q6.mono le_rfl hsz7)
        (seqList_pair_le (rNil M) (q7.mono le_rfl hsz8) (q8.mono le_rfl (by change s8.size ≤ _; exact hsz8))))))))
      exact c.mono (by omega) le_rfl
    have henter : (enterStep M).Runs s0 t 48 s.size := by
      have c : (enterStep M).Runs s0 t _ s.size :=
        seqList_cons_le (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_pair_le (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
        ((ifEq_true heqTag hleafBody).mono le_rfl (by change max s.size s.size ≤ _; simp)))
      exact c.mono (by omega) le_rfl
    have hstep := dispatch_mode0 hmode hdone henter
    -- Mathematical postconditions for leaf deletion
    have hxsB : xs.map Prod.fst = A.map (fun x => x.2.1) ++ b :: B.map (fun x => x.2.1) := by
      simp [hxsEq, List.map_append, List.map_cons, List.map_map]; rfl
    have hxs'B : xs'.map Prod.fst = A.map (fun x => x.2.1) ++ B.map (fun x => x.2.1) := by
      simp [xs', List.map_append, List.map_map]; rfl
    have hxsP : xs.map Prod.snd = A.map (fun x => x.2.2) ++ p :: B.map (fun x => x.2.2) := by
      simp [hxsEq, List.map_append, List.map_cons, List.map_map]; rfl
    have hxs'P : xs'.map Prod.snd = A.map (fun x => x.2.2) ++ B.map (fun x => x.2.2) := by
      simp [xs', List.map_append, List.map_map]; rfl
    have hndPts : (xs.map Prod.snd).Nodup := by
      rw [hv.1]; exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
    have hpNotAB : p ∉ xs'.map Prod.snd := by
      rw [hxsP, List.nodup_append] at hndPts
      rw [hxs'P, List.mem_append]
      rintro (hA | hB)
      · exact hndPts.2.2 p hA p (.head _) rfl
      · exact (List.nodup_cons.mp hndPts.2.1).1 hB
    have hndB' : (xs'.map Prod.fst).Nodup := by
      rw [hxsB, List.nodup_append] at hndB
      rw [hxs'B, List.nodup_append]
      exact ⟨hndB.1, (List.nodup_cons.mp hndB.2.1).2, fun x hx y hy => hndB.2.2 x hx y (.tail _ hy)⟩
    have hsubPts : (xs'.map Prod.snd).toFinset ⊆ (xs.map Prod.snd).toFinset := by
      intro q hq; rw [List.mem_toFinset] at hq ⊢; rw [hxsP, List.mem_append]; rw [hxs'P, List.mem_append] at hq
      exact hq.imp id (List.Mem.tail _)
    have hptsEq : (xs'.map Prod.snd).toFinset = (xs.map Prod.snd).toFinset.erase p := by
      ext q; simp only [Finset.mem_erase, List.mem_toFinset]
      constructor
      · intro hq; exact ⟨fun eq => hpNotAB (eq ▸ hq), List.mem_toFinset.mp (hsubPts (List.mem_toFinset.mpr hq))⟩
      · rintro ⟨hne, hq⟩
        rw [hxsP, List.mem_append, List.mem_cons] at hq
        rw [hxs'P, List.mem_append]
        rcases hq with hA | rfl | hB
        · exact .inl hA
        · exact (hne rfl).elim
        · exact .inr hB
    have hnv : newlyVisible (TNode.leaf (M := M) xs).pts (TNode.leaf (M := M) xs').pts = [] := by
      apply List.filter_eq_nil_iff.mpr; intro q hq
      have hq1 : q ∈ (TNode.leaf (M := M) xs').pts := upperVertices_subset _ (mem_upperChain.mp hq)
      have hq2 : q ∈ UpperChain (TNode.leaf (M := M) xs).pts := by
        rw [TNode.pts_leaf, ← hv.1]; exact List.mem_toFinset.mp (hsubPts (by simpa [TNode.pts_leaf] using hq1))
      intro hd; exact (of_decide_eq_true hd) hq2
    have hchain' : xs'.map Prod.snd = UpperChain (xs'.map Prod.snd).toFinset := by
      have hU : A.map (fun x => x.2.2) ++ p :: B.map (fun x => x.2.2) = UpperChain (xs.map Prod.snd).toFinset :=
        hxsP ▸ hv.1
      have hsp := chain_splice (S := (xs.map Prod.snd).toFinset) (T := (xs'.map Prod.snd).toFinset)
        (A := A.map (fun x => x.2.2)) (B := B.map (fun x => x.2.2))
        (by simpa [List.mem_toFinset] using hpNotAB) (upperClosure_mono hsubPts)
        (fun q hq hne => by
          rw [hptsEq]; exact Finset.mem_erase.mpr ⟨hne, upperVertices_subset _ (mem_vertexFinset.mp hq)⟩)
        hU.symm
      have hfilt : List.filter (fun a => decide (a ∉ UpperChain (xs.map Prod.snd).toFinset))
          (UpperChain (xs'.map Prod.snd).toFinset) = [] := by
        simpa [newlyVisible, TNode.pts_leaf] using hnv
      dsimp only at hsp
      rw [hfilt, List.append_nil] at hsp
      exact hxs'P.trans hsp.symm
    have hv' : (TNode.leaf (M := M) xs').Valid M := ⟨hchain', hndB'⟩
    have hrem : TNode.TRemoval live (.leaf (M := M) xs) (.leaf (M := M) xs') p := by
      refine ⟨fun e he => ?_, by simpa [TNode.pts_leaf, List.mem_toFinset] using hpNotAB, fun e he hne _ => ?_⟩
      · simp only [TNode.elems, List.mem_toFinset] at he ⊢
        rw [hxsEq, List.mem_append]; simp only [xs', List.map_append, List.mem_append] at he
        exact he.imp id (List.Mem.tail _)
      · simp only [TNode.elems, List.mem_toFinset] at he ⊢
        rw [hxsEq, List.mem_append, List.mem_cons] at he
        simp only [xs', List.map_append, List.mem_append]
        rcases he with hA | rfl | hB
        · exact .inl hA
        · exact (hne rfl).elim
        · exact .inr hB
    have hkeysB' : baseRows'.keys = baseRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
    have hthSub : th'.keys ⊆ (cellRows.insert leafNode (leafNodeRow xs.length headOpt)).keys := by
      intro k hk
      rw [keys_insert_eq] at hk ⊢
      rcases Finset.mem_insert.mp hk with rfl | hkc
      · exact Finset.mem_insert_self ..
      · apply Finset.mem_insert_of_mem
        rw [hDll'.keys_eq.1, List.mem_toFinset, List.map_append, List.mem_append] at hkc
        rw [hDll.keys_eq.1, hCellsEq, List.mem_toFinset, List.map_append, List.map_cons, List.mem_append]
        exact hkc.imp id (List.Mem.tail _)
    have hAb' : ∀ b', above b' ≠ none → ∃ q ∈ vertexFinset (TNode.leaf (M := M) xs').pts,
        (TNode.leaf (M := M) xs').handleOf q = b' := by
      intro b' hb'
      obtain ⟨q, hqV, hqEq⟩ := hAbove b' hb'
      have hneB : b' ≠ b := fun eq => hb' (eq ▸ habNone)
      have hneP : q ≠ p := fun eq => hneB (hqEq.symm.trans (eq ▸ hbEq.symm))
      have hm := TNode.handleOf_mem (t := TNode.leaf (M := M) xs) (upperVertices_subset _ (mem_vertexFinset.mp hqV))
      have hm' := hrem.preserve _ hm hneP (.inr hqV)
      have hqV' : q ∈ vertexFinset (TNode.leaf (M := M) xs').pts :=
        visible_in_child hrem.pts_subset (mem_image.mpr ⟨_, hm', rfl⟩) hqV
      exact ⟨q, hqV', (hv'.handleOf_eq hqV' (hqEq ▸ hm')).symm⟩
    have htr' : TreeRep M .leaf (.leaf xs') leafNode above (fun _ => none)
        (fun b' => ((A ++ B).find? (fun ce => ce.2.1 == b')).map (fun ce => (leafNode, ce.1))) headOpt' th' :=
      TreeRep.leaf xs' (A ++ B) leafNode above headOpt' cellRows' rfl hDll' hleafNot' hAb'
    have hsb' : SubBase live (.leaf (M := M) xs') above (fun _ => none)
        (fun b' => ((A ++ B).find? (fun ce => ce.2.1 == b')).map (fun ce => (leafNode, ce.1))) baseRows' := by
      intro e he
      have heXs : e ∈ xs := List.mem_toFinset.mp (hrem.subset he)
      have hneB : e.1 ≠ b := fun eq => by
        have h1 : e ∈ xs' := List.mem_toFinset.mp he
        rw [hxsEq, List.map_append, List.map_cons, List.nodup_append] at hndB
        simp only [xs', List.map_append, List.mem_append] at h1
        rcases h1 with hA | hB
        · exact hndB.2.2 e.1 (List.mem_map.mpr ⟨e, hA, rfl⟩) b (.head _) eq
        · exact (List.nodup_cons.mp hndB.2.1).1 (eq ▸ List.mem_map.mpr ⟨e, hB, rfl⟩)
      obtain ⟨row, lk, r0, r1, r3, r6, r7, r8⟩ := hsb e (List.mem_toFinset.mpr heXs)
      have hfindEq : ((A ++ B).find? (fun ce => ce.2.1 == e.1)) = (cells.find? (fun ce => ce.2.1 == e.1)) := by
        rw [hCellsEq, List.find?_append, List.find?_append, List.find?_cons]
        have hbf : (b == e.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hneB)
        simp [hbf]
      exact ⟨row, by rw [Finmap.lookup_insert_of_ne _ hneB, lk], r0, r1, r3,
        by dsimp only at r6 ⊢; rwa [hfindEq], by dsimp only at r7 ⊢; rwa [hfindEq], r8⟩
    have hbd : BaseDelta (.leaf (M := M) xs) (.leaf (M := M) xs') above baseRows baseRows' := by
      refine ⟨hkeysB', fun k hk => ?_, fun k r1 r2 lk1 lk2 => ?_, fun k hk1 hk2 => ?_⟩
      · have hne : k ≠ b := fun eq => hk (eq ▸ mem_image_of_mem Prod.fst (List.mem_toFinset.mpr hbpMem))
        exact Finmap.lookup_insert_of_ne _ hne
      · by_cases eq : k = b
        · subst eq
          have h1 : r1 = bRow := Option.some.inj (lk1.symm.trans hlkB)
          have h2 : r2 = br3 := Option.some.inj (lk2.symm.trans (Finmap.lookup_insert _))
          subst h1 h2; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => (h habNone).elim⟩
        · rw [Finmap.lookup_insert_of_ne _ eq] at lk2
          obtain rfl := Option.some.inj (lk1.symm.trans lk2)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · have hkb : k = b := by
          obtain ⟨e, he, rfl⟩ := mem_image.mp hk1
          by_contra hne
          have hneP : e.2 ≠ p := fun eq => by
            have he' : (e.1, p) ∈ (TNode.leaf (M := M) xs).elems := by rwa [← eq]
            have := hv.visible_unique (mem_vertexFinset.mpr (mem_upperChain.mp hpMem)) he' (List.mem_toFinset.mpr hbpMem)
            exact hne this
          exact hk2 (mem_image_of_mem Prod.fst (hrem.preserve e he hneP (.inr (mem_vertexFinset.mpr (mem_upperChain.mp (by rw [TNode.pts_leaf, ← hv.1]; exact List.mem_map_of_mem (List.mem_toFinset.mp he)))))))
        subst hkb; exact ⟨br3, Finmap.lookup_insert _, rfl, rfl, rfl⟩
    have hcred : (TNode.leaf (M := M) xs').totalCredit live + 6 ≤ (TNode.leaf (M := M) xs).totalCredit live := by
      have h1 := TNode.leaf_credit_value live hv
      have h2 := TNode.leaf_credit_value live hv'
      have hlen1 : xs.length = xs'.length + 1 := by simp [xs', hxsEq, List.length_append, List.length_cons]; omega
      have hdead : (xs'.filter (fun e => !live e.1)).length ≤ (xs.filter (fun e => !live e.1)).length := by
        have hsubF : xs' = A.map Prod.snd ++ B.map Prod.snd := by simp [xs', List.map_append]
        rw [hsubF, hxsEq, List.filter_append, List.filter_append, List.filter_cons, List.length_append, List.length_append]
        split_ifs <;> simp
      simp only [TNode.totalCredit, TNode.internalCredit, mul_zero, add_zero, h1, h2]
      omega
    have htStk : t.reg (rStk M) = s.reg (rStk M) := by
      have := hpres5 ⟨1, by decide⟩; dsimp only at this
      simp only [t, s9, s8, Store.put, Function.update_of_ne (by simp : rStk M ≠ rMode M),
        Function.update_of_ne (by simp : rStk M ≠ rRet M)]
      change s5.reg (cReg M ⟨1, by omega⟩) = _; rw [this]; simp [s4, s3, s2, s1, s0, Store.put]
    have htNil : t.reg (rNil M) = .nil := by
      simp only [t, s9, s8, Store.put, Function.update_of_ne (by simp : rNil M ≠ rMode M),
        Function.update_of_ne (by simp : rNil M ≠ rRet M)]; exact hs5Nil
    have htDone : t.reg (rDone M) = .scalar 5 := by
      have := hpres5 ⟨9, by decide⟩; dsimp only at this
      simp only [t, s9, s8, Store.put, Function.update_of_ne (by simp : rDone M ≠ rMode M),
        Function.update_of_ne (by simp : rDone M ≠ rRet M)]
      change s5.reg (cReg M ⟨9, by omega⟩) = _; rw [this]; simp [s4, s3, s2, s1, s0, Store.put, hdone]
    exact ⟨t, xs', th', baseRows', _, headOpt',
      hstep.mono (by omega) (by change max (max s.size s.size) s8.size ≤ s.size; omega),
      rfl, hthSub, hkeysB', by rw [rows_disjoint_iff_keys, hkeysB', ← rows_disjoint_iff_keys]; exact hdisT'B,
      hdisT'F, by rw [rows_disjoint_iff_keys, hkeysB', ← rows_disjoint_iff_keys]; exact hdisBF,
      hv', trivial, trivial, hrem, hnv, htr', hsb', hbd, hcred,
      by simp [t, Store.put], htStk, by simp [t, s9, Store.put], htNil, htDone⟩

/-- `WAIT_FORK` stack frame row (`kind = 0`). -/
def waitForkRow (parentStk : Word) (uNode eU : ℕ) (savedPend savedOut : Word) : Fin 10 → Word :=
  mkRow (.scalar 0) parentStk (.ptr uNode) (.ptr eU) savedPend savedOut .nil .nil .nil .nil

/-- `WAIT_EXTRACT` stack frame row (`kind = 1`). -/
def waitExtractRow (parentStk : Word) (uNode cur b : ℕ) (oldTop savedRet : Word) : Fin 10 → Word :=
  mkRow (.scalar 1) parentStk (.ptr uNode) (.ptr cur) (.ptr b) oldTop savedRet .nil .nil .nil

/-- Mode `0 (ENTER)` on a fork node: detaches `e_u` from the child, clears `below[7]`, sets
`b[8] := below`, allocates a `WAIT_FORK` frame `fr`, and descends into child `cNode` (`rMode = 0`). -/
theorem enterFork_step (M : PhysMerger) {isProper : Bool} {fl fr : Form} {l r : TNode M}
    {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode leftNode rightNode eU b : ℕ} {above topL topR : ℕ → Option ℕ}
    {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR headOpt : Option ℕ}
    {lh rh entryRows baseRows frame : Rows 10} {entries : List (ℕ × Point)} {p : Point}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hDll : DLL (fun q n p_ =>
      let b_ := (TNode.fork l r dir loc phiM ownM).handleOf q
      let sd := decide (q ∈ vertexFinset r.pts)
      let bel := if sd then topR b_ else topL b_
      locEntryRow b_ n p_ (loc.locate q) forkNode sd bel (above b_)) entryRows none headOpt entries)
    (hL : TreeRep M fl l leftNode (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) topL leafL headL lh)
    (hR : TreeRep M fr r rightNode (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) topR leafR headR rh)
    (heMem : (eU, p) ∈ entries) (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf p)
    (hBaseB : ∃ bRow, baseRows.lookup b = some bRow)
    (hDisLR : lh.Disjoint rh) (hDisML : ownM.Disjoint lh) (hDisMR : ownM.Disjoint rh)
    (hDisEL : entryRows.Disjoint lh) (hDisER : entryRows.Disjoint rh)
    (hNotIn : forkNode ∉ entryRows ∪ ownM ∪ lh ∪ rh)
    {th : Rows 10} (hthEq : th = (entryRows ∪ ownM ∪ lh ∪ rh).insert forkNode (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir))
    (hdisTB : th.Disjoint baseRows) (hdisTF : th.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 0) (hnode : s.reg (rNode M) = .ptr forkNode)
    (hbase : s.reg (rBase M) = .ptr b) (hloc : s.reg (rLoc M) = .ptr eU)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    let side := decide (p ∈ vertexFinset r.pts)
    let below := if side then topR b else topL b
    let cNode := if side then rightNode else leftNode
    ∃ (t : Store (Regs M) 10) (frAddr : ℕ) (entryRows1 lh1 rh1 baseRows1 : Rows 10),
      LoopRunsTo (engine M) s t 60 (s.size + 1) ∧
      frAddr ∉ s.heap.keys ∧
      let th1 := (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode
        (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir)
      t.heap = th1 ∪ baseRows1 ∪ frame.insert frAddr (waitForkRow (s.reg (rStk M)) forkNode eU .nil .nil) ∧
      entryRows1.keys = entryRows.keys ∧ lh1.keys = lh.keys ∧ rh1.keys = rh.keys ∧ baseRows1.keys = baseRows.keys ∧
      (∀ k, k ≠ eU → entryRows1.lookup k = entryRows.lookup k) ∧
      (∀ row, entryRows.lookup eU = some row → entryRows1.lookup eU = some (Function.update row 6 .nil)) ∧
      (if side = false then
        lh1 = updField lh (topL b) 7 .nil ∧ rh1 = rh ∧
        TreeRep M fl l leftNode (Function.update (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topL leafL headL lh1
      else
        lh1 = lh ∧ rh1 = updField rh (topR b) 7 .nil ∧
        TreeRep M fr r rightNode (Function.update (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topR leafR headR rh1) ∧
      (∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k) ∧
      (∀ bRow, baseRows.lookup b = some bRow → baseRows1.lookup b = some (Function.update bRow 8 (optPtr below))) ∧
      t.reg (rMode M) = .scalar 0 ∧ t.reg (rStk M) = .ptr frAddr ∧
      t.reg (rNode M) = .ptr cNode ∧ t.reg (rBase M) = .ptr b ∧
      t.reg (rLoc M) = optPtr below ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let t0 : TNode M := .fork l r dir loc phiM ownM
  let fRow := forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir
  let side := decide (p ∈ vertexFinset r.pts)
  let below := if side then topR b else topL b
  let cNode := if side then rightNode else leftNode
  have ⟨hvL, hvR, hdisA, hdisV, _⟩ := hv
  have hpU : p ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem heMem
  have hpV : p ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hpU)
  have heInE : eU ∈ entryRows := Finmap.mem_keys.mp (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem heMem))
  obtain ⟨eRow, hlkE⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heInE)
  obtain ⟨q2, cN, cP, hmem2, heRowEq, _, _⟩ := hDll.lookup_mem hlkE
  have hq2Eq : q2 = p := by
    obtain ⟨_, hndE, _, _⟩ := DLL_iff.mp hDll
    obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem heMem
    obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hmem2
    have hinj := List.nodup_iff_injective_getElem.mp hndE
    have hfin : (⟨i1, by simpa using hi1⟩ : Fin (entries.map Prod.fst).length) = ⟨i2, by simpa using hi2⟩ :=
      hinj (by simp [h1, h2])
    have := congrArg Fin.val hfin; dsimp at this; subst this
    exact (Prod.mk.inj (h2.symm.trans h1)).2
  subst q2
  have heNeF : eU ≠ forkNode := fun eq => hNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE))))))
  have hlkF : s.heap.lookup forkNode = some fRow := by
    rw [hheap, hthEq, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have hlkES : s.heap.lookup eU = some eRow := by
    rw [hheap, hthEq,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))))))))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))))))),
      Finmap.lookup_insert_of_ne _ heNeF,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heInE)), Finmap.lookup_union_left heInE, hlkE]
  obtain ⟨bRow, hlkB⟩ := hBaseB
  have hbInB : b ∈ baseRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkB)
  have hbNotT : b ∉ th := fun m => hdisTB b m hbInB
  have hbNotF : b ∉ frame := fun m => hdisBF b hbInB m
  -- Steps 0..2: tag check (`tag ≠ 0`)
  let s0 := s.put (rA0 M) (.scalar 0)
  have p1 := rRead_runs s0 (rNode M) 0 (rA0 M) (by simp [s0, Store.put, hnode]) hlkF
  let s1 := s0.put (rA0 M) (.scalar (if isProper then 2 else 1))
  have hp1 : s0.put (rA0 M) (fRow 0) = s1 := rfl
  rw [hp1] at p1
  have p2 := rConst_runs s1 0 (rA1 M); let s2 := s1.put (rA1 M) (.scalar 0)
  have hneTag : s2.reg (rA0 M) ≠ s2.reg (rA1 M) := by cases isProper <;> simp [s2, s1, Store.put]
  -- Fork branch steps 1..5: read side, read below, write eU[6] := nil, if below ≠ nil write below[7] := nil, write b[8] := below
  have q1 := rRead_runs s2 (rLoc M) 5 (rA0 M) (by simp [s2, s1, s0, Store.put, hloc]) hlkES
  let s3 := s2.put (rA0 M) (.scalar (if side then 1 else 0))
  have hq1 : s2.put (rA0 M) (eRow 5) = s3 := by simp [s3, heRowEq, locEntryRow, mkRow, side]
  rw [hq1] at q1
  have q2 := rRead_runs s3 (rLoc M) 6 (rA1 M) (by simp [s3, s2, s1, s0, Store.put, hloc]) hlkES
  let s4 := s3.put (rA1 M) (optPtr below)
  have hq2 : s3.put (rA1 M) (eRow 6) = s4 := by simp [s4, heRowEq, locEntryRow, mkRow, side, below, hbEq]
  rw [hq2] at q2
  -- Write eU[6] := nil
  let entryRows1 := entryRows.insert eU (Function.update eRow 6 .nil)
  have hkE1 : entryRows1.keys = entryRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr heInE)]
  have q3 := rWrite_runs s4 (rLoc M) 6 (rNil M) (by simp [s4, s3, s2, s1, s0, Store.put, hloc]) hlkES
  let thE1 := (entryRows1 ∪ ownM ∪ lh ∪ rh).insert forkNode fRow
  have hkThE1 : thE1.keys = th.keys := by rw [hthEq]; simp [thE1, keys_insert_eq, Finmap.keys_union, hkE1]
  have hq3h : s4.heap.insert eU (Function.update eRow 6 (s4.reg (rNil M))) = thE1 ∪ baseRows ∪ frame := by
    have hrN : s4.reg (rNil M) = .nil := by simp [s4, s3, s2, s1, s0, Store.put, hnil]
    have heInT : eU ∈ th := hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))))))
    have heNotB : eU ∉ baseRows := fun m => hdisTB eU heInT m
    have heNotF : eU ∉ frame := fun m => hdisTF eU heInT m
    change s.heap.insert eU _ = _
    rw [hrN, hheap, rows_insert_union heNotF, rows_insert_union heNotB]; congr 2
    rw [hthEq]; apply Finmap.ext_lookup; intro k
    by_cases ek : k = eU
    · subst k
      have hm1 : eU ∈ entryRows1 := Finmap.mem_insert.mpr (.inl rfl)
      rw [Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ heNeF,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm1)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hm1)), Finmap.lookup_union_left hm1, Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ ek]
      by_cases ef : k = forkNode
      · subst k; rw [Finmap.lookup_insert, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ ef, Finmap.lookup_insert_of_ne _ ef]
        by_cases h1 : k ∈ entryRows
        · have h1' : k ∈ entryRows1 := Finmap.mem_insert.mpr (.inr h1)
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1')))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1')), Finmap.lookup_union_left h1',
            Finmap.lookup_insert_of_ne _ ek]
        · have h1' : k ∉ entryRows1 := fun m => (Finmap.mem_insert.mp m).elim ek h1
          by_cases h2 : k ∈ ownM
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1']
          · by_cases h3 : k ∈ lh
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1' h2)]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1' h2) h3)]
  rw [hq3h] at q3
  let s5 : Store (Regs M) 10 := ⟨s4.reg, thE1 ∪ baseRows ∪ frame⟩
  have hsz5 : s5.size = s.size := by simp only [Store.size, s5]; rw [← hq3h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkES)
  -- Step 4: if below ≠ nil then below[7] := nil (via `TreeRep.update_above`!)
  let lh1 := if side = false then updField lh (topL b) 7 .nil else lh
  let rh1 := if side = true then updField rh (topR b) 7 .nil else rh
  let th1 := (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode fRow
  have hBelIn : ∀ a, below = some a → a ∈ thE1 := by
    intro a ha
    dsimp only [below] at ha
    cases hs : side with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha
      exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hL.topIn_mem b a ha)))))))
    | true =>
      simp only [hs, ↓reduceIte] at ha
      exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hR.topIn_mem b a ha)))))
  have hSideUpdate : lh1.keys = lh.keys ∧ rh1.keys = rh.keys ∧
      updField thE1 below 7 .nil = th1 ∧
      (if side = false then
        lh1 = updField lh (topL b) 7 .nil ∧ rh1 = rh ∧
        TreeRep M fl l leftNode (Function.update (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => t0.handleOf eq_.2 == x)).map Prod.fst else none) b none) topL leafL headL lh1
      else
        lh1 = lh ∧ rh1 = updField rh (topR b) 7 .nil ∧
        TreeRep M fr r rightNode (Function.update (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => t0.handleOf eq_.2 == x)).map Prod.fst else none) b none) topR leafR headR rh1) := by
    have hNotIn1 : forkNode ∉ entryRows1 ∪ ownM ∪ lh ∪ rh := fun m => by
      apply hNotIn; rw [← Finmap.mem_keys] at m ⊢; simp only [Finmap.keys_union, hkE1] at m ⊢; exact m
    have hDisE1L : entryRows1.Disjoint lh := by rw [rows_disjoint_iff_keys, hkE1, ← rows_disjoint_iff_keys]; exact hDisEL
    have hDisE1R : entryRows1.Disjoint rh := by rw [rows_disjoint_iff_keys, hkE1, ← rows_disjoint_iff_keys]; exact hDisER
    cases hs : side with
    | false =>
      have hpRnot : p ∉ vertexFinset r.pts := of_decide_eq_false hs
      have hpL : p ∈ vertexFinset l.pts := (Finset.mem_union.mp (vertices_union_subset l.pts r.pts hpV)).resolve_right hpRnot
      have hbL : l.handleOf p = b := by
        have hm := TNode.handleOf_mem (t := l) (upperVertices_subset _ (mem_vertexFinset.mp hpL))
        exact (hv.handleOf_eq (by simpa [TNode.pts_fork] using hpV) (Finset.mem_union_left _ hm)).trans hbEq.symm
      obtain ⟨hk1, htr1⟩ := hL.update_above hvL hpL none
      rw [hbL] at hk1 htr1
      have hlh1Eq : lh1 = updField lh (topL b) 7 .nil := by simp [lh1, hs]
      have hrh1Eq : rh1 = rh := by simp [rh1, hs]
      simp only [below, hs, ↓reduceIte, Bool.false_eq_true]
      refine ⟨hlh1Eq ▸ hk1, hrh1Eq ▸ rfl, ?_, hlh1Eq, hrh1Eq, hlh1Eq ▸ htr1⟩
      -- Prove `updField thE1 (topL b) 7 .nil = th1`
      cases htl : topL b with
      | none => simp [thE1, th1, lh1, rh1, hs, htl]
      | some a =>
        have haL : a ∈ lh := Finmap.mem_keys.mp (hL.topIn_mem b a htl)
        have hneAF : a ≠ forkNode := fun eq => hNotIn1 (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr haL))))
        have haNotE1M : a ∉ entryRows1 ∪ ownM := fun m => (Finmap.mem_union.mp m).elim (fun m1 => hDisE1L a m1 haL) (fun m2 => hDisML a m2 haL)
        obtain ⟨ra, hlka⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr haL)
        have hlkaFull : thE1.lookup a = some ra := by
          rw [Finmap.lookup_insert_of_ne _ hneAF,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haL)),
            Finmap.lookup_union_right haNotE1M, hlka]
        simp only [updField, hlkaFull, th1, lh1, rh1, hs, ↓reduceIte, Bool.false_eq_true, htl, hlka]
        apply Finmap.ext_lookup; intro k
        by_cases ef : k = forkNode
        · subst k; rw [Finmap.lookup_insert_of_ne _ hneAF.symm, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ ef]
          by_cases ea : k = a
          · subst k
            have haL' : a ∈ lh.insert a (Function.update ra 7 .nil) := Finmap.mem_insert.mpr (.inl rfl)
            rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haL')),
              Finmap.lookup_union_right haNotE1M, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ea, Finmap.lookup_insert_of_ne _ ef]
            by_cases h1 : k ∈ entryRows1 ∪ ownM
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
            · by_cases h2 : k ∈ lh
              · have h2' : k ∈ lh.insert a (Function.update ra 7 .nil) := Finmap.mem_insert.mpr (.inr h2)
                rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2')), Finmap.lookup_union_right h1,
                  Finmap.lookup_insert_of_ne _ ea]
              · have h2' : k ∉ lh.insert a (Function.update ra 7 .nil) := fun m => (Finmap.mem_insert.mp m).elim ea h2
                rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2')]
    | true =>
      have hpR : p ∈ vertexFinset r.pts := of_decide_eq_true hs
      have hbR : r.handleOf p = b := by
        have hm := TNode.handleOf_mem (t := r) (upperVertices_subset _ (mem_vertexFinset.mp hpR))
        exact (hv.handleOf_eq (by simpa [TNode.pts_fork] using hpV) (Finset.mem_union_right _ hm)).trans hbEq.symm
      obtain ⟨hk1, htr1⟩ := hR.update_above hvR hpR none
      rw [hbR] at hk1 htr1
      have hlh1Eq : lh1 = lh := by simp [lh1, hs]
      have hrh1Eq : rh1 = updField rh (topR b) 7 .nil := by simp [rh1, hs]
      simp only [below, hs, ↓reduceIte, Bool.true_eq_false]
      refine ⟨hlh1Eq ▸ rfl, hrh1Eq ▸ hk1, ?_, hlh1Eq, hrh1Eq, hrh1Eq ▸ htr1⟩
      cases htr : topR b with
      | none => simp [thE1, th1, lh1, rh1, hs, htr]
      | some a =>
        have haR : a ∈ rh := Finmap.mem_keys.mp (hR.topIn_mem b a htr)
        have hneAF : a ≠ forkNode := fun eq => hNotIn1 (eq ▸ Finmap.mem_union.mpr (.inr haR))
        have haNotPre : a ∉ entryRows1 ∪ ownM ∪ lh := fun m =>
          (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => hDisE1R a m3 haR) (fun m3 => hDisMR a m3 haR)) (fun m2 => hDisLR a m2 haR)
        obtain ⟨ra, hlka⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr haR)
        have hlkaFull : thE1.lookup a = some ra := by
          rw [Finmap.lookup_insert_of_ne _ hneAF, Finmap.lookup_union_right haNotPre, hlka]
        simp only [updField, hlkaFull, th1, lh1, rh1, hs, ↓reduceIte, Bool.true_eq_false, htr, hlka]
        apply Finmap.ext_lookup; intro k
        by_cases ef : k = forkNode
        · subst k; rw [Finmap.lookup_insert_of_ne _ hneAF.symm, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ ef]
          by_cases ea : k = a
          · subst k; rw [Finmap.lookup_insert, Finmap.lookup_union_right haNotPre, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ea, Finmap.lookup_insert_of_ne _ ef]
            by_cases h1 : k ∈ entryRows1 ∪ ownM ∪ lh
            · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left h1]
            · rw [Finmap.lookup_union_right h1, Finmap.lookup_union_right h1, Finmap.lookup_insert_of_ne _ ea]
  obtain ⟨hkL1, hkR1, hupdTh, hSideTr⟩ := hSideUpdate
  have hkTh1 : th1.keys = th.keys := by rw [hthEq]; simp [th1, keys_insert_eq, Finmap.keys_union, hkE1, hkL1, hkR1]
  have hdisThE1B : thE1.Disjoint baseRows := by rw [rows_disjoint_iff_keys, hkThE1, ← rows_disjoint_iff_keys]; exact hdisTB
  have hdisThE1F : thE1.Disjoint frame := by rw [rows_disjoint_iff_keys, hkThE1, ← rows_disjoint_iff_keys]; exact hdisTF
  have q4 := ifEq_nil_write_runs (s := s5) (rPtr := rA1 M) (rVal := rNil M) (f := 7) (optA := below)
    (by simp [s5, s4, Store.put]) (by simp [s5, s4, s3, s2, s1, s0, Store.put, hnil])
    (fun a ha => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (hBelIn a ha)))))
  have hq4h : updField s5.heap below 7 (s5.reg (rNil M)) = th1 ∪ baseRows ∪ frame := by
    have hrN : s5.reg (rNil M) = .nil := by simp [s5, s4, s3, s2, s1, s0, Store.put, hnil]
    change updField (thE1 ∪ baseRows ∪ frame) below 7 _ = _
    rw [hrN, updField_union_left 7 .nil (rows_disjoint_union_left.mpr ⟨hdisThE1F, hdisBF⟩) (fun a ha => Finmap.mem_union.mpr (.inl (hBelIn a ha))),
      updField_union_left 7 .nil hdisThE1B hBelIn, hupdTh]
  rw [hq4h] at q4
  let s6 : Store (Regs M) 10 := ⟨s4.reg, th1 ∪ baseRows ∪ frame⟩
  have hsz6 : s6.size = s.size := by simp only [Store.size, s6, ← hq4h, updField_keys]; exact hsz5
  -- Step 5: write b[8] := below
  have hbNotT1 : b ∉ th1 := fun m => hbNotT (Finmap.mem_keys.mp (hkTh1 ▸ Finmap.mem_keys.mpr m))
  have hlkB6 : s6.heap.lookup b = some bRow := by
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotT1, hlkB]
  have q5 := rWrite_runs s6 (rBase M) 8 (rA1 M) (by simp [s6, s4, s3, s2, s1, s0, Store.put, hbase]) hlkB6
  let baseRows1 := baseRows.insert b (Function.update bRow 8 (optPtr below))
  have hkB1 : baseRows1.keys = baseRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
  have hq5h : s6.heap.insert b (Function.update bRow 8 (s6.reg (rA1 M))) = th1 ∪ baseRows1 ∪ frame := by
    have hr1 : s6.reg (rA1 M) = optPtr below := by simp [s6, s4, Store.put]
    change (th1 ∪ baseRows ∪ frame).insert b _ = _
    rw [hr1, rows_insert_union hbNotF, rows_insert_union_right hbNotT1]
  rw [hq5h] at q5
  let s7 : Store (Regs M) 10 := ⟨s4.reg, th1 ∪ baseRows1 ∪ frame⟩
  have hsz7 : s7.size = s.size := by
    have : s7.heap.keys.card = s6.heap.keys.card := by simp only [s7]; rw [← hq5h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB6)
    exact this.trans hsz6
  -- Steps 6–7: choose child node cNode into rA2
  have q6 := rConst_runs s7 0 (rA3 M); let s8 := s7.put (rA3 M) (.scalar 0)
  have hlkF8 : s8.heap.lookup forkNode = some fRow := by
    change (th1 ∪ baseRows1 ∪ frame).lookup forkNode = _
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have q7 : (ifEq (rA0 M) (rA3 M) (rRead (rNode M) 3 (rA2 M)) (rRead (rNode M) 4 (rA2 M))).Runs s8
      (s8.put (rA2 M) (.ptr cNode)) 2 s.size := by
    cases hs : side with
    | false =>
      have heq : s8.reg (rA0 M) = s8.reg (rA3 M) := by simp [s8, s7, s4, s3, Store.put, hs]
      have r := rRead_runs s8 (rNode M) 3 (rA2 M) (by simp [s8, s7, s4, s3, s2, s1, s0, Store.put, hnode]) hlkF8
      have hr : s8.put (rA2 M) (fRow 3) = s8.put (rA2 M) (.ptr cNode) := by simp [fRow, forkNodeRow, mkRow, cNode, hs]
      rw [hr] at r
      exact (ifEq_true heq r).mono (by omega) (by change max s7.size s7.size ≤ _; rw [hsz7]; simp)
    | true =>
      have hne : s8.reg (rA0 M) ≠ s8.reg (rA3 M) := by simp [s8, s7, s4, s3, Store.put, hs]
      have r := rRead_runs s8 (rNode M) 4 (rA2 M) (by simp [s8, s7, s4, s3, s2, s1, s0, Store.put, hnode]) hlkF8
      have hr : s8.put (rA2 M) (fRow 4) = s8.put (rA2 M) (.ptr cNode) := by simp [fRow, forkNodeRow, mkRow, cNode, hs]
      rw [hr] at r
      exact (ifEq_false hne r).mono (by omega) (by change max s7.size s7.size ≤ _; rw [hsz7]; simp)
  let s9 := s8.put (rA2 M) (.ptr cNode)
  -- Steps 8–13: alloc WAIT_FORK frame `frAddr`, write fields 0..3
  have hkeysS9 : s9.heap.keys = s.heap.keys := by
    change (th1 ∪ baseRows1 ∪ frame).keys = s.heap.keys
    rw [hheap]; simp [Finmap.keys_union, hkTh1, hkB1]
  let frAddr := s9.heap.keys.sup Nat.succ
  have hfrFresh : frAddr ∉ s.heap.keys := hkeysS9 ▸ fresh_notMem s9.heap
  have hfrFresh9 : frAddr ∉ s9.heap.keys := fresh_notMem s9.heap
  have q8 := rAlloc_runs s9 (rA3 M)
  let s10 : Store (Regs M) 10 := ⟨Function.update s9.reg (rA3 M) (.ptr frAddr), s9.heap.insert frAddr (fun _ => .nil)⟩
  have hsz10 : s10.size = s.size + 1 := by simp only [Store.size, s10]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz7
  have q9 := rConst_runs s10 0 (rA4 M); let s11 := s10.put (rA4 M) (.scalar 0)
  let fr0 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar 0)
  let fr1 := Function.update fr0 1 (s.reg (rStk M))
  let fr2 := Function.update fr1 2 (.ptr forkNode)
  let frRow := waitForkRow (s.reg (rStk M)) forkNode eU .nil .nil
  have q10 := rWrite_runs s11 (rA3 M) 0 (rA4 M) (by simp [s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq10h : s11.heap.insert frAddr (Function.update (fun _ => .nil) 0 (s11.reg (rA4 M))) = s9.heap.insert frAddr fr0 := by
    simp [s11, s10, Store.put, fr0]
  rw [hq10h] at q10
  let s12 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr0⟩
  have hsz12 : s12.size = s.size + 1 := by simp only [Store.size, s12]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz7
  have q11 := rWrite_runs s12 (rA3 M) 1 (rStk M) (by simp [s12, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq11h : s12.heap.insert frAddr (Function.update fr0 1 (s12.reg (rStk M))) = s9.heap.insert frAddr fr1 := by
    have hr : s12.reg (rStk M) = s.reg (rStk M) := by simp [s12, s11, s10, s9, s8, s7, s4, s3, s2, s1, s0, Store.put]
    rw [hr]; simp [s12, fr1]
  rw [hq11h] at q11
  let s13 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr1⟩
  have hsz13 : s13.size = s.size + 1 := by simp only [Store.size, s13]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz7
  have q12 := rWrite_runs s13 (rA3 M) 2 (rNode M) (by simp [s13, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq12h : s13.heap.insert frAddr (Function.update fr1 2 (s13.reg (rNode M))) = s9.heap.insert frAddr fr2 := by
    have hr : s13.reg (rNode M) = .ptr forkNode := by simp [s13, s11, s10, s9, s8, s7, s4, s3, s2, s1, s0, Store.put, hnode]
    rw [hr]; simp [s13, fr2]
  rw [hq12h] at q12
  let s14 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr2⟩
  have hsz14 : s14.size = s.size + 1 := by simp only [Store.size, s14]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz7
  have q13 := rWrite_runs s14 (rA3 M) 3 (rLoc M) (by simp [s14, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hfrRowEq : Function.update fr2 3 (s14.reg (rLoc M)) = frRow := by
    have hr : s14.reg (rLoc M) = .ptr eU := by simp [s14, s11, s10, s9, s8, s7, s4, s3, s2, s1, s0, Store.put, hloc]
    rw [hr]; funext k; fin_cases k <;> simp [fr2, fr1, fr0, frRow, waitForkRow, mkRow]
  have hfrNotPre : frAddr ∉ th1 ∪ baseRows1 := fun m => hfrFresh9 (by
    change frAddr ∈ (th1 ∪ baseRows1 ∪ frame).keys
    rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr m))
  have hq13h : s14.heap.insert frAddr (Function.update fr2 3 (s14.reg (rLoc M))) = th1 ∪ baseRows1 ∪ frame.insert frAddr frRow := by
    rw [hfrRowEq]; simp only [s14, rows_insert_insert]; exact rows_insert_union_right hfrNotPre
  rw [hq13h] at q13
  let s15 : Store (Regs M) 10 := ⟨s11.reg, th1 ∪ baseRows1 ∪ frame.insert frAddr frRow⟩
  have hsz15 : s15.size = s.size + 1 := by
    have : s15.heap.keys.card = s14.heap.keys.card := by simp only [s15]; rw [← hq13h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some (Finmap.lookup_insert _))
    exact this.trans hsz14
  -- Steps 14–16: update rStk, rNode, rLoc
  have q14 := rCopy_runs s15 (rA3 M) (rStk M); let s16 := s15.put (rStk M) (.ptr frAddr)
  have hq14 : s15.put (rStk M) (s15.reg (rA3 M)) = s16 := by simp [s16, s15, s11, s10, Store.put]
  rw [hq14] at q14
  have q15 := rCopy_runs s16 (rA2 M) (rNode M); let s17 := s16.put (rNode M) (.ptr cNode)
  have hq15 : s16.put (rNode M) (s16.reg (rA2 M)) = s17 := by simp [s17, s16, s15, s11, s10, s9, Store.put]
  rw [hq15] at q15
  have q16 := rCopy_runs s17 (rA1 M) (rLoc M); let t := s17.put (rLoc M) (optPtr below)
  have hq16 : s17.put (rLoc M) (s17.reg (rA1 M)) = t := by simp [t, s17, s16, s15, s11, s10, s9, s8, s7, s4, Store.put]
  rw [hq16] at q16
  have hforkBody : (seqList (rNil M) [
      rRead (rLoc M) 5 (rA0 M), rRead (rLoc M) 6 (rA1 M), rWrite (rLoc M) 6 (rNil M),
      ifEq (rA1 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA1 M) 7 (rNil M)), rWrite (rBase M) 8 (rA1 M),
      rConst 0 (rA3 M), ifEq (rA0 M) (rA3 M) (rRead (rNode M) 3 (rA2 M)) (rRead (rNode M) 4 (rA2 M)),
      rAlloc (rA3 M), rConst 0 (rA4 M), rWrite (rA3 M) 0 (rA4 M), rWrite (rA3 M) 1 (rStk M),
      rWrite (rA3 M) 2 (rNode M), rWrite (rA3 M) 3 (rLoc M),
      rCopy (rA3 M) (rStk M), rCopy (rA2 M) (rNode M), rCopy (rA1 M) (rLoc M)]).Runs s2 t 35 (s.size + 1) := by
    have c : (seqList (rNil M) [
        rRead (rLoc M) 5 (rA0 M), rRead (rLoc M) 6 (rA1 M), rWrite (rLoc M) 6 (rNil M),
        ifEq (rA1 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA1 M) 7 (rNil M)), rWrite (rBase M) 8 (rA1 M),
        rConst 0 (rA3 M), ifEq (rA0 M) (rA3 M) (rRead (rNode M) 3 (rA2 M)) (rRead (rNode M) 4 (rA2 M)),
        rAlloc (rA3 M), rConst 0 (rA4 M), rWrite (rA3 M) 0 (rA4 M), rWrite (rA3 M) 1 (rStk M),
        rWrite (rA3 M) 2 (rNode M), rWrite (rA3 M) 3 (rLoc M),
        rCopy (rA3 M) (rStk M), rCopy (rA2 M) (rNode M), rCopy (rA1 M) (rLoc M)]).Runs s2 t _ (s.size + 1) :=
      seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q2.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q3.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q4.mono le_rfl (by rw [hsz5]; omega))
      (seqList_cons_le (rNil M) (q5.mono le_rfl (by rw [hsz6]; omega))
      (seqList_cons_le (rNil M) (q6.mono le_rfl (by rw [hsz7]; omega))
      (seqList_cons_le (rNil M) (q7.mono le_rfl (by omega))
      (seqList_cons_le (rNil M) (q8.mono le_rfl (by change s7.size + 1 ≤ _; rw [hsz7]))
      (seqList_cons_le (rNil M) (q9.mono le_rfl (by rw [hsz10]))
      (seqList_cons_le (rNil M) (q10.mono le_rfl (by change s10.size ≤ _; rw [hsz10]))
      (seqList_cons_le (rNil M) (q11.mono le_rfl (by rw [hsz12]))
      (seqList_cons_le (rNil M) (q12.mono le_rfl (by rw [hsz13]))
      (seqList_cons_le (rNil M) (q13.mono le_rfl (by rw [hsz14]))
      (seqList_cons_le (rNil M) (q14.mono le_rfl (by rw [hsz15]))
      (seqList_pair_le (rNil M) (q15.mono le_rfl (by change s15.size ≤ _; rw [hsz15]))
        (q16.mono le_rfl (by change s15.size ≤ _; rw [hsz15]))))))))))))))))
    exact c.mono (by omega) le_rfl
  have henter : (enterStep M).Runs s0 t 42 (s.size + 1) := by
    have c : (enterStep M).Runs s0 t _ (s.size + 1) :=
      seqList_cons_le (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_pair_le (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      ((ifEq_false hneTag hforkBody).mono le_rfl (by change max s.size (s.size + 1) ≤ _; omega)))
    exact c.mono (by omega) le_rfl
  have hstep := dispatch_mode0 hmode hdone henter
  refine ⟨t, frAddr, entryRows1, lh1, rh1, baseRows1,
    hstep.mono (by omega) (by change max (max s.size (s.size + 1)) s15.size ≤ s.size + 1; rw [hsz15]; omega),
    hfrFresh, rfl, hkE1, hkL1, hkR1, hkB1,
    fun k hk => Finmap.lookup_insert_of_ne _ hk,
    fun row hl => by rw [Option.some.inj (hl.symm.trans hlkE)]; exact Finmap.lookup_insert _,
    hSideTr, fun k hk => Finmap.lookup_insert_of_ne _ hk,
    fun row hl => by rw [Option.some.inj (hl.symm.trans hlkB)]; exact Finmap.lookup_insert _,
    by simp [t, s17, s16, s15, s11, s10, s9, s8, s7, s4, s3, s2, s1, s0, Store.put, hmode],
    by simp [t, s17, s16, Store.put], by simp [t, s17, Store.put, cNode, side],
    by simp [t, s17, s16, s15, s11, s10, s9, s8, s7, s4, s3, s2, s1, s0, Store.put, hbase],
    by simp [t, Store.put, below, side],
    by simp [t, s17, s16, s15, s11, s10, s9, s8, s7, s4, s3, s2, s1, s0, Store.put, hnil],
    by simp [t, s17, s16, s15, s11, s10, s9, s8, s7, s4, s3, s2, s1, s0, Store.put, hdone]⟩

/-- Mode `1 (RETURN)` with `WAIT_EXTRACT (kind = 1)` frame: frees `rRet`, pops & frees `fr`,
restores `b[8] := oldTop`, advances cursor `rPend := cur[1]`, transitions to `EXTRACT (4)`. -/
theorem returnWaitExtract_step (M : PhysMerger) {frAddr uNode cur b : ℕ}
    {parentStk oldTop savedRet nextCur : Word} {curRow bRow : Fin 10 → Word}
    {retRows baseRows frame : Rows 10} {retAddrs : List ℕ}
    (hretKeys : retRows.keys = retAddrs.toFinset) (hretNd : retAddrs.Nodup)
    (hretSp : Spine 1 retRows (optPtr retAddrs.head?) retAddrs)
    (hcurLk : frame.lookup cur = some curRow) (hcur1 : curRow 1 = nextCur)
    (hbLk : baseRows.lookup b = some bRow)
    (hfrNotR : frAddr ∉ retRows) (hfrNotB : frAddr ∉ baseRows) (hfrNotF : frAddr ∉ frame)
    (hdisRB : retRows.Disjoint baseRows) (hdisRF : retRows.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = retRows ∪ baseRows ∪ frame.insert frAddr (waitExtractRow parentStk uNode cur b oldTop savedRet))
    (hmode : s.reg (rMode M) = .scalar 1) (hstk : s.reg (rStk M) = .ptr frAddr)
    (hret : s.reg (rRet M) = optPtr retAddrs.head?)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ (t : Store (Regs M) 10) (baseRows' : Rows 10),
      LoopRunsTo (engine M) s t (7 * retAddrs.length + 50) s.size ∧
      t.heap = baseRows' ∪ frame ∧
      baseRows'.keys = baseRows.keys ∧
      (∀ k, k ≠ b → baseRows'.lookup k = baseRows.lookup k) ∧
      baseRows'.lookup b = some (Function.update bRow 8 oldTop) ∧
      t.reg (rMode M) = .scalar 4 ∧ t.reg (rStk M) = parentStk ∧
      t.reg (rNode M) = .ptr uNode ∧ t.reg (rRet M) = savedRet ∧
      t.reg (rPend M) = nextCur ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let frRow := waitExtractRow parentStk uNode cur b oldTop savedRet
  let s0 := s.put (rA0 M) (.scalar 1)
  have hneStk : s0.reg (rStk M) ≠ s0.reg (rNil M) := by simp [s0, Store.put, hstk, hnil]
  have hfrNotRB : frAddr ∉ retRows ∪ baseRows := fun m => (Finmap.mem_union.mp m).elim hfrNotR hfrNotB
  have hlkFr : s0.heap.lookup frAddr = some frRow := by
    change s.heap.lookup frAddr = _; rw [hheap, Finmap.lookup_union_right hfrNotRB, Finmap.lookup_insert]
  have p1 := rRead_runs s0 (rStk M) 0 (rA0 M) (by simp [s0, Store.put, hstk]) hlkFr
  let s1 := s0.put (rA0 M) (.scalar 1)
  have hp1 : s0.put (rA0 M) (frRow 0) = s1 := rfl
  rw [hp1] at p1
  have p2 := rConst_runs s1 0 (rA1 M); let s2 := s1.put (rA1 M) (.scalar 0)
  have hneKind : s2.reg (rA0 M) ≠ s2.reg (rA1 M) := by simp [s2, s1, Store.put]
  -- Free rRet via `freeSpine 1`
  let restFr := baseRows ∪ frame.insert frAddr frRow
  have hdisRRest : retRows.Disjoint restFr := rows_disjoint_union_right.mpr
    ⟨hdisRB, fun k hk hm => (Finmap.mem_insert.mp hm).elim (fun eq => hfrNotR (eq ▸ hk)) (fun mf => hdisRF k hk mf)⟩
  have hh2 : s2.heap = retRows ∪ restFr := by change s.heap = _; rw [hheap, rows_union_assoc]
  obtain ⟨s3, q1, hs3Heap, _, hs3Nil, hs3Reg⟩ :=
    freeSpine_runs 1 (rRet M) (rA0 M) (rNil M) (by simp) (by simp) (by simp)
      (s := s2) (cells := retRows) (frame := restFr) hh2 hdisRRest hretKeys hretNd
      (by simpa [s2, s1, s0, Store.put, hret] using hretSp)
  have hsz3 : s3.size ≤ s.size := q1.output_size
  have hs3Stk : s3.reg (rStk M) = .ptr frAddr := by
    rw [hs3Reg _ (by simp) (by simp) (by simp)]; simp [s2, s1, s0, Store.put, hstk]
  have hs3Done : s3.reg (rDone M) = .scalar 5 := by
    rw [hs3Reg _ (by simp) (by simp) (by simp)]; simp [s2, s1, s0, Store.put, hdone]
  -- Pop fr
  have hlkFr3 : s3.heap.lookup frAddr = some frRow := by
    rw [hs3Heap, Finmap.lookup_union_right hfrNotB, Finmap.lookup_insert]
  have q2 := rCopy_runs s3 (rStk M) (rA0 M); let s4 := s3.put (rA0 M) (.ptr frAddr)
  have hq2 : s3.put (rA0 M) (s3.reg (rStk M)) = s4 := by simp [s4, hs3Stk]
  rw [hq2] at q2
  have q3 := rRead_runs s4 (rA0 M) 1 (rStk M) (by simp [s4, Store.put]) hlkFr3
  let s5 := s4.put (rStk M) parentStk; have hq3 : s4.put (rStk M) (frRow 1) = s5 := rfl; rw [hq3] at q3
  have q4 := rRead_runs s5 (rA0 M) 2 (rNode M) (by simp [s5, s4, Store.put]) hlkFr3
  let s6 := s5.put (rNode M) (.ptr uNode); have hq4 : s5.put (rNode M) (frRow 2) = s6 := rfl; rw [hq4] at q4
  have q5 := rRead_runs s6 (rA0 M) 3 (rA1 M) (by simp [s6, s5, s4, Store.put]) hlkFr3
  let s7 := s6.put (rA1 M) (.ptr cur); have hq5 : s6.put (rA1 M) (frRow 3) = s7 := rfl; rw [hq5] at q5
  have q6 := rRead_runs s7 (rA0 M) 4 (rA2 M) (by simp [s7, s6, s5, s4, Store.put]) hlkFr3
  let s8 := s7.put (rA2 M) (.ptr b); have hq6 : s7.put (rA2 M) (frRow 4) = s8 := rfl; rw [hq6] at q6
  have q7 := rRead_runs s8 (rA0 M) 5 (rA3 M) (by simp [s8, s7, s6, s5, s4, Store.put]) hlkFr3
  let s9 := s8.put (rA3 M) oldTop; have hq7 : s8.put (rA3 M) (frRow 5) = s9 := rfl; rw [hq7] at q7
  have q8 := rRead_runs s9 (rA0 M) 6 (rRet M) (by simp [s9, s8, s7, s6, s5, s4, Store.put]) hlkFr3
  let s10 := s9.put (rRet M) savedRet; have hq8 : s9.put (rRet M) (frRow 6) = s10 := rfl; rw [hq8] at q8
  have q9 := rFree_runs s10 (rA0 M) (by simp [s10, s9, s8, s7, s6, s5, s4, Store.put]) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkFr3))
  have hq9h : s10.heap.erase frAddr = baseRows ∪ frame := by
    change s3.heap.erase frAddr = _; rw [hs3Heap]; dsimp only [restFr]
    have hdisBF' : baseRows.Disjoint (frame.insert frAddr frRow) := fun k hk hm =>
      (Finmap.mem_insert.mp hm).elim (fun eq => hfrNotB (by rwa [← eq])) (fun mf => hdisBF k hk mf)
    rw [rows_union_comm hdisBF', rows_erase_union hfrNotB, rows_erase_insert_of_notMem hfrNotF,
      rows_union_comm (rows_disjoint_comm hdisBF)]
  rw [hq9h] at q9
  let s11 : Store (Regs M) 10 := ⟨s10.reg, baseRows ∪ frame⟩
  have hsz11 : s11.size ≤ s.size := (q9.output_size).trans hsz3
  -- Write b[8] := oldTop, read cur[1] into rPend, set rMode := 4
  have hbInB : b ∈ baseRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hbLk)
  have hbNotF : b ∉ frame := fun m => hdisBF b hbInB m
  have hlkB11 : s11.heap.lookup b = some bRow := by rw [Finmap.lookup_union_left hbInB, hbLk]
  have q10 := rWrite_runs s11 (rA2 M) 8 (rA3 M) (by simp [s11, s10, s9, s8, Store.put]) hlkB11
  let baseRows' := baseRows.insert b (Function.update bRow 8 oldTop)
  have hkB' : baseRows'.keys = baseRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
  have hq10h : s11.heap.insert b (Function.update bRow 8 (s11.reg (rA3 M))) = baseRows' ∪ frame := by
    have hr3 : s11.reg (rA3 M) = oldTop := by simp [s11, s10, s9, Store.put]
    change (baseRows ∪ frame).insert b _ = _; rw [hr3, rows_insert_union hbNotF]
  rw [hq10h] at q10
  let s12 : Store (Regs M) 10 := ⟨s10.reg, baseRows' ∪ frame⟩
  have hsz12 : s12.size ≤ s.size := by
    have : s12.heap.keys.card = s11.heap.keys.card := by simp only [s12]; rw [← hq10h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB11)
    exact this.trans_le hsz11
  have hcurNotB' : cur ∉ baseRows' := fun m => hdisBF cur (Finmap.mem_keys.mp (hkB' ▸ Finmap.mem_keys.mpr m)) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hcurLk))
  have hlkCur12 : s12.heap.lookup cur = some curRow := by rw [Finmap.lookup_union_right hcurNotB', hcurLk]
  have q11 := rRead_runs s12 (rA1 M) 1 (rPend M) (by simp [s12, s10, s9, s8, s7, Store.put]) hlkCur12
  let s13 := s12.put (rPend M) nextCur
  have hq11 : s12.put (rPend M) (curRow 1) = s13 := by simp [s13, hcur1]
  rw [hq11] at q11
  have q12 := rConst_runs s13 4 (rMode M); let t := s13.put (rMode M) (.scalar 4)
  have hweBody : (seqList (rNil M) [
      freeSpine 1 (rRet M) (rA0 M) (rNil M), rCopy (rStk M) (rA0 M),
      rRead (rA0 M) 1 (rStk M), rRead (rA0 M) 2 (rNode M), rRead (rA0 M) 3 (rA1 M),
      rRead (rA0 M) 4 (rA2 M), rRead (rA0 M) 5 (rA3 M), rRead (rA0 M) 6 (rRet M),
      rFree (rA0 M), rWrite (rA2 M) 8 (rA3 M), rRead (rA1 M) 1 (rPend M), rConst 4 (rMode M)]).Runs s2 t (7 * retAddrs.length + 28) s.size := by
    have c : _ :=
      seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q2.mono le_rfl hsz3)
      (seqList_cons_le (rNil M) (q3.mono le_rfl (by change s3.size ≤ _; exact hsz3))
      (seqList_cons_le (rNil M) (q4.mono le_rfl (by change s3.size ≤ _; exact hsz3))
      (seqList_cons_le (rNil M) (q5.mono le_rfl (by change s3.size ≤ _; exact hsz3))
      (seqList_cons_le (rNil M) (q6.mono le_rfl (by change s3.size ≤ _; exact hsz3))
      (seqList_cons_le (rNil M) (q7.mono le_rfl (by change s3.size ≤ _; exact hsz3))
      (seqList_cons_le (rNil M) (q8.mono le_rfl (by change s3.size ≤ _; exact hsz3))
      (seqList_cons_le (rNil M) (q9.mono le_rfl (by change s3.size ≤ _; exact hsz3))
      (seqList_cons_le (rNil M) (q10.mono le_rfl hsz11)
      (seqList_pair_le (rNil M) (q11.mono le_rfl hsz12) (q12.mono le_rfl (by change s12.size ≤ _; exact hsz12))))))))))))
    exact c.mono (by omega) le_rfl
  have hretStep : (returnStep M).Runs s0 t (7 * retAddrs.length + 34) s.size := by
    exact (ifEq_false hneStk
      (seqList_cons_le (p := s.size) (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_pair_le (p := s.size) (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      ((ifEq_false hneKind hweBody).mono le_rfl (by change max s.size s.size ≤ _; simp))))).mono
      (by omega) (by change max s.size s.size ≤ _; simp)
  have hstep := dispatch_mode1 hmode hdone hretStep
  exact ⟨t, baseRows', hstep.mono (by omega) (by change max (max s.size s.size) s12.size ≤ s.size; omega),
    rfl, hkB', fun k hk => Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_insert _,
    by simp [t, Store.put], by simp [t, s13, s12, s10, s9, s8, s7, s6, s5, Store.put],
    by simp [t, s13, s12, s10, s9, s8, s7, s6, Store.put], by simp [t, s13, s12, s10, Store.put],
    by simp [t, s13, Store.put],
    by simp [t, s13, s12, s10, s9, s8, s7, s6, s5, s4, Store.put, hs3Nil],
    by simp [t, s13, s12, s10, s9, s8, s7, s6, s5, s4, Store.put, hs3Done]⟩

/-- Mode `2 (CLEAN)` live head: moves cell `oa` from `rPend` to `rOut` in-place (zero allocations). -/
theorem cleanLive_step (M : PhysMerger) {d : Directory} {oa : ℕ} {q : Point} {restPts outPts : List Point}
    {restAddrs outAddrs : List ℕ} {pendRows outRows baseRows frame : Rows 10} {bRow : Fin 10 → Word}
    (hpend : Packet10 d pendRows (optPtr (oa :: restAddrs).head?) (q :: restPts) (oa :: restAddrs))
    (hpendKeys : pendRows.keys = (oa :: restAddrs).toFinset) (hpendNd : (oa :: restAddrs).Nodup)
    (hout : Packet10 d outRows (optPtr outAddrs.head?) outPts outAddrs)
    (houtKeys : outRows.keys = outAddrs.toFinset) (houtNd : outAddrs.Nodup)
    (hbLk : baseRows.lookup (d.base q) = some bRow) (hbLive : bRow 3 = .nil)
    (hdisPO : pendRows.Disjoint outRows) (hdisPB : pendRows.Disjoint baseRows) (hdisPF : pendRows.Disjoint frame)
    (hdisOB : outRows.Disjoint baseRows) (hdisOF : outRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = pendRows ∪ outRows ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 2) (hpendR : s.reg (rPend M) = .ptr oa)
    (houtR : s.reg (rOut M) = optPtr outAddrs.head?)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ (t : Store (Regs M) 10) (pendRows' outRows' : Rows 10),
      LoopRunsTo (engine M) s t 35 s.size ∧
      t.heap = pendRows' ∪ outRows' ∪ baseRows ∪ frame ∧
      pendRows'.keys = restAddrs.toFinset ∧ outRows'.keys = (oa :: outAddrs).toFinset ∧
      (oa :: outAddrs).Nodup ∧
      pendRows'.Disjoint outRows' ∧ pendRows'.Disjoint baseRows ∧ pendRows'.Disjoint frame ∧
      outRows'.Disjoint baseRows ∧ outRows'.Disjoint frame ∧
      Packet10 d pendRows' (optPtr restAddrs.head?) restPts restAddrs ∧
      Packet10 d outRows' (optPtr (oa :: outAddrs).head?) (q :: outPts) (oa :: outAddrs) ∧
      t.reg (rMode M) = .scalar 2 ∧ t.reg (rStk M) = s.reg (rStk M) ∧
      t.reg (rNode M) = s.reg (rNode M) ∧ t.reg (rPend M) = optPtr restAddrs.head? ∧
      t.reg (rOut M) = .ptr oa ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  obtain ⟨_, oRow, hlkO, ho0, htailP⟩ := hpend
  obtain ⟨hoaNotR, _⟩ := List.nodup_cons.mp hpendNd
  have ho1 : oRow 1 = optPtr restAddrs.head? := packet10_head_eq htailP
  have hoaInP : oa ∈ pendRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkO)
  have hoaNotO : oa ∉ outRows := fun m => hdisPO oa hoaInP m
  have hoaNotB : oa ∉ baseRows := fun m => hdisPB oa hoaInP m
  have hoaNotF : oa ∉ frame := fun m => hdisPF oa hoaInP m
  have hlkOS : s.heap.lookup oa = some oRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hoaInP)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hoaInP)), Finmap.lookup_union_left hoaInP, hlkO]
  have hbInB : d.base q ∈ baseRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hbLk)
  have hbNotPO : d.base q ∉ pendRows ∪ outRows := fun m => (Finmap.mem_union.mp m).elim (fun m1 => hdisPB _ m1 hbInB) (fun m2 => hdisOB _ m2 hbInB)
  have hlkBS : s.heap.lookup (d.base q) = some bRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotPO, hbLk]
  let s0 := s.put (rA0 M) (.scalar 2)
  have hneP : s0.reg (rPend M) ≠ s0.reg (rNil M) := by simp [s0, Store.put, hpendR, hnil]
  have p1 := rCopy_runs s0 (rPend M) (rA0 M); let s1 := s0.put (rA0 M) (.ptr oa)
  have hp1 : s0.put (rA0 M) (s0.reg (rPend M)) = s1 := by simp [s1, s0, Store.put, hpendR]
  rw [hp1] at p1
  have p2 := rRead_runs s1 (rA0 M) 1 (rPend M) (by simp [s1, Store.put]) hlkOS
  let s2 := s1.put (rPend M) (optPtr restAddrs.head?)
  have hp2 : s1.put (rPend M) (oRow 1) = s2 := by simp [s2, ho1]
  rw [hp2] at p2
  have p3 := rRead_runs s2 (rA0 M) 0 (rA1 M) (by simp [s2, s1, Store.put]) hlkOS
  let s3 := s2.put (rA1 M) (.ptr (d.base q))
  have hp3 : s2.put (rA1 M) (oRow 0) = s3 := by simp [s3, ho0]
  rw [hp3] at p3
  have p4 := rRead_runs s3 (rA1 M) 3 (rA2 M) (by simp [s3, Store.put]) hlkBS
  let s4 := s3.put (rA2 M) .nil
  have hp4 : s3.put (rA2 M) (bRow 3) = s4 := by simp [s4, hbLive]
  rw [hp4] at p4
  have heqLive : s4.reg (rA2 M) = s4.reg (rNil M) := by simp [s4, s3, s2, s1, s0, Store.put, hnil]
  -- Move oa into outRows
  let newRow := Function.update oRow 1 (optPtr outAddrs.head?)
  let pendRows' := pendRows.erase oa
  let outRows' := outRows.insert oa newRow
  have p5 := rWrite_runs s4 (rA0 M) 1 (rOut M) (by simp [s4, s3, s2, s1, Store.put]) hlkOS
  have hp5h : s4.heap.insert oa (Function.update oRow 1 (s4.reg (rOut M))) = pendRows' ∪ outRows' ∪ baseRows ∪ frame := by
    have hrO : s4.reg (rOut M) = optPtr outAddrs.head? := by simp [s4, s3, s2, s1, s0, Store.put, houtR]
    change s.heap.insert oa _ = _; rw [hrO, hheap]
    apply Finmap.ext_lookup; intro k
    by_cases ek : k = oa
    · subst k
      have hmO : oa ∈ outRows' := Finmap.mem_insert.mpr (.inl rfl)
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hmO)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hmO)), Finmap.lookup_union_right Finmap.notMem_erase_self,
        Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ ek]
      by_cases h1 : k ∈ pendRows
      · have h1' : k ∈ pendRows' := Finmap.mem_erase.mpr ⟨ek, h1⟩
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1')))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1')), Finmap.lookup_union_left h1',
          Finmap.lookup_erase_ne ek]
      · have h1' : k ∉ pendRows' := fun m => h1 (Finmap.mem_erase.mp m).2
        by_cases h2 : k ∈ outRows
        · have h2' : k ∈ outRows' := Finmap.mem_insert.mpr (.inr h2)
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2')))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2')), Finmap.lookup_union_right h1',
            Finmap.lookup_insert_of_ne _ ek]
        · have h2' : k ∉ outRows' := fun m => (Finmap.mem_insert.mp m).elim ek h2
          by_cases h3 : k ∈ baseRows
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1' h2')]
          · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1' h2') h3)]
  rw [hp5h] at p5
  let s5 : Store (Regs M) 10 := ⟨s4.reg, pendRows' ∪ outRows' ∪ baseRows ∪ frame⟩
  have hsz5 : s5.size = s.size := by simp only [Store.size, s5]; rw [← hp5h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkOS)
  have p6 := rCopy_runs s5 (rA0 M) (rOut M); let t := s5.put (rOut M) (.ptr oa)
  have hp6 : s5.put (rOut M) (s5.reg (rA0 M)) = t := by simp [t, s5, s4, s3, s2, s1, Store.put]
  rw [hp6] at p6
  have hclean : (cleanStep M).Runs s0 t 18 s.size := by
    have hliveB := seqList_pair_le (p := s.size) (rNil M) (p5.mono le_rfl (by change s.size ≤ _; omega)) (p6.mono le_rfl (by rw [hsz5]))
    exact (ifEq_false hneP
      (seqList_cons_le (p := s.size) (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (p := s.size) (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (p := s.size) (rNil M) (p3.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_pair_le (p := s.size) (rNil M) (p4.mono le_rfl (by change s.size ≤ _; omega))
      ((ifEq_true heqLive hliveB).mono le_rfl (by change max s.size s.size ≤ _; simp))))))).mono
      (by omega) (by change max s.size s.size ≤ _; simp)
  have hstep := dispatch_mode2 hmode hdone hclean
  have hkP' : pendRows'.keys = restAddrs.toFinset := by
    rw [Finmap.keys_erase, hpendKeys, List.toFinset_cons, Finset.erase_insert (by simpa using hoaNotR)]
  have hkO' : outRows'.keys = (oa :: outAddrs).toFinset := by rw [keys_insert_eq, houtKeys, List.toFinset_cons]
  have hoaNotOut : oa ∉ outAddrs := fun m => hoaNotO (Finmap.mem_keys.mp (houtKeys ▸ List.mem_toFinset.mpr m))
  have hPktP' : Packet10 d pendRows' (optPtr restAddrs.head?) restPts restAddrs :=
    packet10_mono (ho1 ▸ htailP) (fun a ha => Finmap.lookup_erase_ne (fun eq => hoaNotR (eq ▸ ha)))
  have hPktO' : Packet10 d outRows' (optPtr (oa :: outAddrs).head?) (q :: outPts) (oa :: outAddrs) := by
    refine ⟨rfl, newRow, Finmap.lookup_insert _, by simp [newRow, ho0], ?_⟩
    simp only [newRow, Function.update_self]
    exact packet10_mono hout (fun a ha => Finmap.lookup_insert_of_ne _ (fun eq => hoaNotOut (eq ▸ ha)))
  exact ⟨t, pendRows', outRows', hstep.mono (by omega) (by change max (max s.size s.size) s5.size ≤ s.size; rw [hsz5]; simp),
    rfl, hkP', hkO', List.nodup_cons.mpr ⟨hoaNotOut, houtNd⟩,
    fun k hp ho => (Finmap.mem_insert.mp ho).elim (fun eq => (Finmap.mem_erase.mp hp).1 eq) (fun m => hdisPO k (Finmap.mem_erase.mp hp).2 m),
    fun k hp hb => hdisPB k (Finmap.mem_erase.mp hp).2 hb,
    fun k hp hf => hdisPF k (Finmap.mem_erase.mp hp).2 hf,
    fun k ho hb => (Finmap.mem_insert.mp ho).elim (fun eq => hoaNotB (eq ▸ hb)) (fun m => hdisOB k m hb),
    fun k ho hf => (Finmap.mem_insert.mp ho).elim (fun eq => hoaNotF (eq ▸ hf)) (fun m => hdisOF k m hf),
    hPktP', hPktO',
    by simp [t, s5, s4, s3, s2, s1, s0, Store.put, hmode],
    by simp [t, s5, s4, s3, s2, s1, s0, Store.put],
    by simp [t, s5, s4, s3, s2, s1, s0, Store.put],
    by simp [t, s5, s4, s3, s2, Store.put],
    by simp [t, Store.put],
    by simp [t, s5, s4, s3, s2, s1, s0, Store.put, hnil],
    by simp [t, s5, s4, s3, s2, s1, s0, Store.put, hdone]⟩

/-- Mode `2 (CLEAN)` with `rPend = nil`: reverses `rOut` in-place into `rRet`, transitions to
`CHECK (3)` if proper fork (`tag = 2`) or `RETURN (1)` if ordinary fork (`tag = 1`). -/
theorem cleanDone_step (M : PhysMerger) {d : Directory} {isProper : Bool}
    {forkNode : ℕ} {fRow : Fin 10 → Word} {outPts : List Point} {outAddrs : List ℕ}
    {outRows frame : Rows 10}
    (hout : Packet10 d outRows (optPtr outAddrs.head?) outPts outAddrs)
    (houtKeys : outRows.keys = outAddrs.toFinset) (houtNd : outAddrs.Nodup)
    (hfLk : frame.lookup forkNode = some fRow)
    (hf0 : fRow 0 = .scalar (if isProper then 2 else 1))
    (hdisOF : outRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = outRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 2) (hnode : s.reg (rNode M) = .ptr forkNode)
    (hpend : s.reg (rPend M) = .nil) (houtR : s.reg (rOut M) = optPtr outAddrs.head?)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ (t : Store (Regs M) 10) (retRows : Rows 10),
      LoopRunsTo (engine M) s t (9 * outAddrs.length + 35) s.size ∧
      t.heap = retRows ∪ frame ∧
      retRows.Disjoint frame ∧
      retRows.keys = outAddrs.reverse.toFinset ∧ outAddrs.reverse.Nodup ∧
      Packet10 d retRows (t.reg (rRet M)) outPts.reverse outAddrs.reverse ∧
      t.reg (rMode M) = .scalar (if isProper then 3 else 1) ∧
      t.reg (rStk M) = s.reg (rStk M) ∧ t.reg (rNode M) = .ptr forkNode ∧
      t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let s0 := s.put (rA0 M) (.scalar 2)
  have heqP : s0.reg (rPend M) = s0.reg (rNil M) := by simp [s0, Store.put, hpend, hnil]
  obtain ⟨s1, retRows, q1, hs1Heap, hdisRF, hkR, hspR, hpresR, _, hs1Nil, hs1Reg⟩ :=
    reverseSpine_runs 1 (rOut M) (rRet M) (rA0 M) (rNil M)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (s := s0) (cells := outRows) (frame := frame) hheap hdisOF houtKeys houtNd
      (by simpa [s0, Store.put, houtR] using packet10_to_spine hout)
  have hsz1 : s1.size = s.size := by
    simp only [Store.size, hs1Heap, hheap, rows_union_card hdisRF, rows_union_card hdisOF, hkR]
  have hfNotR : forkNode ∉ retRows := fun m => hdisRF forkNode m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hfLk))
  have hlkF1 : s1.heap.lookup forkNode = some fRow := by rw [hs1Heap, Finmap.lookup_union_right hfNotR, hfLk]
  have hs1Node : s1.reg (rNode M) = .ptr forkNode := by
    rw [hs1Reg _ (by simp) (by simp) (by simp) (by simp)]; simp [s0, Store.put, hnode]
  have hs1Stk : s1.reg (rStk M) = s.reg (rStk M) := by
    rw [hs1Reg _ (by simp) (by simp) (by simp) (by simp)]; simp [s0, Store.put]
  have hs1Done : s1.reg (rDone M) = .scalar 5 := by
    rw [hs1Reg _ (by simp) (by simp) (by simp) (by simp)]; simp [s0, Store.put, hdone]
  have q2 := rRead_runs s1 (rNode M) 0 (rA0 M) hs1Node hlkF1
  let s2 := s1.put (rA0 M) (.scalar (if isProper then 2 else 1))
  have hq2 : s1.put (rA0 M) (fRow 0) = s2 := by simp [s2, hf0]
  rw [hq2] at q2
  have q3 := rConst_runs s2 2 (rA1 M); let s3 := s2.put (rA1 M) (.scalar 2)
  have q4 : (ifEq (rA0 M) (rA1 M) (rConst 3 (rMode M)) (rConst 1 (rMode M))).Runs s3
      (s3.put (rMode M) (.scalar (if isProper then 3 else 1))) 2 s.size := by
    cases isProper with
    | true =>
      have heq : s3.reg (rA0 M) = s3.reg (rA1 M) := by simp [s3, s2, Store.put]
      exact (ifEq_true heq (rConst_runs s3 3 (rMode M))).mono (by omega) (by change max s1.size s1.size ≤ _; rw [hsz1]; simp)
    | false =>
      have hne : s3.reg (rA0 M) ≠ s3.reg (rA1 M) := by simp [s3, s2, Store.put]
      exact (ifEq_false hne (rConst_runs s3 1 (rMode M))).mono (by omega) (by change max s1.size s1.size ≤ _; rw [hsz1]; simp)
  let t := s3.put (rMode M) (.scalar (if isProper then 3 else 1))
  have hclean : (cleanStep M).Runs s0 t (9 * outAddrs.length + 18) s.size := by
    have c : _ :=
      seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q2.mono le_rfl (by rw [hsz1]))
      (seqList_pair_le (rNil M) (q3.mono le_rfl (by change s1.size ≤ _; rw [hsz1])) q4))
    exact (ifEq_true heqP c).mono (by omega) (by change max s.size s.size ≤ _; simp)
  have hstep := dispatch_mode2 hmode hdone hclean
  have htRet : t.reg (rRet M) = s1.reg (rRet M) := by simp [t, s3, s2, Store.put]
  exact ⟨t, retRows, hstep.mono (by omega) (by change max (max s.size s.size) s1.size ≤ s.size; rw [hsz1]; simp),
    hs1Heap, hdisRF, by rw [hkR, houtKeys]; ext x; simp, List.nodup_reverse.mpr houtNd,
    htRet.symm ▸ packet10_of_reverse hout hspR hpresR,
    by simp [t, Store.put], by simp [t, s3, s2, Store.put, hs1Stk],
    by simp [t, s3, s2, Store.put, hs1Node], by simp [t, s3, s2, Store.put, hs1Nil],
    by simp [t, s3, s2, Store.put, hs1Done]⟩

/-- Mode `3 (CHECK)`: executes density test `|V(c)| + 3|X| < 2|V(u)|`, branching to `EXTRACT (4)`
with `rPend := u[2]` if violated, or `RETURN (1)` if satisfied. Zero allocations! -/
theorem check_step (M : PhysMerger) {uNode cNode xNode : ℕ} {uRow cRow xRow : Fin 10 → Word}
    {uLen cLen xLen : ℕ} {uHead : Word}
    {s : Store (Regs M) 10}
    (huLk : s.heap.lookup uNode = some uRow) (hcLk : s.heap.lookup cNode = some cRow)
    (hxLk : s.heap.lookup xNode = some xRow)
    (hu1 : uRow 1 = .scalar uLen) (hu2 : uRow 2 = uHead)
    (hu3 : uRow 3 = .ptr cNode) (hu4 : uRow 4 = .ptr xNode)
    (hc1 : cRow 1 = .scalar cLen) (hx1 : xRow 1 = .scalar xLen)
    (hmode : s.reg (rMode M) = .scalar 3) (hnode : s.reg (rNode M) = .ptr uNode)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ t,
      LoopRunsTo (engine M) s t 40 s.size ∧
      t.heap = s.heap ∧
      t.reg (rMode M) = .scalar (if cLen + 3 * xLen < 2 * uLen then 4 else 1) ∧
      (cLen + 3 * xLen < 2 * uLen → t.reg (rPend M) = uHead) ∧
      t.reg (rStk M) = s.reg (rStk M) ∧ t.reg (rNode M) = .ptr uNode ∧
      t.reg (rRet M) = s.reg (rRet M) ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let s0 := s.put (rA0 M) (.scalar 3)
  have p1 := rRead_runs s0 (rNode M) 1 (rA0 M) (by simp [s0, Store.put, hnode]) huLk
  let s1 := s0.put (rA0 M) (.scalar uLen)
  have hp1 : s0.put (rA0 M) (uRow 1) = s1 := by simp [s1, hu1]
  rw [hp1] at p1
  have p2 := rRead_runs s1 (rNode M) 3 (rA1 M) (by simp [s1, s0, Store.put, hnode]) huLk
  let s2 := s1.put (rA1 M) (.ptr cNode)
  have hp2 : s1.put (rA1 M) (uRow 3) = s2 := by simp [s2, hu3]
  rw [hp2] at p2
  have p3 := rRead_runs s2 (rNode M) 4 (rA2 M) (by simp [s2, s1, s0, Store.put, hnode]) huLk
  let s3 := s2.put (rA2 M) (.ptr xNode)
  have hp3 : s2.put (rA2 M) (uRow 4) = s3 := by simp [s3, hu4]
  rw [hp3] at p3
  have p4 := rRead_runs s3 (rA1 M) 1 (rA3 M) (by simp [s3, s2, Store.put]) hcLk
  let s4 := s3.put (rA3 M) (.scalar cLen)
  have hp4 : s3.put (rA3 M) (cRow 1) = s4 := by simp [s4, hc1]
  rw [hp4] at p4
  have p5 := rRead_runs s4 (rA2 M) 1 (rA4 M) (by simp [s4, s3, Store.put]) hxLk
  let s5 := s4.put (rA4 M) (.scalar xLen)
  have hp5 : s4.put (rA4 M) (xRow 1) = s5 := by simp [s5, hx1]
  rw [hp5] at p5
  have p6 := rConst_runs s5 3 (rA5 M); let s6 := s5.put (rA5 M) (.scalar 3)
  have p7 := rArith_runs s6 .mul (rA5 M) (rA4 M) (rA4 M) (vx := (3 : ℝ)) (vy := (xLen : ℝ))
    (by simp [s6, Store.put]) (by simp [s6, s5, Store.put])
  let s7 := s6.put (rA4 M) (.scalar ((3 : ℝ) * (xLen : ℝ)))
  have p8 := rArith_runs s7 .add (rA3 M) (rA4 M) (rA3 M) (vx := (cLen : ℝ)) (vy := (3 : ℝ) * (xLen : ℝ))
    (by simp [s7, s6, s5, s4, Store.put]) (by simp [s7, Store.put])
  let s8 := s7.put (rA3 M) (.scalar ((cLen : ℝ) + (3 : ℝ) * (xLen : ℝ)))
  have p9 := rConst_runs s8 2 (rA5 M); let s9 := s8.put (rA5 M) (.scalar 2)
  have p10 := rArith_runs s9 .mul (rA5 M) (rA0 M) (rA0 M) (vx := (2 : ℝ)) (vy := (uLen : ℝ))
    (by simp [s9, Store.put]) (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put])
  let s10 := s9.put (rA0 M) (.scalar ((2 : ℝ) * (uLen : ℝ)))
  have hcastIff : ((cLen : ℝ) + (3 : ℝ) * (xLen : ℝ) < (2 : ℝ) * (uLen : ℝ)) ↔ (cLen + 3 * xLen < 2 * uLen) := by
    exact_mod_cast Iff.rfl
  by_cases hlt : cLen + 3 * xLen < 2 * uLen
  · have hltR : (cLen : ℝ) + (3 : ℝ) * (xLen : ℝ) < (2 : ℝ) * (uLen : ℝ) := hcastIff.mpr hlt
    have b1 := rRead_runs s10 (rNode M) 2 (rPend M)
      (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnode]) huLk
    let s11 := s10.put (rPend M) uHead
    have hb1 : s10.put (rPend M) (uRow 2) = s11 := by simp [s11, hu2]
    rw [hb1] at b1
    have b2 := rConst_runs s11 4 (rMode M); let t := s11.put (rMode M) (.scalar 4)
    have hbr := seqList_pair_le (p := s.size) (rNil M) (b1.mono le_rfl (by change s.size ≤ _; omega))
      (b2.mono le_rfl (by change s.size ≤ _; omega))
    have p11 := ifLt_runs (s := s10) (P := seqList (rNil M) [rRead (rNode M) 2 (rPend M), rConst 4 (rMode M)])
      (Q := rConst 1 (rMode M))
      (x := rA3 M) (y := rA0 M) (vx := (cLen : ℝ) + (3 : ℝ) * (xLen : ℝ)) (vy := (2 : ℝ) * (uLen : ℝ))
      (by simp [s10, s9, s8, Store.put]) (by simp [s10, Store.put])
      (by simp only [decide_eq_true hltR, ↓reduceIte]; exact hbr)
    have hchk : (checkStep M).Runs s0 t 24 s.size := by
      have c : (checkStep M).Runs s0 t _ s.size :=
        seqList_cons_le (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p3.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p4.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p5.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p6.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p7.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p8.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p9.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_pair_le (rNil M) (p10.mono le_rfl (by change s.size ≤ _; omega))
          (p11.mono le_rfl (by change max s.size s.size ≤ _; simp)))))))))))
      exact c.mono (by omega) le_rfl
    have hstep := dispatch_mode3 hmode hdone hchk
    exact ⟨t, hstep.mono (by omega) (by change max (max s.size s.size) s.size ≤ s.size; simp),
      rfl, by simp [t, Store.put, hlt], fun _ => by simp [t, s11, Store.put],
      by simp [t, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put],
      by simp [t, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnode],
      by simp [t, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put],
      by simp [t, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil],
      by simp [t, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hdone]⟩
  · have hnltR : ¬ ((cLen : ℝ) + (3 : ℝ) * (xLen : ℝ) < (2 : ℝ) * (uLen : ℝ)) := fun h => hlt (hcastIff.mp h)
    have b1 := rConst_runs s10 1 (rMode M); let t := s10.put (rMode M) (.scalar 1)
    have p11 := ifLt_runs (s := s10) (P := seqList (rNil M) [rRead (rNode M) 2 (rPend M), rConst 4 (rMode M)])
      (Q := rConst 1 (rMode M))
      (x := rA3 M) (y := rA0 M) (vx := (cLen : ℝ) + (3 : ℝ) * (xLen : ℝ)) (vy := (2 : ℝ) * (uLen : ℝ))
      (by simp [s10, s9, s8, Store.put]) (by simp [s10, Store.put])
      (by simp only [decide_eq_false hnltR, Bool.false_eq_true, ↓reduceIte]; exact b1)
    have hchk : (checkStep M).Runs s0 t 24 s.size := by
      have c : (checkStep M).Runs s0 t _ s.size :=
        seqList_cons_le (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p3.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p4.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p5.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p6.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p7.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p8.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_cons_le (rNil M) (p9.mono le_rfl (by change s.size ≤ _; omega))
        (seqList_pair_le (rNil M) (p10.mono le_rfl (by change s.size ≤ _; omega))
          (p11.mono le_rfl (by change max s.size s.size ≤ _; simp)))))))))))
      exact c.mono (by omega) le_rfl
    have hstep := dispatch_mode3 hmode hdone hchk
    exact ⟨t, hstep.mono (by omega) (by change max (max s.size s.size) s.size ≤ s.size; simp),
      rfl, by simp [t, Store.put, hlt], fun h => (hlt h).elim,
      by simp [t, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put],
      by simp [t, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnode],
      by simp [t, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put],
      by simp [t, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil],
      by simp [t, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hdone]⟩

/-- Mode `2 (CLEAN)` when head `(oa, q)` of `rPend` is dead (`bRow 3 = .scalar 1`):
frees `oa`, detaches `e_u = b[8]` from its child, updates `below[7] := nil`, sets `b[8] := below`,
allocates a `WAIT_FORK` frame `frAddr` saving `(restPend, rOut)`, and descends (`mode = 0`).
Crucially peak space is `≤ s.size` because `oa` is freed BEFORE `frAddr` is allocated! -/
theorem cleanDead_step (M : PhysMerger) {d : Directory} {isProper : Bool} {fl fr : Form} {l r : TNode M}
    {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode leftNode rightNode eU b oa : ℕ} {above topL topR : ℕ → Option ℕ}
    {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR headOpt : Option ℕ}
    {lh rh entryRows pendRows baseRows frame : Rows 10} {entries : List (ℕ × Point)}
    {q : Point} {restPts : List Point} {restAddrs : List ℕ} {bRow : Fin 10 → Word}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hDll : DLL (fun q_ n p_ =>
      let b_ := (TNode.fork l r dir loc phiM ownM).handleOf q_
      let sd := decide (q_ ∈ vertexFinset r.pts)
      let bel := if sd then topR b_ else topL b_
      locEntryRow b_ n p_ (loc.locate q_) forkNode sd bel (above b_)) entryRows none headOpt entries)
    (hL : TreeRep M fl l leftNode (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) topL leafL headL lh)
    (hR : TreeRep M fr r rightNode (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) topR leafR headR rh)
    (heMem : (eU, q) ∈ entries) (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf q) (hdEq : d.base q = b)
    (hpktP : Packet10 d pendRows (.ptr oa) (q :: restPts) (oa :: restAddrs))
    (hpendKeys : pendRows.keys = (oa :: restAddrs).toFinset) (hpendNd : (oa :: restAddrs).Nodup)
    (hbLk : baseRows.lookup b = some bRow) (hbDead : bRow 3 = .scalar 1) (hbTop : bRow 8 = .ptr eU)
    (hDisLR : lh.Disjoint rh) (hDisML : ownM.Disjoint lh) (hDisMR : ownM.Disjoint rh)
    (hDisEL : entryRows.Disjoint lh) (hDisER : entryRows.Disjoint rh)
    (hNotIn : forkNode ∉ entryRows ∪ ownM ∪ lh ∪ rh)
    {th : Rows 10} (hthEq : th = (entryRows ∪ ownM ∪ lh ∪ rh).insert forkNode (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir))
    (hdisTP : th.Disjoint pendRows) (hdisTB : th.Disjoint baseRows) (hdisTF : th.Disjoint frame)
    (hdisPB : pendRows.Disjoint baseRows) (hdisPF : pendRows.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th ∪ pendRows ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 2) (hnode : s.reg (rNode M) = .ptr forkNode)
    (hpendR : s.reg (rPend M) = .ptr oa)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    let side := decide (q ∈ vertexFinset r.pts)
    let below := if side then topR b else topL b
    let cNode := if side then rightNode else leftNode
    ∃ (t : Store (Regs M) 10) (frAddr : ℕ) (entryRows1 lh1 rh1 pendRows' baseRows1 : Rows 10),
      LoopRunsTo (engine M) s t 75 s.size ∧
      let th1 := (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode
        (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir)
      frAddr ∉ (th1 ∪ pendRows' ∪ baseRows1 ∪ frame).keys ∧
      t.heap = th1 ∪ pendRows' ∪ baseRows1 ∪ frame.insert frAddr (waitForkRow (s.reg (rStk M)) forkNode eU (optPtr restAddrs.head?) (s.reg (rOut M))) ∧
      entryRows1.keys = entryRows.keys ∧ lh1.keys = lh.keys ∧ rh1.keys = rh.keys ∧ baseRows1.keys = baseRows.keys ∧
      pendRows'.keys = restAddrs.toFinset ∧ restAddrs.Nodup ∧
      Packet10 d pendRows' (optPtr restAddrs.head?) restPts restAddrs ∧
      (∀ k, k ≠ eU → entryRows1.lookup k = entryRows.lookup k) ∧
      (∀ row, entryRows.lookup eU = some row → entryRows1.lookup eU = some (Function.update row 6 .nil)) ∧
      (if side = false then
        lh1 = updField lh (topL b) 7 .nil ∧ rh1 = rh ∧
        TreeRep M fl l leftNode (Function.update (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topL leafL headL lh1
      else
        lh1 = lh ∧ rh1 = updField rh (topR b) 7 .nil ∧
        TreeRep M fr r rightNode (Function.update (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topR leafR headR rh1) ∧
      (∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k) ∧
      baseRows1.lookup b = some (Function.update bRow 8 (optPtr below)) ∧
      t.reg (rMode M) = .scalar 0 ∧ t.reg (rStk M) = .ptr frAddr ∧
      t.reg (rNode M) = .ptr cNode ∧ t.reg (rBase M) = .ptr b ∧
      t.reg (rLoc M) = optPtr below ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let t0 : TNode M := .fork l r dir loc phiM ownM
  let fRow := forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir
  let side := decide (q ∈ vertexFinset r.pts)
  let below := if side then topR b else topL b
  let cNode := if side then rightNode else leftNode
  have ⟨hvL, hvR, _, _, _⟩ := hv
  obtain ⟨_, oRow, hoLk, ho0, htailP⟩ := hpktP
  obtain ⟨hoaNotR, hndR⟩ := List.nodup_cons.mp hpendNd
  have ho1 : oRow 1 = optPtr restAddrs.head? := packet10_head_eq htailP
  have hoaInP : oa ∈ pendRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hoLk)
  have hoaNotT : oa ∉ th := fun m => hdisTP oa m hoaInP
  have hoaNotB : oa ∉ baseRows := fun m => hdisPB oa hoaInP m
  have hoaNotF : oa ∉ frame := fun m => hdisPF oa hoaInP m
  have hbInB : b ∈ baseRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hbLk)
  have hbNotT : b ∉ th := fun m => hdisTB b m hbInB
  have hbNotP : b ∉ pendRows := fun m => hdisPB b m hbInB
  have hbNotF : b ∉ frame := fun m => hdisBF b hbInB m
  have hpU : q ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem heMem
  have hpV : q ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hpU)
  have heInE : eU ∈ entryRows := Finmap.mem_keys.mp (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem heMem))
  obtain ⟨eRow, hlkE⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heInE)
  obtain ⟨q2, cN, cP, hmem2, heRowEq, _, _⟩ := hDll.lookup_mem hlkE
  have hq2Eq : q2 = q := by
    obtain ⟨_, hndE, _, _⟩ := DLL_iff.mp hDll
    obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem heMem
    obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hmem2
    have hinj := List.nodup_iff_injective_getElem.mp hndE
    have hfin : (⟨i1, by simpa using hi1⟩ : Fin (entries.map Prod.fst).length) = ⟨i2, by simpa using hi2⟩ :=
      hinj (by simp [h1, h2])
    have := congrArg Fin.val hfin; dsimp at this; subst this
    exact (Prod.mk.inj (h2.symm.trans h1)).2
  subst q2
  have heNeF : eU ≠ forkNode := fun eq => hNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE))))))
  have hlkOS : s.heap.lookup oa = some oRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hoaInP)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hoaInP)), Finmap.lookup_union_right hoaNotT, hoLk]
  have hlkBS : s.heap.lookup b = some bRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)),
      Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hbNotT hbNotP), hbLk]
  -- Steps 0..4: inspect pending cell `oa`, confirm dead (`bRow 3 = 1 ≠ nil`)
  let s0 := s.put (rA0 M) (.scalar 2)
  have hneP : s0.reg (rPend M) ≠ s0.reg (rNil M) := by simp [s0, Store.put, hpendR, hnil]
  have p1 := rCopy_runs s0 (rPend M) (rA0 M); let s1 := s0.put (rA0 M) (.ptr oa)
  have hp1 : s0.put (rA0 M) (s0.reg (rPend M)) = s1 := by simp [s1, s0, Store.put, hpendR]
  rw [hp1] at p1
  have p2 := rRead_runs s1 (rA0 M) 1 (rPend M) (by simp [s1, Store.put]) hlkOS
  let s2 := s1.put (rPend M) (optPtr restAddrs.head?)
  have hp2 : s1.put (rPend M) (oRow 1) = s2 := by simp [s2, ho1]
  rw [hp2] at p2
  have p3 := rRead_runs s2 (rA0 M) 0 (rA1 M) (by simp [s2, s1, Store.put]) hlkOS
  let s3 := s2.put (rA1 M) (.ptr b)
  have hp3 : s2.put (rA1 M) (oRow 0) = s3 := by simp [s3, ho0, hdEq]
  rw [hp3] at p3
  have p4 := rRead_runs s3 (rA1 M) 3 (rA2 M) (by simp [s3, Store.put]) hlkBS
  let s4 := s3.put (rA2 M) (.scalar 1)
  have hp4 : s3.put (rA2 M) (bRow 3) = s4 := by simp [s4, hbDead]
  rw [hp4] at p4
  have hneDead : s4.reg (rA2 M) ≠ s4.reg (rNil M) := by simp [s4, s3, s2, s1, s0, Store.put, hnil]
  -- Dead branch step 1: free `oa` from `pendRows`!
  let pendRows' := pendRows.erase oa
  have hkP' : pendRows'.keys = restAddrs.toFinset := by
    rw [Finmap.keys_erase, hpendKeys, List.toFinset_cons, Finset.erase_insert (by simpa using hoaNotR)]
  have hdisTP' : th.Disjoint pendRows' := fun k ht hp => hdisTP k ht (Finmap.mem_erase.mp hp).2
  have hdisP'B : pendRows'.Disjoint baseRows := fun k hp hb => hdisPB k (Finmap.mem_erase.mp hp).2 hb
  have hdisP'F : pendRows'.Disjoint frame := fun k hp hf => hdisPF k (Finmap.mem_erase.mp hp).2 hf
  have q1 := rFree_runs s4 (rA0 M) (by simp [s4, s3, s2, s1, Store.put]) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkOS))
  have hq1h : s4.heap.erase oa = th ∪ pendRows' ∪ baseRows ∪ frame := by
    change s.heap.erase oa = _
    rw [hheap, rows_erase_union hoaNotF, rows_erase_union hoaNotB]
    congr 2; rw [rows_union_comm hdisTP, rows_erase_union hoaNotT, rows_union_comm (rows_disjoint_comm hdisTP')]
  rw [hq1h] at q1
  let s5 : Store (Regs M) 10 := ⟨s4.reg, th ∪ pendRows' ∪ baseRows ∪ frame⟩
  have hsz5 : s5.size + 1 = s.size := by
    simp only [Store.size, s5]; rw [← hq1h]
    exact keys_erase_card_of_mem (Finmap.mem_of_lookup_eq_some hlkOS)
  -- Steps 2–4: read `eU := b[8]`, read `side := eU[5]`, read `below := eU[6]`
  have hlkB5 : s5.heap.lookup b = some bRow := by
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)),
      Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hbNotT (fun mp => hbNotP (Finmap.mem_erase.mp mp).2)), hbLk]
  have hlkE5 : s5.heap.lookup eU = some eRow := by
    have heInT : eU ∈ th := hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))))))
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInT)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heInT)), Finmap.lookup_union_left heInT,
      hthEq, Finmap.lookup_insert_of_ne _ heNeF,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heInE)), Finmap.lookup_union_left heInE, hlkE]
  have q2 := rRead_runs s5 (rA1 M) 8 (rA2 M) (by simp [s5, s4, s3, Store.put]) hlkB5
  let s6 := s5.put (rA2 M) (.ptr eU)
  have hq2 : s5.put (rA2 M) (bRow 8) = s6 := by simp [s6, hbTop]
  rw [hq2] at q2
  have q3 := rRead_runs s6 (rA2 M) 5 (rA3 M) (by simp [s6, Store.put]) hlkE5
  let s7 := s6.put (rA3 M) (.scalar (if side then 1 else 0))
  have hq3 : s6.put (rA3 M) (eRow 5) = s7 := by simp [s7, heRowEq, locEntryRow, mkRow, side]
  rw [hq3] at q3
  have q4 := rRead_runs s7 (rA2 M) 6 (rA4 M) (by simp [s7, s6, Store.put]) hlkE5
  let s8 := s7.put (rA4 M) (optPtr below)
  have hq4 : s7.put (rA4 M) (eRow 6) = s8 := by simp [s8, heRowEq, locEntryRow, mkRow, side, below, hbEq]
  rw [hq4] at q4
  -- Step 5: write `eU[6] := nil`
  let entryRows1 := entryRows.insert eU (Function.update eRow 6 .nil)
  have hkE1 : entryRows1.keys = entryRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr heInE)]
  let thE1 := (entryRows1 ∪ ownM ∪ lh ∪ rh).insert forkNode fRow
  have hkThE1 : thE1.keys = th.keys := by rw [hthEq]; simp [thE1, keys_insert_eq, Finmap.keys_union, hkE1]
  have q5 := rWrite_runs s8 (rA2 M) 6 (rNil M) (by simp [s8, s7, s6, Store.put]) hlkE5
  have hq5h : s8.heap.insert eU (Function.update eRow 6 (s8.reg (rNil M))) = thE1 ∪ pendRows' ∪ baseRows ∪ frame := by
    have hrN : s8.reg (rNil M) = .nil := by simp [s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil]
    have heInT : eU ∈ th := hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))))))
    have heNotP' : eU ∉ pendRows' := fun m => hdisTP' eU heInT m
    have heNotB : eU ∉ baseRows := fun m => hdisTB eU heInT m
    have heNotF : eU ∉ frame := fun m => hdisTF eU heInT m
    change (th ∪ pendRows' ∪ baseRows ∪ frame).insert eU _ = _
    rw [hrN, rows_insert_union heNotF, rows_insert_union heNotB, rows_insert_union heNotP']; congr 3
    rw [hthEq]; apply Finmap.ext_lookup; intro k
    by_cases ek : k = eU
    · subst k
      have hm1 : eU ∈ entryRows1 := Finmap.mem_insert.mpr (.inl rfl)
      rw [Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ heNeF,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm1)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hm1)), Finmap.lookup_union_left hm1, Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ ek]
      by_cases ef : k = forkNode
      · subst k; rw [Finmap.lookup_insert, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ ef, Finmap.lookup_insert_of_ne _ ef]
        by_cases h1 : k ∈ entryRows
        · have h1' : k ∈ entryRows1 := Finmap.mem_insert.mpr (.inr h1)
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1')))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1')), Finmap.lookup_union_left h1',
            Finmap.lookup_insert_of_ne _ ek]
        · have h1' : k ∉ entryRows1 := fun m => (Finmap.mem_insert.mp m).elim ek h1
          by_cases h2 : k ∈ ownM
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1']
          · by_cases h3 : k ∈ lh
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1' h2)]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1' h2) h3)]
  rw [hq5h] at q5
  let s9 : Store (Regs M) 10 := ⟨s8.reg, thE1 ∪ pendRows' ∪ baseRows ∪ frame⟩
  have hsz9 : s9.size = s5.size := by simp only [Store.size, s9]; rw [← hq5h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkE5)
  -- Step 6: if `below ≠ nil` then `below[7] := nil`
  let lh1 := if side = false then updField lh (topL b) 7 .nil else lh
  let rh1 := if side = true then updField rh (topR b) 7 .nil else rh
  let th1 := (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode fRow
  have hBelIn : ∀ a, below = some a → a ∈ thE1 := by
    intro a ha; dsimp only [below] at ha
    cases hs : side with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha
      exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hL.topIn_mem b a ha)))))))
    | true =>
      simp only [hs, ↓reduceIte] at ha
      exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hR.topIn_mem b a ha)))))
  have hSideUpdate : lh1.keys = lh.keys ∧ rh1.keys = rh.keys ∧
      updField thE1 below 7 .nil = th1 ∧
      (if side = false then
        lh1 = updField lh (topL b) 7 .nil ∧ rh1 = rh ∧
        TreeRep M fl l leftNode (Function.update (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => t0.handleOf eq_.2 == x)).map Prod.fst else none) b none) topL leafL headL lh1
      else
        lh1 = lh ∧ rh1 = updField rh (topR b) 7 .nil ∧
        TreeRep M fr r rightNode (Function.update (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => t0.handleOf eq_.2 == x)).map Prod.fst else none) b none) topR leafR headR rh1) := by
    have hNotIn1 : forkNode ∉ entryRows1 ∪ ownM ∪ lh ∪ rh := fun m => by
      apply hNotIn; rw [← Finmap.mem_keys] at m ⊢; simp only [Finmap.keys_union, hkE1] at m ⊢; exact m
    have hDisE1L : entryRows1.Disjoint lh := by rw [rows_disjoint_iff_keys, hkE1, ← rows_disjoint_iff_keys]; exact hDisEL
    have hDisE1R : entryRows1.Disjoint rh := by rw [rows_disjoint_iff_keys, hkE1, ← rows_disjoint_iff_keys]; exact hDisER
    cases hs : side with
    | false =>
      have hpRnot : q ∉ vertexFinset r.pts := of_decide_eq_false hs
      have hpL : q ∈ vertexFinset l.pts := (Finset.mem_union.mp (vertices_union_subset l.pts r.pts hpV)).resolve_right hpRnot
      have hbL : l.handleOf q = b := by
        have hm := TNode.handleOf_mem (t := l) (upperVertices_subset _ (mem_vertexFinset.mp hpL))
        exact (hv.handleOf_eq (by simpa [TNode.pts_fork] using hpV) (Finset.mem_union_left _ hm)).trans hbEq.symm
      obtain ⟨hk1, htr1⟩ := hL.update_above hvL hpL none
      rw [hbL] at hk1 htr1
      have hlh1Eq : lh1 = updField lh (topL b) 7 .nil := by simp [lh1, hs]
      have hrh1Eq : rh1 = rh := by simp [rh1, hs]
      simp only [below, hs, ↓reduceIte, Bool.false_eq_true]
      refine ⟨hlh1Eq ▸ hk1, hrh1Eq ▸ rfl, ?_, hlh1Eq, hrh1Eq, hlh1Eq ▸ htr1⟩
      cases htl : topL b with
      | none => simp [thE1, th1, lh1, rh1, hs, htl]
      | some a =>
        have haL : a ∈ lh := Finmap.mem_keys.mp (hL.topIn_mem b a htl)
        have hneAF : a ≠ forkNode := fun eq => hNotIn1 (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr haL))))
        have haNotE1M : a ∉ entryRows1 ∪ ownM := fun m => (Finmap.mem_union.mp m).elim (fun m1 => hDisE1L a m1 haL) (fun m2 => hDisML a m2 haL)
        obtain ⟨ra, hlka⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr haL)
        have hlkaFull : thE1.lookup a = some ra := by
          rw [Finmap.lookup_insert_of_ne _ hneAF, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haL)),
            Finmap.lookup_union_right haNotE1M, hlka]
        simp only [updField, hlkaFull, th1, lh1, rh1, hs, ↓reduceIte, Bool.false_eq_true, htl, hlka]
        apply Finmap.ext_lookup; intro k
        by_cases ef : k = forkNode
        · subst k; rw [Finmap.lookup_insert_of_ne _ hneAF.symm, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ ef]
          by_cases ea : k = a
          · subst k
            have haL' : a ∈ lh.insert a (Function.update ra 7 .nil) := Finmap.mem_insert.mpr (.inl rfl)
            rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haL')),
              Finmap.lookup_union_right haNotE1M, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ea, Finmap.lookup_insert_of_ne _ ef]
            by_cases h1 : k ∈ entryRows1 ∪ ownM
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
            · by_cases h2 : k ∈ lh
              · have h2' : k ∈ lh.insert a (Function.update ra 7 .nil) := Finmap.mem_insert.mpr (.inr h2)
                rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2')), Finmap.lookup_union_right h1,
                  Finmap.lookup_insert_of_ne _ ea]
              · have h2' : k ∉ lh.insert a (Function.update ra 7 .nil) := fun m => (Finmap.mem_insert.mp m).elim ea h2
                rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2')]
    | true =>
      have hpR : q ∈ vertexFinset r.pts := of_decide_eq_true hs
      have hbR : r.handleOf q = b := by
        have hm := TNode.handleOf_mem (t := r) (upperVertices_subset _ (mem_vertexFinset.mp hpR))
        exact (hv.handleOf_eq (by simpa [TNode.pts_fork] using hpV) (Finset.mem_union_right _ hm)).trans hbEq.symm
      obtain ⟨hk1, htr1⟩ := hR.update_above hvR hpR none
      rw [hbR] at hk1 htr1
      have hlh1Eq : lh1 = lh := by simp [lh1, hs]
      have hrh1Eq : rh1 = updField rh (topR b) 7 .nil := by simp [rh1, hs]
      simp only [below, hs, ↓reduceIte, Bool.true_eq_false]
      refine ⟨hlh1Eq ▸ rfl, hrh1Eq ▸ hk1, ?_, hlh1Eq, hrh1Eq, hrh1Eq ▸ htr1⟩
      cases htr : topR b with
      | none => simp [thE1, th1, lh1, rh1, hs, htr]
      | some a =>
        have haR : a ∈ rh := Finmap.mem_keys.mp (hR.topIn_mem b a htr)
        have hneAF : a ≠ forkNode := fun eq => hNotIn1 (eq ▸ Finmap.mem_union.mpr (.inr haR))
        have haNotPre : a ∉ entryRows1 ∪ ownM ∪ lh := fun m =>
          (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => hDisE1R a m3 haR) (fun m3 => hDisMR a m3 haR)) (fun m2 => hDisLR a m2 haR)
        obtain ⟨ra, hlka⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr haR)
        have hlkaFull : thE1.lookup a = some ra := by
          rw [Finmap.lookup_insert_of_ne _ hneAF, Finmap.lookup_union_right haNotPre, hlka]
        simp only [updField, hlkaFull, th1, lh1, rh1, hs, ↓reduceIte, Bool.true_eq_false, htr, hlka]
        apply Finmap.ext_lookup; intro k
        by_cases ef : k = forkNode
        · subst k; rw [Finmap.lookup_insert_of_ne _ hneAF.symm, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ ef]
          by_cases ea : k = a
          · subst k; rw [Finmap.lookup_insert, Finmap.lookup_union_right haNotPre, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ea, Finmap.lookup_insert_of_ne _ ef]
            by_cases h1 : k ∈ entryRows1 ∪ ownM ∪ lh
            · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left h1]
            · rw [Finmap.lookup_union_right h1, Finmap.lookup_union_right h1, Finmap.lookup_insert_of_ne _ ea]
  obtain ⟨hkL1, hkR1, hupdTh, hSideTr⟩ := hSideUpdate
  have hkTh1 : th1.keys = th.keys := by rw [hthEq]; simp [th1, keys_insert_eq, Finmap.keys_union, hkE1, hkL1, hkR1]
  have hdisThE1P' : thE1.Disjoint pendRows' := by rw [rows_disjoint_iff_keys, hkThE1, ← rows_disjoint_iff_keys]; exact hdisTP'
  have hdisThE1B : thE1.Disjoint baseRows := by rw [rows_disjoint_iff_keys, hkThE1, ← rows_disjoint_iff_keys]; exact hdisTB
  have hdisThE1F : thE1.Disjoint frame := by rw [rows_disjoint_iff_keys, hkThE1, ← rows_disjoint_iff_keys]; exact hdisTF
  have q6 := ifEq_nil_write_runs (s := s9) (rPtr := rA4 M) (rVal := rNil M) (f := 7) (optA := below)
    (by simp [s9, s8, Store.put]) (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil])
    (fun a ha => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (hBelIn a ha)))))))
  have hq6h : updField s9.heap below 7 (s9.reg (rNil M)) = th1 ∪ pendRows' ∪ baseRows ∪ frame := by
    have hrN : s9.reg (rNil M) = .nil := by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil]
    change updField (thE1 ∪ pendRows' ∪ baseRows ∪ frame) below 7 _ = _
    rw [hrN,
      updField_union_left 7 .nil (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisThE1F, hdisP'F⟩, hdisBF⟩)
        (fun a ha => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (hBelIn a ha))))),
      updField_union_left 7 .nil (rows_disjoint_union_left.mpr ⟨hdisThE1B, hdisP'B⟩)
        (fun a ha => Finmap.mem_union.mpr (.inl (hBelIn a ha))),
      updField_union_left 7 .nil hdisThE1P' hBelIn, hupdTh]
  rw [hq6h] at q6
  let s10 : Store (Regs M) 10 := ⟨s8.reg, th1 ∪ pendRows' ∪ baseRows ∪ frame⟩
  have hsz10 : s10.size = s5.size := by simp only [Store.size, s10, ← hq6h, updField_keys]; exact hsz9
  -- Step 7: write `b[8] := below`
  have hbNotT1 : b ∉ th1 := fun m => hbNotT (Finmap.mem_keys.mp (hkTh1 ▸ Finmap.mem_keys.mpr m))
  have hbNotP' : b ∉ pendRows' := fun m => hbNotP (Finmap.mem_erase.mp m).2
  have hlkB10 : s10.heap.lookup b = some bRow := by
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)),
      Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hbNotT1 hbNotP'), hbLk]
  have q7 := rWrite_runs s10 (rA1 M) 8 (rA4 M) (by simp [s10, s8, s7, s6, s5, s4, s3, Store.put]) hlkB10
  let baseRows1 := baseRows.insert b (Function.update bRow 8 (optPtr below))
  have hkB1 : baseRows1.keys = baseRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
  have hq7h : s10.heap.insert b (Function.update bRow 8 (s10.reg (rA4 M))) = th1 ∪ pendRows' ∪ baseRows1 ∪ frame := by
    have hr4 : s10.reg (rA4 M) = optPtr below := by simp [s10, s8, Store.put]
    change (th1 ∪ pendRows' ∪ baseRows ∪ frame).insert b _ = _
    rw [hr4, rows_insert_union hbNotF, rows_insert_union_right (fun m => (Finmap.mem_union.mp m).elim hbNotT1 hbNotP')]
  rw [hq7h] at q7
  let s11 : Store (Regs M) 10 := ⟨s8.reg, th1 ∪ pendRows' ∪ baseRows1 ∪ frame⟩
  have hsz11 : s11.size = s5.size := by
    have : s11.heap.keys.card = s10.heap.keys.card := by simp only [s11]; rw [← hq7h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB10)
    exact this.trans hsz10
  -- Steps 8–9: choose child `cNode` into `rA5`
  have q8 := rConst_runs s11 0 (rA6 M); let s12 := s11.put (rA6 M) (.scalar 0)
  have hlkF12 : s12.heap.lookup forkNode = some fRow := by
    change (th1 ∪ pendRows' ∪ baseRows1 ∪ frame).lookup forkNode = _
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have q9 : (ifEq (rA3 M) (rA6 M) (rRead (rNode M) 3 (rA5 M)) (rRead (rNode M) 4 (rA5 M))).Runs s12
      (s12.put (rA5 M) (.ptr cNode)) 2 s5.size := by
    cases hs : side with
    | false =>
      have heq : s12.reg (rA3 M) = s12.reg (rA6 M) := by simp [s12, s11, s8, s7, Store.put, hs]
      have r := rRead_runs s12 (rNode M) 3 (rA5 M) (by simp [s12, s11, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnode]) hlkF12
      have hr : s12.put (rA5 M) (fRow 3) = s12.put (rA5 M) (.ptr cNode) := by simp [fRow, forkNodeRow, mkRow, cNode, hs]
      rw [hr] at r
      exact (ifEq_true heq r).mono (by omega) (by change max s11.size s11.size ≤ _; rw [hsz11]; simp)
    | true =>
      have hne : s12.reg (rA3 M) ≠ s12.reg (rA6 M) := by simp [s12, s11, s8, s7, Store.put, hs]
      have r := rRead_runs s12 (rNode M) 4 (rA5 M) (by simp [s12, s11, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnode]) hlkF12
      have hr : s12.put (rA5 M) (fRow 4) = s12.put (rA5 M) (.ptr cNode) := by simp [fRow, forkNodeRow, mkRow, cNode, hs]
      rw [hr] at r
      exact (ifEq_false hne r).mono (by omega) (by change max s11.size s11.size ≤ _; rw [hsz11]; simp)
  let s13 := s12.put (rA5 M) (.ptr cNode)
  -- Steps 10–17: allocate `WAIT_FORK` frame `frAddr` (size returns from `s.size - 1` to `s.size`!)
  let frAddr := s13.heap.keys.sup Nat.succ
  have hfrFresh13 : frAddr ∉ s13.heap.keys := fresh_notMem s13.heap
  have hfrFresh : frAddr ∉ (th1 ∪ pendRows' ∪ baseRows1 ∪ frame).keys := hfrFresh13
  have hfrNotPre : frAddr ∉ th1 ∪ pendRows' ∪ baseRows1 := fun m => hfrFresh (by
    rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr m))
  have q10 := rAlloc_runs s13 (rA6 M)
  let s14 : Store (Regs M) 10 := ⟨Function.update s13.reg (rA6 M) (.ptr frAddr), s13.heap.insert frAddr (fun _ => .nil)⟩
  have hsz14 : s14.size = s.size := by
    simp only [Store.size, s14]; rw [keys_insert_card_of_notMem _ hfrFresh13]
    change s11.size + 1 = s.size; rw [hsz11]; exact hsz5
  have q11 := rConst_runs s14 0 (rA7 M); let s15 := s14.put (rA7 M) (.scalar 0)
  let fr0 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar 0)
  let fr1 := Function.update fr0 1 (s.reg (rStk M))
  let fr2 := Function.update fr1 2 (.ptr forkNode)
  let fr3 := Function.update fr2 3 (.ptr eU)
  let fr4 := Function.update fr3 4 (optPtr restAddrs.head?)
  let frRow := waitForkRow (s.reg (rStk M)) forkNode eU (optPtr restAddrs.head?) (s.reg (rOut M))
  have q12 := rWrite_runs s15 (rA6 M) 0 (rA7 M) (by simp [s15, s14, Store.put]) (Finmap.lookup_insert _)
  have hq12h : s15.heap.insert frAddr (Function.update (fun _ => .nil) 0 (s15.reg (rA7 M))) = s13.heap.insert frAddr fr0 := by
    simp [s15, s14, Store.put, fr0]
  rw [hq12h] at q12
  let s16 : Store (Regs M) 10 := ⟨s15.reg, s13.heap.insert frAddr fr0⟩
  have hsz16 : s16.size = s.size := by simp only [Store.size, s16]; rw [keys_insert_card_of_notMem _ hfrFresh13]; change s11.size + 1 = s.size; rw [hsz11]; exact hsz5
  have q13 := rWrite_runs s16 (rA6 M) 1 (rStk M) (by simp [s16, s15, s14, Store.put]) (Finmap.lookup_insert _)
  have hq13h : s16.heap.insert frAddr (Function.update fr0 1 (s16.reg (rStk M))) = s13.heap.insert frAddr fr1 := by
    have hr : s16.reg (rStk M) = s.reg (rStk M) := by simp [s16, s15, s14, s13, s12, s11, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put]
    rw [hr]; simp [s16, fr1]
  rw [hq13h] at q13
  let s17 : Store (Regs M) 10 := ⟨s15.reg, s13.heap.insert frAddr fr1⟩
  have hsz17 : s17.size = s.size := by simp only [Store.size, s17]; rw [keys_insert_card_of_notMem _ hfrFresh13]; change s11.size + 1 = s.size; rw [hsz11]; exact hsz5
  have q14 := rWrite_runs s17 (rA6 M) 2 (rNode M) (by simp [s17, s15, s14, Store.put]) (Finmap.lookup_insert _)
  have hq14h : s17.heap.insert frAddr (Function.update fr1 2 (s17.reg (rNode M))) = s13.heap.insert frAddr fr2 := by
    have hr : s17.reg (rNode M) = .ptr forkNode := by simp [s17, s15, s14, s13, s12, s11, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnode]
    rw [hr]; simp [s17, fr2]
  rw [hq14h] at q14
  let s18 : Store (Regs M) 10 := ⟨s15.reg, s13.heap.insert frAddr fr2⟩
  have hsz18 : s18.size = s.size := by simp only [Store.size, s18]; rw [keys_insert_card_of_notMem _ hfrFresh13]; change s11.size + 1 = s.size; rw [hsz11]; exact hsz5
  have q15 := rWrite_runs s18 (rA6 M) 3 (rA2 M) (by simp [s18, s15, s14, Store.put]) (Finmap.lookup_insert _)
  have hq15h : s18.heap.insert frAddr (Function.update fr2 3 (s18.reg (rA2 M))) = s13.heap.insert frAddr fr3 := by
    have hr : s18.reg (rA2 M) = .ptr eU := by simp [s18, s15, s14, s13, s12, s11, s8, s7, s6, Store.put]
    rw [hr]; simp [s18, fr3]
  rw [hq15h] at q15
  let s19 : Store (Regs M) 10 := ⟨s15.reg, s13.heap.insert frAddr fr3⟩
  have hsz19 : s19.size = s.size := by simp only [Store.size, s19]; rw [keys_insert_card_of_notMem _ hfrFresh13]; change s11.size + 1 = s.size; rw [hsz11]; exact hsz5
  have q16 := rWrite_runs s19 (rA6 M) 4 (rPend M) (by simp [s19, s15, s14, Store.put]) (Finmap.lookup_insert _)
  have hq16h : s19.heap.insert frAddr (Function.update fr3 4 (s19.reg (rPend M))) = s13.heap.insert frAddr fr4 := by
    have hr : s19.reg (rPend M) = optPtr restAddrs.head? := by simp [s19, s15, s14, s13, s12, s11, s8, s7, s6, s5, s4, s3, s2, Store.put]
    rw [hr]; simp [s19, fr4]
  rw [hq16h] at q16
  let s20 : Store (Regs M) 10 := ⟨s15.reg, s13.heap.insert frAddr fr4⟩
  have hsz20 : s20.size = s.size := by simp only [Store.size, s20]; rw [keys_insert_card_of_notMem _ hfrFresh13]; change s11.size + 1 = s.size; rw [hsz11]; exact hsz5
  have q17 := rWrite_runs s20 (rA6 M) 5 (rOut M) (by simp [s20, s15, s14, Store.put]) (Finmap.lookup_insert _)
  have hfrRowEq : Function.update fr4 5 (s20.reg (rOut M)) = frRow := by
    have hr : s20.reg (rOut M) = s.reg (rOut M) := by simp [s20, s15, s14, s13, s12, s11, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put]
    rw [hr]; funext k; fin_cases k <;> simp [fr4, fr3, fr2, fr1, fr0, frRow, waitForkRow, mkRow]
  have hq17h : s20.heap.insert frAddr (Function.update fr4 5 (s20.reg (rOut M))) = th1 ∪ pendRows' ∪ baseRows1 ∪ frame.insert frAddr frRow := by
    rw [hfrRowEq]; simp only [s20, rows_insert_insert]; exact rows_insert_union_right hfrNotPre
  rw [hq17h] at q17
  let s21 : Store (Regs M) 10 := ⟨s15.reg, th1 ∪ pendRows' ∪ baseRows1 ∪ frame.insert frAddr frRow⟩
  have hsz21 : s21.size = s.size := by
    have : s21.heap.keys.card = s20.heap.keys.card := by simp only [s21]; rw [← hq17h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some (Finmap.lookup_insert _))
    exact this.trans hsz20
  -- Steps 18–22: set `rStk, rNode, rBase, rLoc, rMode`
  have q18 := rCopy_runs s21 (rA6 M) (rStk M); let s22 := s21.put (rStk M) (.ptr frAddr)
  have hq18 : s21.put (rStk M) (s21.reg (rA6 M)) = s22 := by simp [s22, s21, s15, s14, Store.put]
  rw [hq18] at q18
  have q19 := rCopy_runs s22 (rA5 M) (rNode M); let s23 := s22.put (rNode M) (.ptr cNode)
  have hq19 : s22.put (rNode M) (s22.reg (rA5 M)) = s23 := by simp [s23, s22, s21, s15, s14, s13, Store.put]
  rw [hq19] at q19
  have q20 := rCopy_runs s23 (rA1 M) (rBase M); let s24 := s23.put (rBase M) (.ptr b)
  have hq20 : s23.put (rBase M) (s23.reg (rA1 M)) = s24 := by simp [s24, s23, s22, s21, s15, s14, s13, s12, s11, s8, s7, s6, s5, s4, s3, Store.put]
  rw [hq20] at q20
  have q21 := rCopy_runs s24 (rA4 M) (rLoc M); let s25 := s24.put (rLoc M) (optPtr below)
  have hq21 : s24.put (rLoc M) (s24.reg (rA4 M)) = s25 := by simp [s25, s24, s23, s22, s21, s15, s14, s13, s12, s11, s8, Store.put]
  rw [hq21] at q21
  have q22 := rConst_runs s25 0 (rMode M); let t := s25.put (rMode M) (.scalar 0)
  have hdeadBody : (seqList (rNil M) [
      rFree (rA0 M), rRead (rA1 M) 8 (rA2 M), rRead (rA2 M) 5 (rA3 M), rRead (rA2 M) 6 (rA4 M),
      rWrite (rA2 M) 6 (rNil M), ifEq (rA4 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA4 M) 7 (rNil M)),
      rWrite (rA1 M) 8 (rA4 M), rConst 0 (rA6 M),
      ifEq (rA3 M) (rA6 M) (rRead (rNode M) 3 (rA5 M)) (rRead (rNode M) 4 (rA5 M)),
      rAlloc (rA6 M), rConst 0 (rA7 M), rWrite (rA6 M) 0 (rA7 M), rWrite (rA6 M) 1 (rStk M),
      rWrite (rA6 M) 2 (rNode M), rWrite (rA6 M) 3 (rA2 M), rWrite (rA6 M) 4 (rPend M),
      rWrite (rA6 M) 5 (rOut M), rCopy (rA6 M) (rStk M), rCopy (rA5 M) (rNode M),
      rCopy (rA1 M) (rBase M), rCopy (rA4 M) (rLoc M), rConst 0 (rMode M)]).Runs s4 t 48 s.size := by
    have c : (seqList (rNil M) [
        rFree (rA0 M), rRead (rA1 M) 8 (rA2 M), rRead (rA2 M) 5 (rA3 M), rRead (rA2 M) 6 (rA4 M),
        rWrite (rA2 M) 6 (rNil M), ifEq (rA4 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA4 M) 7 (rNil M)),
        rWrite (rA1 M) 8 (rA4 M), rConst 0 (rA6 M),
        ifEq (rA3 M) (rA6 M) (rRead (rNode M) 3 (rA5 M)) (rRead (rNode M) 4 (rA5 M)),
        rAlloc (rA6 M), rConst 0 (rA7 M), rWrite (rA6 M) 0 (rA7 M), rWrite (rA6 M) 1 (rStk M),
        rWrite (rA6 M) 2 (rNode M), rWrite (rA6 M) 3 (rA2 M), rWrite (rA6 M) 4 (rPend M),
        rWrite (rA6 M) 5 (rOut M), rCopy (rA6 M) (rStk M), rCopy (rA5 M) (rNode M),
        rCopy (rA1 M) (rBase M), rCopy (rA4 M) (rLoc M), rConst 0 (rMode M)]).Runs s4 t _ s.size :=
      seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q2.mono le_rfl (by omega))
      (seqList_cons_le (rNil M) (q3.mono le_rfl (by change s5.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q4.mono le_rfl (by change s5.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q5.mono le_rfl (by change s5.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q6.mono le_rfl (by rw [hsz9]; omega))
      (seqList_cons_le (rNil M) (q7.mono le_rfl (by rw [hsz10]; omega))
      (seqList_cons_le (rNil M) (q8.mono le_rfl (by rw [hsz11]; omega))
      (seqList_cons_le (rNil M) (q9.mono le_rfl (by omega))
      (seqList_cons_le (rNil M) (q10.mono le_rfl (by change s11.size + 1 ≤ _; rw [hsz11]; omega))
      (seqList_cons_le (rNil M) (q11.mono le_rfl (by rw [hsz14]))
      (seqList_cons_le (rNil M) (q12.mono le_rfl (by change s14.size ≤ _; rw [hsz14]))
      (seqList_cons_le (rNil M) (q13.mono le_rfl (by rw [hsz16]))
      (seqList_cons_le (rNil M) (q14.mono le_rfl (by rw [hsz17]))
      (seqList_cons_le (rNil M) (q15.mono le_rfl (by rw [hsz18]))
      (seqList_cons_le (rNil M) (q16.mono le_rfl (by rw [hsz19]))
      (seqList_cons_le (rNil M) (q17.mono le_rfl (by rw [hsz20]))
      (seqList_cons_le (rNil M) (q18.mono le_rfl (by rw [hsz21]))
      (seqList_cons_le (rNil M) (q19.mono le_rfl (by change s21.size ≤ _; rw [hsz21]))
      (seqList_cons_le (rNil M) (q20.mono le_rfl (by change s21.size ≤ _; rw [hsz21]))
      (seqList_pair_le (rNil M) (q21.mono le_rfl (by change s21.size ≤ _; rw [hsz21]))
        (q22.mono le_rfl (by change s21.size ≤ _; rw [hsz21]))))))))))))))))))))))
    exact c.mono (by omega) le_rfl
  have hclean : (cleanStep M).Runs s0 t 58 s.size := by
    exact (ifEq_false hneP
      (seqList_cons_le (p := s.size) (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (p := s.size) (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (p := s.size) (rNil M) (p3.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_pair_le (p := s.size) (rNil M) (p4.mono le_rfl (by change s.size ≤ _; omega))
      ((ifEq_false hneDead hdeadBody).mono le_rfl (by change max s.size s.size ≤ _; simp))))))).mono
      (by omega) (by change max s.size s.size ≤ _; simp)
  have hstep := dispatch_mode2 hmode hdone hclean
  have hPktP' : Packet10 d pendRows' (optPtr restAddrs.head?) restPts restAddrs :=
    packet10_mono (ho1 ▸ htailP) (fun a ha => Finmap.lookup_erase_ne (fun eq => hoaNotR (eq ▸ ha)))
  refine ⟨t, frAddr, entryRows1, lh1, rh1, pendRows', baseRows1,
    hstep.mono (by omega) (by change max (max s.size s.size) s21.size ≤ s.size; rw [hsz21]; simp),
    hfrFresh, rfl, hkE1, hkL1, hkR1, hkB1, hkP', hndR, hPktP',
    fun k hk => Finmap.lookup_insert_of_ne _ hk,
    fun row hl => by rw [Option.some.inj (hl.symm.trans hlkE)]; exact Finmap.lookup_insert _,
    hSideTr, fun k hk => Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_insert _,
    by simp [t, Store.put], by simp [t, s25, s24, s23, s22, Store.put],
    by simp [t, s25, s24, s23, Store.put, cNode, side], by simp [t, s25, s24, Store.put],
    by simp [t, s25, Store.put, below, side],
    by simp [t, s25, s24, s23, s22, s21, s15, s14, s13, s12, s11, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil],
    by simp [t, s25, s24, s23, s22, s21, s15, s14, s13, s12, s11, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hdone]⟩

/-- Mode `4 (EXTRACT)` skip branch (`cur[5] = 1`, vertex already in extractor leaf `X`):
advances `rPend := cur[1]` with zero heap changes. -/
theorem extractSkip_step (M : PhysMerger) {cur : ℕ} {curRow : Fin 10 → Word} {nextCur : Word}
    {s : Store (Regs M) 10}
    (hcurLk : s.heap.lookup cur = some curRow) (hcur5 : curRow 5 = .scalar 1) (hcur1 : curRow 1 = nextCur)
    (hmode : s.reg (rMode M) = .scalar 4) (hpend : s.reg (rPend M) = .ptr cur)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ t,
      LoopRunsTo (engine M) s t 25 s.size ∧
      t.heap = s.heap ∧
      t.reg (rMode M) = .scalar 4 ∧ t.reg (rPend M) = nextCur ∧
      t.reg (rStk M) = s.reg (rStk M) ∧ t.reg (rNode M) = s.reg (rNode M) ∧
      t.reg (rRet M) = s.reg (rRet M) ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let s0 := s.put (rA0 M) (.scalar 3)
  have hneP : s0.reg (rPend M) ≠ s0.reg (rNil M) := by simp [s0, Store.put, hpend, hnil]
  have p1 := rRead_runs s0 (rPend M) 5 (rA0 M) (by simp [s0, Store.put, hpend]) hcurLk
  let s1 := s0.put (rA0 M) (.scalar 1)
  have hp1 : s0.put (rA0 M) (curRow 5) = s1 := by simp [s1, hcur5]
  rw [hp1] at p1
  have p2 := rConst_runs s1 0 (rA1 M); let s2 := s1.put (rA1 M) (.scalar 0)
  have hne0 : s2.reg (rA0 M) ≠ s2.reg (rA1 M) := by simp [s2, s1, Store.put]
  have p3 := rRead_runs s2 (rPend M) 1 (rPend M) (by simp [s2, s1, s0, Store.put, hpend]) hcurLk
  let t := s2.put (rPend M) nextCur
  have hp3 : s2.put (rPend M) (curRow 1) = t := by simp [t, hcur1]
  rw [hp3] at p3
  have hex : (extractStep M).Runs s0 t 8 s.size := by
    exact (ifEq_false hneP
      (seqList_cons_le (p := s.size) (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_pair_le (p := s.size) (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      ((ifEq_false hne0 p3).mono le_rfl (by change max s.size s.size ≤ _; simp))))).mono
      (by omega) (by change max s.size s.size ≤ _; simp)
  have hstep := dispatch_mode4 hmode hdone hex
  exact ⟨t, hstep.mono (by omega) (by change max (max s.size s.size) s.size ≤ s.size; simp),
    rfl, by simp [t, s2, s1, s0, Store.put, hmode], by simp [t, Store.put],
    by simp [t, s2, s1, s0, Store.put], by simp [t, s2, s1, s0, Store.put],
    by simp [t, s2, s1, s0, Store.put], by simp [t, s2, s1, s0, Store.put, hnil],
    by simp [t, s2, s1, s0, Store.put, hdone]⟩

/-- Mode `4 (EXTRACT)` move branch (`cur[5] = 0`, vertex `p` in child `c`):
detaches `cur[6] := nil`, clears `below[7] := nil` in `ch` (updating `hC`'s `above` at `b` to `none`),
saves `oldTop = b[8]` in a fresh `WAIT_EXTRACT` frame `frAddr`, writes `b[8] := below`, and enters `delAt(c)` (`mode = 0`). -/
theorem extractMove_step (M : PhysMerger) {fc : Form} {c : TNode M}
    {uNode cNode cur b : ℕ} {uRow curRow bRow : Fin 10 → Word}
    {aboveC topC : ℕ → Option ℕ} {leafC : ℕ → Option (ℕ × ℕ)} {headC : Option ℕ}
    {ch baseRows frame : Rows 10} {p : Point}
    (hvC : c.Valid M) (hpC : p ∈ vertexFinset c.pts) (hbC : c.handleOf p = b)
    (hC : TreeRep M fc c cNode aboveC topC leafC headC ch)
    (huLk : frame.lookup uNode = some uRow) (hu3 : uRow 3 = .ptr cNode)
    (hcurLk : frame.lookup cur = some curRow) (hcur0 : curRow 0 = .ptr b)
    (hcur5 : curRow 5 = .scalar 0) (hcur6 : curRow 6 = optPtr (topC b))
    (hbLk : baseRows.lookup b = some bRow)
    (hdisCB : ch.Disjoint baseRows) (hdisCF : ch.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = ch ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 4) (hnode : s.reg (rNode M) = .ptr uNode)
    (hpend : s.reg (rPend M) = .ptr cur)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    ∃ (t : Store (Regs M) 10) (frAddr : ℕ) (ch1 baseRows1 frame1 : Rows 10),
      LoopRunsTo (engine M) s t 65 (s.size + 1) ∧
      frAddr ∉ s.heap.keys ∧
      frame1 = frame.insert cur (Function.update curRow 6 .nil) ∧
      t.heap = ch1 ∪ baseRows1 ∪ frame1.insert frAddr (waitExtractRow (s.reg (rStk M)) uNode cur b (bRow 8) (s.reg (rRet M))) ∧
      ch1 = updField ch (topC b) 7 .nil ∧ ch1.keys = ch.keys ∧
      TreeRep M fc c cNode (Function.update aboveC b none) topC leafC headC ch1 ∧
      baseRows1.keys = baseRows.keys ∧
      (∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k) ∧
      baseRows1.lookup b = some (Function.update bRow 8 (optPtr (topC b))) ∧
      t.reg (rMode M) = .scalar 0 ∧ t.reg (rStk M) = .ptr frAddr ∧
      t.reg (rNode M) = .ptr cNode ∧ t.reg (rBase M) = .ptr b ∧
      t.reg (rLoc M) = optPtr (topC b) ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  have hcurInF : cur ∈ frame := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hcurLk)
  have huInF : uNode ∈ frame := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some huLk)
  have hbInB : b ∈ baseRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hbLk)
  have hcurNotCB : cur ∉ ch ∪ baseRows := fun m => (Finmap.mem_union.mp m).elim (fun mc => hdisCF cur mc hcurInF) (fun mb => hdisBF cur mb hcurInF)
  have huNotCB : uNode ∉ ch ∪ baseRows := fun m => (Finmap.mem_union.mp m).elim (fun mc => hdisCF uNode mc huInF) (fun mb => hdisBF uNode mb huInF)
  have hbNotC : b ∉ ch := fun m => hdisCB b m hbInB
  have hbNotF : b ∉ frame := fun m => hdisBF b hbInB m
  have hlkCurS : s.heap.lookup cur = some curRow := by rw [hheap, Finmap.lookup_union_right hcurNotCB, hcurLk]
  have hlkUS : s.heap.lookup uNode = some uRow := by rw [hheap, Finmap.lookup_union_right huNotCB, huLk]
  have hlkBS : s.heap.lookup b = some bRow := by rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotC, hbLk]
  -- Steps 0..2: check `rPend ≠ nil` and `cur[5] == 0`
  let s0 := s.put (rA0 M) (.scalar 3)
  have hneP : s0.reg (rPend M) ≠ s0.reg (rNil M) := by simp [s0, Store.put, hpend, hnil]
  have p1 := rRead_runs s0 (rPend M) 5 (rA0 M) (by simp [s0, Store.put, hpend]) hlkCurS
  let s1 := s0.put (rA0 M) (.scalar 0)
  have hp1 : s0.put (rA0 M) (curRow 5) = s1 := by simp [s1, hcur5]
  rw [hp1] at p1
  have p2 := rConst_runs s1 0 (rA1 M); let s2 := s1.put (rA1 M) (.scalar 0)
  have heq0 : s2.reg (rA0 M) = s2.reg (rA1 M) := by simp [s2, s1, Store.put]
  -- Move branch steps 1..4: read b, below, oldTop, cNode
  have q1 := rRead_runs s2 (rPend M) 0 (rA0 M) (by simp [s2, s1, s0, Store.put, hpend]) hlkCurS
  let s3 := s2.put (rA0 M) (.ptr b)
  have hq1 : s2.put (rA0 M) (curRow 0) = s3 := by simp [s3, hcur0]
  rw [hq1] at q1
  have q2 := rRead_runs s3 (rPend M) 6 (rA1 M) (by simp [s3, s2, s1, s0, Store.put, hpend]) hlkCurS
  let s4 := s3.put (rA1 M) (optPtr (topC b))
  have hq2 : s3.put (rA1 M) (curRow 6) = s4 := by simp [s4, hcur6]
  rw [hq2] at q2
  have q3 := rRead_runs s4 (rA0 M) 8 (rA2 M) (by simp [s4, s3, Store.put]) hlkBS
  let s5 := s4.put (rA2 M) (bRow 8)
  have q4 := rRead_runs s5 (rNode M) 3 (rA3 M) (by simp [s5, s4, s3, s2, s1, s0, Store.put, hnode]) hlkUS
  let s6 := s5.put (rA3 M) (.ptr cNode)
  have hq4 : s5.put (rA3 M) (uRow 3) = s6 := by simp [s6, hu3]
  rw [hq4] at q4
  -- Step 5: write `cur[6] := nil` in `frame`
  let frame1 := frame.insert cur (Function.update curRow 6 .nil)
  have hkF1 : frame1.keys = frame.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hcurInF)]
  have hdisCF1 : ch.Disjoint frame1 := by rw [rows_disjoint_iff_keys, hkF1, ← rows_disjoint_iff_keys]; exact hdisCF
  have hdisBF1 : baseRows.Disjoint frame1 := by rw [rows_disjoint_iff_keys, hkF1, ← rows_disjoint_iff_keys]; exact hdisBF
  have q5 := rWrite_runs s6 (rPend M) 6 (rNil M) (by simp [s6, s5, s4, s3, s2, s1, s0, Store.put, hpend]) hlkCurS
  have hq5h : s6.heap.insert cur (Function.update curRow 6 (s6.reg (rNil M))) = ch ∪ baseRows ∪ frame1 := by
    have hrN : s6.reg (rNil M) = .nil := by simp [s6, s5, s4, s3, s2, s1, s0, Store.put, hnil]
    change s.heap.insert cur _ = _
    rw [hheap, hrN, rows_insert_union_right hcurNotCB]
  rw [hq5h] at q5
  let s7 : Store (Regs M) 10 := ⟨s6.reg, ch ∪ baseRows ∪ frame1⟩
  have hsz7 : s7.size = s.size := by simp only [Store.size, s7]; rw [← hq5h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkCurS)
  -- Step 6: if `below ≠ nil` then `below[7] := nil` via `TreeRep.update_above`
  obtain ⟨hkC1, hC1⟩ := hC.update_above hvC hpC none
  rw [hbC] at hkC1 hC1
  let ch1 := updField ch (topC b) 7 .nil
  have hBelIn : ∀ a, topC b = some a → a ∈ ch := fun a ha => Finmap.mem_keys.mp (hC.topIn_mem b a ha)
  have q6 := ifEq_nil_write_runs (s := s7) (rPtr := rA1 M) (rVal := rNil M) (f := 7) (optA := topC b)
    (by simp [s7, s6, s5, s4, Store.put]) (by simp [s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil])
    (fun a ha => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (hBelIn a ha)))))
  have hq6h : updField s7.heap (topC b) 7 (s7.reg (rNil M)) = ch1 ∪ baseRows ∪ frame1 := by
    have hrN : s7.reg (rNil M) = .nil := by simp [s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil]
    change updField (ch ∪ baseRows ∪ frame1) (topC b) 7 _ = _
    rw [hrN, updField_union_left 7 .nil (rows_disjoint_union_left.mpr ⟨hdisCF1, hdisBF1⟩)
      (fun a ha => Finmap.mem_union.mpr (.inl (hBelIn a ha))), updField_union_left 7 .nil hdisCB hBelIn]
  rw [hq6h] at q6
  let s8 : Store (Regs M) 10 := ⟨s6.reg, ch1 ∪ baseRows ∪ frame1⟩
  have hsz8 : s8.size = s.size := by simp only [Store.size, s8, ← hq6h, updField_keys]; exact hsz7
  -- Step 7: write `b[8] := below`
  have hbNotC1 : b ∉ ch1 := fun m => hbNotC (Finmap.mem_keys.mp (hkC1 ▸ Finmap.mem_keys.mpr m))
  have hbNotF1 : b ∉ frame1 := fun m => hbNotF (Finmap.mem_keys.mp (hkF1 ▸ Finmap.mem_keys.mpr m))
  have hlkB8 : s8.heap.lookup b = some bRow := by
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotC1, hbLk]
  have q7 := rWrite_runs s8 (rA0 M) 8 (rA1 M) (by simp [s8, s6, s5, s4, s3, Store.put]) hlkB8
  let baseRows1 := baseRows.insert b (Function.update bRow 8 (optPtr (topC b)))
  have hkB1 : baseRows1.keys = baseRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
  have hq7h : s8.heap.insert b (Function.update bRow 8 (s8.reg (rA1 M))) = ch1 ∪ baseRows1 ∪ frame1 := by
    have hr1 : s8.reg (rA1 M) = optPtr (topC b) := by simp [s8, s6, s5, s4, Store.put]
    change (ch1 ∪ baseRows ∪ frame1).insert b _ = _
    rw [hr1, rows_insert_union hbNotF1, rows_insert_union_right hbNotC1]
  rw [hq7h] at q7
  let s9 : Store (Regs M) 10 := ⟨s6.reg, ch1 ∪ baseRows1 ∪ frame1⟩
  have hsz9 : s9.size = s.size := by
    have : s9.heap.keys.card = s8.heap.keys.card := by simp only [s9]; rw [← hq7h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB8)
    exact this.trans hsz8
  -- Steps 8–16: allocate `WAIT_EXTRACT` frame `frAddr`, write fields 0..6
  have hkeysS9 : s9.heap.keys = s.heap.keys := by
    change (ch1 ∪ baseRows1 ∪ frame1).keys = s.heap.keys
    rw [hheap]; simp [ch1, Finmap.keys_union, hkB1, hkF1]
  let frAddr := s9.heap.keys.sup Nat.succ
  have hfrFresh : frAddr ∉ s.heap.keys := hkeysS9 ▸ fresh_notMem s9.heap
  have hfrFresh9 : frAddr ∉ s9.heap.keys := fresh_notMem s9.heap
  have hfrNotPre : frAddr ∉ ch1 ∪ baseRows1 := fun m => hfrFresh9 (by
    change frAddr ∈ (ch1 ∪ baseRows1 ∪ frame1).keys
    rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr m))
  have q8 := rAlloc_runs s9 (rA4 M)
  let s10 : Store (Regs M) 10 := ⟨Function.update s9.reg (rA4 M) (.ptr frAddr), s9.heap.insert frAddr (fun _ => .nil)⟩
  have hsz10 : s10.size = s.size + 1 := by simp only [Store.size, s10]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz9
  have q9 := rConst_runs s10 1 (rA5 M); let s11 := s10.put (rA5 M) (.scalar 1)
  let fr0 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar 1)
  let fr1 := Function.update fr0 1 (s.reg (rStk M))
  let fr2 := Function.update fr1 2 (.ptr uNode)
  let fr3 := Function.update fr2 3 (.ptr cur)
  let fr4 := Function.update fr3 4 (.ptr b)
  let fr5 := Function.update fr4 5 (bRow 8)
  let frRow := waitExtractRow (s.reg (rStk M)) uNode cur b (bRow 8) (s.reg (rRet M))
  have q10 := rWrite_runs s11 (rA4 M) 0 (rA5 M) (by simp [s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq10h : s11.heap.insert frAddr (Function.update (fun _ => .nil) 0 (s11.reg (rA5 M))) = s9.heap.insert frAddr fr0 := by simp [s11, s10, Store.put, fr0]
  rw [hq10h] at q10
  let s12 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr0⟩
  have hsz12 : s12.size = s.size + 1 := by simp only [Store.size, s12]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz9
  have q11 := rWrite_runs s12 (rA4 M) 1 (rStk M) (by simp [s12, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq11h : s12.heap.insert frAddr (Function.update fr0 1 (s12.reg (rStk M))) = s9.heap.insert frAddr fr1 := by
    have hr : s12.reg (rStk M) = s.reg (rStk M) := by simp [s12, s11, s10, s9, s6, s5, s4, s3, s2, s1, s0, Store.put]
    rw [hr]; simp [s12, fr1]
  rw [hq11h] at q11
  let s13 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr1⟩
  have hsz13 : s13.size = s.size + 1 := by simp only [Store.size, s13]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz9
  have q12 := rWrite_runs s13 (rA4 M) 2 (rNode M) (by simp [s13, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq12h : s13.heap.insert frAddr (Function.update fr1 2 (s13.reg (rNode M))) = s9.heap.insert frAddr fr2 := by
    have hr : s13.reg (rNode M) = .ptr uNode := by simp [s13, s11, s10, s9, s6, s5, s4, s3, s2, s1, s0, Store.put, hnode]
    rw [hr]; simp [s13, fr2]
  rw [hq12h] at q12
  let s14 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr2⟩
  have hsz14 : s14.size = s.size + 1 := by simp only [Store.size, s14]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz9
  have q13 := rWrite_runs s14 (rA4 M) 3 (rPend M) (by simp [s14, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq13h : s14.heap.insert frAddr (Function.update fr2 3 (s14.reg (rPend M))) = s9.heap.insert frAddr fr3 := by
    have hr : s14.reg (rPend M) = .ptr cur := by simp [s14, s11, s10, s9, s6, s5, s4, s3, s2, s1, s0, Store.put, hpend]
    rw [hr]; simp [s14, fr3]
  rw [hq13h] at q13
  let s15 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr3⟩
  have hsz15 : s15.size = s.size + 1 := by simp only [Store.size, s15]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz9
  have q14 := rWrite_runs s15 (rA4 M) 4 (rA0 M) (by simp [s15, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq14h : s15.heap.insert frAddr (Function.update fr3 4 (s15.reg (rA0 M))) = s9.heap.insert frAddr fr4 := by
    have hr : s15.reg (rA0 M) = .ptr b := by simp [s15, s11, s10, s9, s6, s5, s4, s3, Store.put]
    rw [hr]; simp [s15, fr4]
  rw [hq14h] at q14
  let s16 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr4⟩
  have hsz16 : s16.size = s.size + 1 := by simp only [Store.size, s16]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz9
  have q15 := rWrite_runs s16 (rA4 M) 5 (rA2 M) (by simp [s16, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hq15h : s16.heap.insert frAddr (Function.update fr4 5 (s16.reg (rA2 M))) = s9.heap.insert frAddr fr5 := by
    have hr : s16.reg (rA2 M) = bRow 8 := by simp [s16, s11, s10, s9, s6, s5, Store.put]
    rw [hr]; simp [s16, fr5]
  rw [hq15h] at q15
  let s17 : Store (Regs M) 10 := ⟨s11.reg, s9.heap.insert frAddr fr5⟩
  have hsz17 : s17.size = s.size + 1 := by simp only [Store.size, s17]; rw [keys_insert_card_of_notMem _ hfrFresh9]; exact congrArg (· + 1) hsz9
  have q16 := rWrite_runs s17 (rA4 M) 6 (rRet M) (by simp [s17, s11, s10, Store.put]) (Finmap.lookup_insert _)
  have hfrRowEq : Function.update fr5 6 (s17.reg (rRet M)) = frRow := by
    have hr : s17.reg (rRet M) = s.reg (rRet M) := by simp [s17, s11, s10, s9, s6, s5, s4, s3, s2, s1, s0, Store.put]
    rw [hr]; funext k; fin_cases k <;> simp [fr5, fr4, fr3, fr2, fr1, fr0, frRow, waitExtractRow, mkRow]
  have hq16h : s17.heap.insert frAddr (Function.update fr5 6 (s17.reg (rRet M))) = ch1 ∪ baseRows1 ∪ frame1.insert frAddr frRow := by
    rw [hfrRowEq]; simp only [s17, rows_insert_insert]; exact rows_insert_union_right hfrNotPre
  rw [hq16h] at q16
  let s18 : Store (Regs M) 10 := ⟨s11.reg, ch1 ∪ baseRows1 ∪ frame1.insert frAddr frRow⟩
  have hsz18 : s18.size = s.size + 1 := by
    have : s18.heap.keys.card = s17.heap.keys.card := by simp only [s18]; rw [← hq16h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some (Finmap.lookup_insert _))
    exact this.trans hsz17
  -- Steps 17–21: set `rStk, rNode, rBase, rLoc, rMode`
  have q17 := rCopy_runs s18 (rA4 M) (rStk M); let s19 := s18.put (rStk M) (.ptr frAddr)
  have hq17 : s18.put (rStk M) (s18.reg (rA4 M)) = s19 := by simp [s19, s18, s11, s10, Store.put]
  rw [hq17] at q17
  have q18 := rCopy_runs s19 (rA3 M) (rNode M); let s20 := s19.put (rNode M) (.ptr cNode)
  have hq18 : s19.put (rNode M) (s19.reg (rA3 M)) = s20 := by simp [s20, s19, s18, s11, s10, s9, s6, Store.put]
  rw [hq18] at q18
  have q19 := rCopy_runs s20 (rA0 M) (rBase M); let s21 := s20.put (rBase M) (.ptr b)
  have hq19 : s20.put (rBase M) (s20.reg (rA0 M)) = s21 := by simp [s21, s20, s19, s18, s11, s10, s9, s6, s5, s4, s3, Store.put]
  rw [hq19] at q19
  have q20 := rCopy_runs s21 (rA1 M) (rLoc M); let s22 := s21.put (rLoc M) (optPtr (topC b))
  have hq20 : s21.put (rLoc M) (s21.reg (rA1 M)) = s22 := by simp [s22, s21, s20, s19, s18, s11, s10, s9, s6, s5, s4, Store.put]
  rw [hq20] at q20
  have q21 := rConst_runs s22 0 (rMode M); let t := s22.put (rMode M) (.scalar 0)
  have hmoveBody : (seqList (rNil M) [
      rRead (rPend M) 0 (rA0 M), rRead (rPend M) 6 (rA1 M), rRead (rA0 M) 8 (rA2 M), rRead (rNode M) 3 (rA3 M),
      rWrite (rPend M) 6 (rNil M), ifEq (rA1 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA1 M) 7 (rNil M)),
      rWrite (rA0 M) 8 (rA1 M), rAlloc (rA4 M), rConst 1 (rA5 M), rWrite (rA4 M) 0 (rA5 M),
      rWrite (rA4 M) 1 (rStk M), rWrite (rA4 M) 2 (rNode M), rWrite (rA4 M) 3 (rPend M),
      rWrite (rA4 M) 4 (rA0 M), rWrite (rA4 M) 5 (rA2 M), rWrite (rA4 M) 6 (rRet M),
      rCopy (rA4 M) (rStk M), rCopy (rA3 M) (rNode M), rCopy (rA0 M) (rBase M),
      rCopy (rA1 M) (rLoc M), rConst 0 (rMode M)]).Runs s2 t 44 (s.size + 1) := by
    have c : (seqList (rNil M) [
        rRead (rPend M) 0 (rA0 M), rRead (rPend M) 6 (rA1 M), rRead (rA0 M) 8 (rA2 M), rRead (rNode M) 3 (rA3 M),
        rWrite (rPend M) 6 (rNil M), ifEq (rA1 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA1 M) 7 (rNil M)),
        rWrite (rA0 M) 8 (rA1 M), rAlloc (rA4 M), rConst 1 (rA5 M), rWrite (rA4 M) 0 (rA5 M),
        rWrite (rA4 M) 1 (rStk M), rWrite (rA4 M) 2 (rNode M), rWrite (rA4 M) 3 (rPend M),
        rWrite (rA4 M) 4 (rA0 M), rWrite (rA4 M) 5 (rA2 M), rWrite (rA4 M) 6 (rRet M),
        rCopy (rA4 M) (rStk M), rCopy (rA3 M) (rNode M), rCopy (rA0 M) (rBase M),
        rCopy (rA1 M) (rLoc M), rConst 0 (rMode M)]).Runs s2 t _ (s.size + 1) :=
      seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q2.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q3.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q4.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q5.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (q6.mono le_rfl (by rw [hsz7]; omega))
      (seqList_cons_le (rNil M) (q7.mono le_rfl (by rw [hsz8]; omega))
      (seqList_cons_le (rNil M) (q8.mono le_rfl (by rw [hsz9]))
      (seqList_cons_le (rNil M) (q9.mono le_rfl (by rw [hsz10]))
      (seqList_cons_le (rNil M) (q10.mono le_rfl (by change s10.size ≤ _; rw [hsz10]))
      (seqList_cons_le (rNil M) (q11.mono le_rfl (by rw [hsz12]))
      (seqList_cons_le (rNil M) (q12.mono le_rfl (by rw [hsz13]))
      (seqList_cons_le (rNil M) (q13.mono le_rfl (by rw [hsz14]))
      (seqList_cons_le (rNil M) (q14.mono le_rfl (by rw [hsz15]))
      (seqList_cons_le (rNil M) (q15.mono le_rfl (by rw [hsz16]))
      (seqList_cons_le (rNil M) (q16.mono le_rfl (by rw [hsz17]))
      (seqList_cons_le (rNil M) (q17.mono le_rfl (by rw [hsz18]))
      (seqList_cons_le (rNil M) (q18.mono le_rfl (by change s18.size ≤ _; rw [hsz18]))
      (seqList_cons_le (rNil M) (q19.mono le_rfl (by change s18.size ≤ _; rw [hsz18]))
      (seqList_pair_le (rNil M) (q20.mono le_rfl (by change s18.size ≤ _; rw [hsz18]))
        (q21.mono le_rfl (by change s18.size ≤ _; rw [hsz18])))))))))))))))))))))
    exact c.mono (by omega) le_rfl
  have hex : (extractStep M).Runs s0 t 50 (s.size + 1) := by
    exact (ifEq_false hneP
      (seqList_cons_le (p := s.size + 1) (rNil M) (p1.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_pair_le (p := s.size + 1) (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      ((ifEq_true heq0 hmoveBody).mono le_rfl (by change max s.size (s.size + 1) ≤ _; omega))))).mono
      (by omega) (by change max s.size (s.size + 1) ≤ _; omega)
  have hstep := dispatch_mode4 hmode hdone hex
  exact ⟨t, frAddr, ch1, baseRows1, frame1,
    hstep.mono (by omega) (by change max (max s.size (s.size + 1)) s18.size ≤ s.size + 1; rw [hsz18]; omega),
    hfrFresh, rfl, rfl, rfl, hkC1, hC1, hkB1,
    fun k hk => Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_insert _,
    by simp [t, Store.put], by simp [t, s22, s21, s20, s19, Store.put],
    by simp [t, s22, s21, s20, Store.put], by simp [t, s22, s21, Store.put],
    by simp [t, s22, Store.put],
    by simp [t, s22, s21, s20, s19, s18, s11, s10, s9, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil],
    by simp [t, s22, s21, s20, s19, s18, s11, s10, s9, s6, s5, s4, s3, s2, s1, s0, Store.put, hdone]⟩

/-- Congruence of `DLL` when row constructors agree on all elements of `xs`. -/
theorem DLL.congr {α : Type} {f g : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL f h prevOpt headOpt xs)
    (heq : ∀ ax ∈ xs, ∀ n p, f ax.2 n p = g ax.2 n p) :
    DLL g h prevOpt headOpt xs := by
  induction xs generalizing h prevOpt headOpt with
  | nil => exact hd
  | cons ax rest ih =>
    obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hd
    exact ⟨rfl, restH, hnot, by rw [heq ax (.head _)], ih hrest (fun y hy => heq y (.tail _ hy))⟩

/-- Injectivity of indexing into a `Nodup` list. -/
theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) : i = j := by
  have hfin := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
  exact congrArg Fin.val hfin

/-- Every `TreeRep` exposes its chain head in field `2` of the root node row. -/
theorem TreeRep.root_row_head {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th : Rows 10} (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∃ row, th.lookup rNode = some row ∧ row 2 = optPtr headOpt := by
  cases hr with
  | leaf _ _ _ _ _ _ _ _ _ _ => exact ⟨_, Finmap.lookup_insert _, rfl⟩
  | fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨_, Finmap.lookup_insert _, rfl⟩

theorem TreeRep.above_visible {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th : Rows 10} (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∀ b, above b ≠ none → ∃ q ∈ vertexFinset t.pts, t.handleOf q = b := by
  match hr with
  | .leaf (hAbove := hA) .. => exact hA
  | .fork (hAbove := hA) .. => simpa only [TNode.pts_fork] using hA

private theorem returnFork_work_arith (a b c : ℕ) :
    1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 +
      ((a + 1) + 1 + ((7 * b + 3) + 1 + (1 + 1 + (1 + 1 + (25 + 1 + (1 + 1 + (1 + 1 + ((65 * c + 35) + 1 + (1 + 1 + 1))))))))))))))))))))
    ≤ a + 7 * b + 65 * c + 103 := by omega

private theorem returnFork_work_arith2 (a b c : ℕ) :
    1 + 1 + (1 + 1 + (a + 7 * b + 65 * c + 103 + 1)) + 1 ≤ a + 7 * b + 65 * c + 109 := by omega

private theorem returnFork_work_final (a b c : ℕ) :
    a + 7 * b + 65 * c + 109 + 15 ≤ a + 7 * b + 65 * c + 125 := by omega

/-- Mode `1 (RETURN)` with `WAIT_FORK (kind = 0)` frame:
pops & frees `frAddr`, runs `M.replace side` (bridged via `midDir`), frees `retRows` (`L`),
unlinks & frees `eU` from `entryRows1`, splices `rawRep` into the fork DLL and onto `savedPend`,
and enters `CLEAN (2)` with the newly built `TreeRep.fork` and `SubBase`! -/
theorem returnFork_step (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {l r l' r' : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode leftNode rightNode eU b frAddr : ℕ}
    {above topL topR topL' topR' : ℕ → Option ℕ}
    {_leafL _leafR leafL' leafR' : ℕ → Option (ℕ × ℕ)}
    {headL' headR' headOpt : Option ℕ}
    {lh' rh' entryRows entryRows1 baseRows baseRows' retRows savedPendRows frame : Rows 10}
    {A B : List (ℕ × Point)} {p : Point} {L savedPendPts : List Point}
    {lAddrs savedPendAddrs : List ℕ} {parentStk savedOut : Word}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hEntries : (A ++ (eU, p) :: B).map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf p)
    (hDllOld : DLL (fun q n p_ =>
      let b_ := (TNode.fork l r dir loc phiM ownM).handleOf q
      let sd := decide (q ∈ vertexFinset r.pts)
      let bel := if sd then topR b_ else topL b_
      locEntryRow b_ n p_ (loc.locate q) forkNode sd bel (above b_)) entryRows none headOpt (A ++ (eU, p) :: B))
    (hE1Keys : entryRows1.keys = entryRows.keys)
    (hE1Other : ∀ k, k ≠ eU → entryRows1.lookup k = entryRows.lookup k)
    (hE1Self : ∀ row, entryRows.lookup eU = some row → entryRows1.lookup eU = some (Function.update row 6 .nil))
    (hvL' : l'.Valid M) (hvR' : r'.Valid M)
    (hremChild : if decide (p ∈ vertexFinset r.pts) = false then TNode.TRemoval live l l' p ∧ r' = r else TNode.TRemoval live r r' p ∧ l' = l)
    (hL_eq : L = if decide (p ∈ vertexFinset r.pts) = false then newlyVisible l.pts l'.pts else newlyVisible r.pts r'.pts)
    (hDisV' : Disjoint (vertexFinset l'.pts) (vertexFinset r'.pts))
    (hL' : TreeRep M fl l' leftNode (Function.update (fun x => if x ∈ l.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topL' leafL' headL' lh')
    (hR' : TreeRep M fr r' rightNode (Function.update (fun x => if x ∈ r.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topR' leafR' headR' rh')
    (hTopLKeep : ∀ q ∈ vertexFinset l.pts, q ≠ p → topL' (l.handleOf q) = topL (l.handleOf q))
    (hTopRKeep : ∀ q ∈ vertexFinset r.pts, q ≠ p → topR' (r.handleOf q) = topR (r.handleOf q))
    (hAbOrig : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (l.pts ∪ r.pts), (TNode.fork l r dir loc phiM ownM).handleOf q = b_)
    (habB : above b = none)
    (hsbL' : SubBase live l' (Function.update (fun x => if x ∈ l.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topL' leafL' baseRows')
    (hsbR' : SubBase live r' (Function.update (fun x => if x ∈ r.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topR' leafR' baseRows')
    (hSurvTop : ∀ eOld q, (eOld, q) ∈ A ++ B → above ((TNode.fork l r dir loc phiM ownM).handleOf q) = none →
      ∃ row, baseRows'.lookup ((TNode.fork l r dir loc phiM ownM).handleOf q) = some row ∧ row 8 = .ptr eOld)
    (hBaseB : ∃ bRow, baseRows.lookup b = some bRow ∧ bRow 0 = .scalar p.1 ∧ bRow 1 = .scalar p.2)
    (hBaseKeep01 : ∀ k r1, baseRows.lookup k = some r1 → ∃ r2, baseRows'.lookup k = some r2 ∧ r2 0 = r1 0 ∧ r2 1 = r1 1)
    (hRetPkt : Packet10 (TNode.forkDir l' r') retRows (optPtr lAddrs.head?) L lAddrs)
    (hRetKeys : retRows.keys = lAddrs.toFinset) (hRetNd : lAddrs.Nodup)
    (hSavedPkt : Packet10 (TNode.forkDir l' r') savedPendRows (optPtr savedPendAddrs.head?) savedPendPts savedPendAddrs)
    (hSavedKeys : savedPendRows.keys = savedPendAddrs.toFinset) (hSavedNd : savedPendAddrs.Nodup)
    (hDisLR' : lh'.Disjoint rh') (hDisML' : ownM.Disjoint lh') (hDisMR' : ownM.Disjoint rh')
    (hDisEL' : entryRows1.Disjoint lh') (hDisER' : entryRows1.Disjoint rh') (hDisEM : entryRows1.Disjoint ownM)
    (hNotIn' : forkNode ∉ entryRows1 ∪ ownM ∪ lh' ∪ rh')
    {th1 : Rows 10} (hth1Eq : th1 = (entryRows1 ∪ ownM ∪ lh' ∪ rh').insert forkNode (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir))
    (hdisT1R : th1.Disjoint retRows) (hdisT1P : th1.Disjoint savedPendRows)
    (hdisT1B : th1.Disjoint baseRows') (hdisT1F : th1.Disjoint frame)
    (hdisRP : retRows.Disjoint savedPendRows) (hdisRB : retRows.Disjoint baseRows') (hdisRF : retRows.Disjoint frame)
    (hdisPB : savedPendRows.Disjoint baseRows') (hdisPF : savedPendRows.Disjoint frame) (hdisBF : baseRows'.Disjoint frame)
    (hfrFresh : frAddr ∉ (th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame.insert frAddr (waitForkRow parentStk forkNode eU (optPtr savedPendAddrs.head?) savedOut))
    (hmode : s.reg (rMode M) = .scalar 1) (hstk : s.reg (rStk M) = .ptr frAddr)
    (hretR : s.reg (rRet M) = optPtr lAddrs.head?)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    let R := newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r'.pts)
    ∃ (t : Store (Regs M) 10) (ownM' _entryRows' _lh'' _rh'' th' pendRows' baseRows'' : Rows 10)
      (loc' : LocatorTable) (phiM' wRep : ℕ) (segList : List (ℕ × Point)) (rawAddrs : List ℕ)
      (head' : Option ℕ) (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)),
      let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
      let s0Size := (th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card
      let repPeak := M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L.length) +
        (s0Size - ownM.keys.card)
      let splPeak := s0Size - ownM.keys.card + ownM'.keys.card - lAddrs.length + 2 * R.length
      LoopRunsTo (engine M) s t (wRep + 7 * lAddrs.length + 65 * R.length + 125)
        (max s.size (max repPeak splPeak)) ∧
      wRep + phiM' ≤ phiM + M.C * (1 + L.length + R.length) ∧
      t.heap = th' ∪ pendRows' ∪ baseRows'' ∪ frame ∧
      th'.Disjoint pendRows' ∧ th'.Disjoint baseRows'' ∧ th'.Disjoint frame ∧
      pendRows'.Disjoint baseRows'' ∧ pendRows'.Disjoint frame ∧ baseRows''.Disjoint frame ∧
      t'.Valid M ∧
      TNode.TRemoval live (.fork l r dir loc phiM ownM) t' p ∧
      TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
      SubBase live t' above topIn' leafMap' baseRows'' ∧
      (∀ q ∈ vertexFinset (l.pts ∪ r.pts), q ≠ p → topIn' (t'.handleOf q) =
        ((A ++ (eU, p) :: B).find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == (TNode.fork l r dir loc phiM ownM).handleOf q)).map Prod.fst) ∧
      baseRows''.keys = baseRows'.keys ∧
      (∀ k, k ∉ R.map (TNode.forkDir l' r').base → baseRows''.lookup k = baseRows'.lookup k) ∧
      (∀ e q, (e, q) ∈ segList → ∀ row, baseRows'.lookup ((TNode.forkDir l' r').base q) = some row →
        baseRows''.lookup ((TNode.forkDir l' r').base q) = some (Function.update row 8 (.ptr e))) ∧
      segList.map Prod.snd = R ∧
      pendRows'.keys = (rawAddrs ++ savedPendAddrs).toFinset ∧ (rawAddrs ++ savedPendAddrs).Nodup ∧
      Packet10 (TNode.forkDir l' r') pendRows' (t.reg (rPend M)) (R ++ savedPendPts) (rawAddrs ++ savedPendAddrs) ∧
      t.reg (rMode M) = .scalar 2 ∧ t.reg (rStk M) = parentStk ∧ t.reg (rNode M) = .ptr forkNode ∧
      t.reg (rOut M) = savedOut ∧ t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let t0 : TNode M := .fork l r dir loc phiM ownM
  let side := decide (p ∈ vertexFinset r.pts)
  let I : Inputs := inputsAt false l.pts r.pts
  let I' : Inputs := inputsAt false l'.pts r'.pts
  let dOld := TNode.forkDir l r
  let dNew := TNode.forkDir l' r'
  let dMid := midDir I dOld dNew
  let R := newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r'.pts)
  let fRow := forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir
  let frRow := waitForkRow parentStk forkNode eU (optPtr savedPendAddrs.head?) savedOut
  have ⟨hvL, hvR, hDisA, hDisV, hRepM⟩ := hv
  have hpU : p ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem (show (eU, p) ∈ A ++ (eU, p) :: B by simp)
  have hpV : p ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hpU)
  -- Child subsets & fork `TRemoval`
  have hSubElemsL : l'.elems ⊆ l.elems := by
    cases hs : side with
    | false => simp only [side, hs, ↓reduceIte] at hremChild; exact hremChild.1.subset
    | true => simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild; rw [hremChild.2]
  have hSubElemsR : r'.elems ⊆ r.elems := by
    cases hs : side with
    | false => simp only [side, hs, ↓reduceIte] at hremChild; rw [hremChild.2]
    | true => simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild; exact hremChild.1.subset
  have hSubAddrsL : l'.addrs ⊆ l.addrs := image_subset_image hSubElemsL
  have hSubAddrsR : r'.addrs ⊆ r.addrs := image_subset_image hSubElemsR
  have hDisA' : Disjoint l'.addrs r'.addrs := hDisA.mono hSubAddrsL hSubAddrsR
  -- LegalReplace & I.replace side p L = I'
  have hLegRep : LegalReplace I side p L ∧ I.replace side p L = I' := by
    cases hs : side with
    | false =>
      simp only [side, hs, ↓reduceIte] at hremChild hL_eq
      have hpRnot : p ∉ vertexFinset r.pts := of_decide_eq_false hs
      have hpL : p ∈ vertexFinset l.pts := (Finset.mem_union.mp (vertices_union_subset l.pts r.pts hpV)).resolve_right hpRnot
      have hpInL : p ∈ l.pts := upperVertices_subset _ (mem_vertexFinset.mp hpL)
      have hlc := hremChild.1.legal_call false (sib := r) hpU hpInL
      dsimp only [I, I']; rw [hL_eq, hremChild.2]; exact hlc
    | true =>
      simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild hL_eq
      have hpR : p ∈ vertexFinset r.pts := of_decide_eq_true hs
      have hpInR : p ∈ r.pts := upperVertices_subset _ (mem_vertexFinset.mp hpR)
      have hlc := hremChild.1.legal_call true (sib := l) (by rwa [Finset.union_comm]) hpInR
      dsimp only [I, I']; rw [hL_eq, hremChild.2]; exact hlc
  obtain ⟨hLeg, hI'Eq⟩ := hLegRep
  have hRepEqR : I.report I' = R := by
    simp only [Inputs.report, I, I', inputsAt_visible, R, newlyVisible]
  -- Agreement of `dOld`, `dNew`, `dMid`
  have hdMid_old : ∀ q ∈ I.points, dMid.base q = dOld.base q := fun q hq => by simp [dMid, midDir, hq]
  have hOldNew_agree : ∀ q ∈ I.points, q ∈ I'.points → dNew.base q = dOld.base q := by
    intro q hqI hqI'
    have hqOldV : q ∈ vertexFinset l.pts ∪ vertexFinset r.pts := by simpa [I, inputsAt, Inputs.points, mem_upperChain] using hqI
    have hqNewV : q ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := by simpa [I', inputsAt, Inputs.points, mem_upperChain] using hqI'
    rcases Finset.mem_union.mp hqNewV with hqL' | hqR'
    · have hmL' := TNode.handleOf_mem (t := l') (upperVertices_subset _ (mem_vertexFinset.mp hqL'))
      have hmL := hSubElemsL hmL'
      have hqL : q ∈ vertexFinset l.pts := by
        rcases Finset.mem_union.mp hqOldV with h1 | h2
        · exact h1
        · exfalso
          cases hs : side with
          | false => simp only [side, hs, ↓reduceIte] at hremChild; exact Finset.disjoint_left.mp hDisV' hqL' (hremChild.2 ▸ h2)
          | true => simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild; exact Finset.disjoint_left.mp hDisV (hremChild.2 ▸ hqL') h2
      have hheq : l'.handleOf q = l.handleOf q := hvL.handleOf_eq hqL hmL
      simp only [dNew, dOld, TNode.forkDir, hqL, hqL', ↓reduceIte, hheq]
    · have hmR' := TNode.handleOf_mem (t := r') (upperVertices_subset _ (mem_vertexFinset.mp hqR'))
      have hmR := hSubElemsR hmR'
      have hqR : q ∈ vertexFinset r.pts := by
        rcases Finset.mem_union.mp hqOldV with h1 | h2
        · exfalso
          cases hs : side with
          | false => simp only [side, hs, ↓reduceIte] at hremChild; exact Finset.disjoint_left.mp hDisV h1 (hremChild.2 ▸ hqR')
          | true => simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild; exact Finset.disjoint_left.mp hDisV' (hremChild.2 ▸ h1) hqR'
        · exact h2
      have hqNotL : q ∉ vertexFinset l.pts := fun hl => Finset.disjoint_left.mp hDisV hl hqR
      have hqNotL' : q ∉ vertexFinset l'.pts := fun hl => Finset.disjoint_left.mp hDisV' hl hqR'
      have hheq : r'.handleOf q = r.handleOf q := hvR.handleOf_eq hqR hmR
      simp only [dNew, dOld, TNode.forkDir, hqNotL, hqNotL', ↓reduceIte, hheq]
  have hdMid_new : ∀ q ∈ I'.points, dMid.base q = dNew.base q := by
    intro q hqI'
    dsimp only [dMid, midDir]
    split_ifs with hqI
    · exact (hOldNew_agree q hqI hqI').symm
    · rfl
  have hL_sub_I' : ∀ q ∈ L, q ∈ I'.points := by
    intro q hqL
    have hqV' : q ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := by
      cases hs : side with
      | false =>
        simp only [side, hs, ↓reduceIte] at hL_eq; rw [hL_eq] at hqL
        exact Finset.mem_union_left _ (mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hqL).1))
      | true =>
        simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hL_eq; rw [hL_eq] at hqL
        exact Finset.mem_union_right _ (mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hqL).1))
    simpa [I', inputsAt, Inputs.points, mem_upperChain] using hqV'
  have hdMid_L : ∀ q ∈ L, dMid.base q = dNew.base q := fun q hq => hdMid_new q (hL_sub_I' q hq)
  -- Helper: `DirStored10 dMid baseRows' (I.points ∪ L.toFinset)`
  have hDirMid : DirStored10 dMid baseRows' (I.points ∪ L.toFinset) := by
    have hstored : ∀ q ∈ I.points ∪ L.toFinset, ∃ row, baseRows'.lookup (dMid.base q) = some row ∧
        row 0 = .scalar q.1 ∧ row 1 = .scalar q.2 := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        have hpInI : q ∈ I.points := by
          have := vertices_union_subset l.pts r.pts hpV
          simpa [I, inputsAt, Inputs.points, mem_upperChain] using this
        have hdm : dMid.base q = b := by
          rw [hdMid_old q hpInI, hv.forkDir_eq_handleOf hpV, ← hbEq]
        obtain ⟨bRow, lkB, r0, r1⟩ := hBaseB
        obtain ⟨r2, lk2, e0, e1⟩ := hBaseKeep01 b bRow lkB
        exact ⟨r2, hdm ▸ lk2, e0.trans r0, e1.trans r1⟩
      · have hqI' : q ∈ I'.points := by
          rcases Finset.mem_union.mp hq with hqI | hqL
          · have hqOldV : q ∈ vertexFinset l.pts ∪ vertexFinset r.pts := by
              simpa [I, inputsAt, Inputs.points, mem_upperChain] using hqI
            have hqNewV : q ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := by
              cases hs : side with
              | false =>
                simp only [side, hs, ↓reduceIte] at hremChild
                rcases Finset.mem_union.mp hqOldV with hl | hr
                · have hm := TNode.handleOf_mem (t := l) (upperVertices_subset _ (mem_vertexFinset.mp hl))
                  have hm' := hremChild.1.preserve _ hm hqp (.inr hl)
                  exact Finset.mem_union_left _ (visible_in_child hremChild.1.pts_subset (mem_image.mpr ⟨_, hm', rfl⟩) hl)
                · exact Finset.mem_union_right _ (hremChild.2 ▸ hr)
              | true =>
                simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild
                rcases Finset.mem_union.mp hqOldV with hl | hr
                · exact Finset.mem_union_left _ (hremChild.2 ▸ hl)
                · have hm := TNode.handleOf_mem (t := r) (upperVertices_subset _ (mem_vertexFinset.mp hr))
                  have hm' := hremChild.1.preserve _ hm hqp (.inr hr)
                  exact Finset.mem_union_right _ (visible_in_child hremChild.1.pts_subset (mem_image.mpr ⟨_, hm', rfl⟩) hr)
            simpa [I', inputsAt, Inputs.points, mem_upperChain] using hqNewV
          · exact hL_sub_I' q (List.mem_toFinset.mp hqL)
        rw [hdMid_new q hqI']
        have hqNewV : q ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := by
          simpa [I', inputsAt, Inputs.points, mem_upperChain] using hqI'
        rcases Finset.mem_union.mp hqNewV with hl' | hr'
        · have hm := TNode.handleOf_mem (t := l') (upperVertices_subset _ (mem_vertexFinset.mp hl'))
          obtain ⟨row, lk, r0, r1, _, _, _, _⟩ := hsbL' _ hm
          have hdn : dNew.base q = l'.handleOf q := by dsimp only [dNew, TNode.forkDir]; simp only [hl', ↓reduceIte]
          exact ⟨row, hdn.symm ▸ lk, r0, r1⟩
        · have hnotL' : q ∉ vertexFinset l'.pts := fun hl => Finset.disjoint_left.mp hDisV' hl hr'
          have hm := TNode.handleOf_mem (t := r') (upperVertices_subset _ (mem_vertexFinset.mp hr'))
          obtain ⟨row, lk, r0, r1, _, _, _, _⟩ := hsbR' _ hm
          have hdn : dNew.base q = r'.handleOf q := by dsimp only [dNew, TNode.forkDir]; simp only [hnotL', ↓reduceIte]
          exact ⟨row, hdn.symm ▸ lk, r0, r1⟩
    refine ⟨hstored, ?_⟩
    intro q1 hq1 q2 hq2 eq
    obtain ⟨r1, lk1, x1, y1⟩ := hstored q1 (Finset.mem_coe.mp hq1)
    obtain ⟨r2, lk2, x2, y2⟩ := hstored q2 (Finset.mem_coe.mp hq2)
    rw [eq] at lk1
    obtain rfl := Option.some.inj (lk1.symm.trans lk2)
    exact Prod.ext (Word.scalar.inj (x1.symm.trans x2)) (Word.scalar.inj (y1.symm.trans y2))
  -- Disjointness & lookup helpers for initial heap
  have hfrNotPre : frAddr ∉ th1 ∪ retRows ∪ savedPendRows ∪ baseRows' := fun m => hfrFresh (by
    rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr m))
  have hfrNotF : frAddr ∉ frame := fun m => hfrFresh (by
    rw [Finmap.keys_union]; exact Finset.mem_union_right _ (Finmap.mem_keys.mpr m))
  have hlkFrS : s.heap.lookup frAddr = some frRow := by
    rw [hheap, Finmap.lookup_union_right hfrNotPre, Finmap.lookup_insert]
  have heInE1 : eU ∈ entryRows1 := Finmap.mem_keys.mp (hE1Keys ▸ hDllOld.keys_eq.1 ▸ List.mem_toFinset.mpr (by simp))
  have heInE : eU ∈ entryRows := Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr heInE1)
  obtain ⟨eRowOld, hlkEOld⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heInE)
  obtain ⟨q2, cN0, cP0, hmem2, heRowOldEq, _, _⟩ := hDllOld.lookup_mem hlkEOld
  have hq2Eq : q2 = p := by
    obtain ⟨_, hndE, _, _⟩ := DLL_iff.mp hDllOld
    obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem (show (eU, p) ∈ A ++ (eU, p) :: B by simp)
    obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hmem2
    have hij := nodup_getElem_inj hndE (i := i1) (j := i2) (by simpa using hi1) (by simpa using hi2)
      (by simp only [List.getElem_map, h1, h2])
    subst hij; exact (Prod.mk.inj (h2.symm.trans h1)).2
  subst q2
  let eRow1 := Function.update eRowOld 6 .nil
  have hlkE1 : entryRows1.lookup eU = some eRow1 := hE1Self eRowOld hlkEOld
  have heNeF : eU ≠ forkNode := fun eq => hNotIn' (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE1))))))
  -- Steps 0..2: check rStk ≠ nil and kind == 0
  let s0 := s.put (rA0 M) (.scalar 1)
  have hneStk : s0.reg (rStk M) ≠ s0.reg (rNil M) := by simp [s0, Store.put, hstk, hnil]
  have p1 := rRead_runs s0 (rStk M) 0 (rA0 M) (by simp [s0, Store.put, hstk]) hlkFrS
  let s1 := s0.put (rA0 M) (.scalar 0)
  have hp1 : s0.put (rA0 M) (frRow 0) = s1 := rfl
  rw [hp1] at p1
  have p2 := rConst_runs s1 0 (rA1 M); let s2 := s1.put (rA1 M) (.scalar 0)
  have heqKind : s2.reg (rA0 M) = s2.reg (rA1 M) := by simp [s2, s1, Store.put]
  -- WAIT_FORK steps 1..7: pop & free frAddr
  have q1 := rCopy_runs s2 (rStk M) (rA0 M); let s3 := s2.put (rA0 M) (.ptr frAddr)
  have hq1 : s2.put (rA0 M) (s2.reg (rStk M)) = s3 := by simp [s3, s2, s1, s0, Store.put, hstk]
  rw [hq1] at q1
  have q2 := rRead_runs s3 (rA0 M) 1 (rStk M) (by simp [s3, Store.put]) hlkFrS
  let s4 := s3.put (rStk M) parentStk; have hq2 : s3.put (rStk M) (frRow 1) = s4 := rfl; rw [hq2] at q2
  have q3 := rRead_runs s4 (rA0 M) 2 (rNode M) (by simp [s4, s3, Store.put]) hlkFrS
  let s5 := s4.put (rNode M) (.ptr forkNode); have hq3 : s4.put (rNode M) (frRow 2) = s5 := rfl; rw [hq3] at q3
  have q4 := rRead_runs s5 (rA0 M) 3 (rA1 M) (by simp [s5, s4, s3, Store.put]) hlkFrS
  let s6 := s5.put (rA1 M) (.ptr eU); have hq4 : s5.put (rA1 M) (frRow 3) = s6 := rfl; rw [hq4] at q4
  have q5 := rRead_runs s6 (rA0 M) 4 (rPend M) (by simp [s6, s5, s4, s3, Store.put]) hlkFrS
  let s7 := s6.put (rPend M) (optPtr savedPendAddrs.head?); have hq5 : s6.put (rPend M) (frRow 4) = s7 := rfl; rw [hq5] at q5
  have q6 := rRead_runs s7 (rA0 M) 5 (rOut M) (by simp [s7, s6, s5, s4, s3, Store.put]) hlkFrS
  let s8 := s7.put (rOut M) savedOut; have hq6 : s7.put (rOut M) (frRow 5) = s8 := rfl; rw [hq6] at q6
  have q7 := rFree_runs s8 (rA0 M) (by simp [s8, s7, s6, s5, s4, s3, Store.put]) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkFrS))
  have hdisPreFr : (th1 ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint (frame.insert frAddr frRow) := fun k hk hm =>
    (Finmap.mem_insert.mp hm).elim (fun eq => hfrNotPre (by rwa [← eq])) (fun mf =>
      (Finmap.mem_union.mp hk).elim (fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim
        (fun mt => hdisT1F k mt mf) (fun mr => hdisRF k mr mf)) (fun mp => hdisPF k mp mf)) (fun mb => hdisBF k mb mf))
  have hdisPreF : (th1 ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint frame := fun k hk mf =>
    hdisPreFr k hk (Finmap.mem_insert.mpr (.inr mf))
  have hq7h : s8.heap.erase frAddr = th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame := by
    change s.heap.erase frAddr = _; rw [hheap, rows_union_comm hdisPreFr, rows_erase_union hfrNotPre,
      rows_erase_insert_of_notMem hfrNotF, rows_union_comm (rows_disjoint_comm hdisPreF)]
  rw [hq7h] at q7
  let s9 : Store (Regs M) 10 := ⟨s8.reg, th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame⟩
  have hsz9 : s9.size ≤ s.size := q7.output_size
  have hs9Card : s9.size = (th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card := rfl
  -- Steps 8..12: read dir, loc.locate p, L head, side, 0
  have hlkF9 : s9.heap.lookup forkNode = some fRow := by
    have hfIn : forkNode ∈ th1 := hth1Eq ▸ Finmap.mem_insert.mpr (.inl rfl)
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hfIn)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hfIn)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hfIn)), Finmap.lookup_union_left hfIn, hth1Eq, Finmap.lookup_insert]
  have hlkE9 : s9.heap.lookup eU = some eRow1 := by
    have heInT : eU ∈ th1 := hth1Eq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE1)))))))
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInT)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInT)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heInT)), Finmap.lookup_union_left heInT,
      hth1Eq, Finmap.lookup_insert_of_ne _ heNeF,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE1)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heInE1)), Finmap.lookup_union_left heInE1, hlkE1]
  have q8 := rRead_runs s9 (rNode M) 5 (pubReg M 9) (by simp [s9, s8, s7, s6, s5, Store.put]) hlkF9
  let s10 := s9.put (pubReg M 9) (.ptr dir)
  have hq8 : s9.put (pubReg M 9) (fRow 5) = s10 := rfl; rw [hq8] at q8
  have q9 := rRead_runs s10 (rA1 M) 3 (pubReg M 0) (by simp [s10, s9, s8, s7, s6, Store.put]) hlkE9
  let s11 := s10.put (pubReg M 0) (.ptr (loc.locate p))
  have hq9 : s10.put (pubReg M 0) (eRow1 3) = s11 := by simp [s11, eRow1, heRowOldEq, locEntryRow, mkRow]
  rw [hq9] at q9
  have q10 := rCopy_runs s11 (rRet M) (pubReg M 1); let s12 := s11.put (pubReg M 1) (optPtr lAddrs.head?)
  have hq10 : s11.put (pubReg M 1) (s11.reg (rRet M)) = s12 := by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hretR]
  rw [hq10] at q10
  have q11 := rRead_runs s12 (rA1 M) 5 (rA2 M) (by simp [s12, s11, s10, s9, s8, s7, s6, Store.put]) hlkE9
  let s13 := s12.put (rA2 M) (.scalar (if side then 1 else 0))
  have hq11 : s12.put (rA2 M) (eRow1 5) = s13 := by simp [s13, eRow1, heRowOldEq, locEntryRow, mkRow, side]
  rw [hq11] at q11
  have q12 := rConst_runs s13 0 (rA3 M); let s14 := s13.put (rA3 M) (.scalar 0)
  -- Step 13: run `M.replace side` with `repFr` separating `ownM` out of `s14.heap`!
  let repFr : Rows 10 := (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame
  have hdisOwnRep : ownM.Disjoint repFr := by
    intro k hm hr
    have hmT : k ∈ th1 := hth1Eq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hm)))))))
    rcases Finmap.mem_union.mp hr with h1 | hf
    · rcases Finmap.mem_union.mp h1 with h2 | hb
      · rcases Finmap.mem_union.mp h2 with h3 | hp
        · rcases Finmap.mem_union.mp h3 with h4 | hret
          · rcases Finmap.mem_insert.mp h4 with rfl | h5
            · exact hNotIn' (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hm))))))
            · rcases Finmap.mem_union.mp h5 with h6 | hr'
              · rcases Finmap.mem_union.mp h6 with he | hl'
                · exact hDisEM k he hm
                · exact hDisML' k hm hl'
              · exact hDisMR' k hm hr'
          · exact hdisT1R k hmT hret
        · exact hdisT1P k hmT hp
      · exact hdisT1B k hmT hb
    · exact hdisT1F k hmT hf
  have hheap14 : s14.heap = ownM ∪ repFr := by
    change th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame = ownM ∪ repFr
    apply Finmap.ext_lookup; intro k
    by_cases hkm : k ∈ ownM
    · have hkT : k ∈ th1 := hth1Eq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))))
      have hkneF : k ≠ forkNode := fun eq => hNotIn' (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm))))))
      have hkNotE : k ∉ entryRows1 := fun me => hDisEM k me hkm
      rw [Finmap.lookup_union_left hkm,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkT)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkT)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkT)), Finmap.lookup_union_left hkT,
        hth1Eq, Finmap.lookup_insert_of_ne _ hkneF,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkm)), Finmap.lookup_union_right hkNotE]
    · rw [Finmap.lookup_union_right hkm]
      by_cases hkf : k = forkNode
      · subst k
        have h1 : forkNode ∈ th1 := hth1Eq ▸ Finmap.mem_insert.mpr (.inl rfl)
        have h2 : forkNode ∈ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := Finmap.mem_insert.mpr (.inl rfl)
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1, hth1Eq, Finmap.lookup_insert,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2, Finmap.lookup_insert]
      · by_cases hkE : k ∈ entryRows1 ∪ lh' ∪ rh'
        · have hk1 : k ∈ th1 := hth1Eq ▸ Finmap.mem_insert.mpr (.inr (by
            rcases Finmap.mem_union.mp hkE with h1 | hr
            · rcases Finmap.mem_union.mp h1 with he | hl
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
            · exact Finmap.mem_union.mpr (.inr hr)))
          have hk2 : k ∈ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := Finmap.mem_insert.mpr (.inr hkE)
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk1)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk1)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hk1)), Finmap.lookup_union_left hk1,
            hth1Eq, Finmap.lookup_insert_of_ne _ hkf,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk2)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk2)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hk2)), Finmap.lookup_union_left hk2,
            Finmap.lookup_insert_of_ne _ hkf]
          rcases Finmap.mem_union.mp hkE with h1 | hr
          · rcases Finmap.mem_union.mp h1 with he | hl
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl he)), Finmap.lookup_union_left he,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl he)), Finmap.lookup_union_left he]
            · have hnE : k ∉ entryRows1 := fun me => hDisEL' k me hl
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hl)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnE hkm),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hl)), Finmap.lookup_union_right hnE]
          · have hnE : k ∉ entryRows1 := fun me => hDisER' k me hr
            have hnL : k ∉ lh' := fun ml => hDisLR' k ml hr
            rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnE hkm) hnL),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnE hnL)]
        · have hn1 : k ∉ th1 := fun m => by
            rw [hth1Eq] at m
            rcases Finmap.mem_insert.mp m with rfl | h2
            · exact hkf rfl
            · rcases Finmap.mem_union.mp h2 with h3 | hr
              · rcases Finmap.mem_union.mp h3 with h4 | hl
                · rcases Finmap.mem_union.mp h4 with he | hm
                  · exact hkE (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he))))
                  · exact hkm hm
                · exact hkE (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl))))
              · exact hkE (Finmap.mem_union.mpr (.inr hr))
          have hn2 : k ∉ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := fun m => (Finmap.mem_insert.mp m).elim hkf hkE
          by_cases hkr : k ∈ retRows
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkr)))))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkr)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkr)), Finmap.lookup_union_right hn1,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkr)))))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkr)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkr)), Finmap.lookup_union_right hn2]
          · by_cases hkp : k ∈ savedPendRows
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkp)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkp)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn1 hkr),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkp)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkp)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn2 hkr)]
            · by_cases hkb : k ∈ baseRows'
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hn1 hkr) hkp),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hn2 hkr) hkp)]
              · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hn1 hkr) hkp) hkb),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hn2 hkr) hkp) hkb)]
  have hrepFrCard : repFr.keys.card = s9.size - ownM.keys.card := by
    have h1 : s9.size = ownM.keys.card + repFr.keys.card := by
      change s14.heap.keys.card = _; rw [hheap14, rows_union_card hdisOwnRep]
    omega
  -- Lift `DirStored10` and `Packet10 L` into `repFr`
  have hDirRepFr : DirStored10 dMid repFr (I.points ∪ L.toFinset) := by
    refine ⟨fun q hq => ?_, hDirMid.2⟩
    obtain ⟨row, lk, r0, r1⟩ := hDirMid.1 q hq
    have hbIn : dMid.base q ∈ baseRows' := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lk)
    have hbNotPre : dMid.base q ∉ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow ∪ retRows ∪ savedPendRows := fun m =>
      (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => hdisT1B _ (by
        rw [hth1Eq]; rcases Finmap.mem_insert.mp m3 with rfl | m4
        · exact Finmap.mem_insert.mpr (.inl rfl)
        · exact Finmap.mem_insert.mpr (.inr (by
            rcases Finmap.mem_union.mp m4 with h1 | hr
            · rcases Finmap.mem_union.mp h1 with he | hl
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
            · exact Finmap.mem_union.mpr (.inr hr)))) hbIn)
        (fun mr => hdisRB _ mr hbIn)) (fun mp => hdisPB _ mp hbIn)
    exact ⟨row, by rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbIn)), Finmap.lookup_union_right hbNotPre, lk], r0, r1⟩
  have hPktL_repFr : Packet10 dMid repFr (s14.reg (pubReg M 1)) L lAddrs := by
    have h1 : Packet10 dMid retRows (optPtr lAddrs.head?) L lAddrs := packet10_congr_dir hRetPkt hdMid_L
    have hr1 : s14.reg (pubReg M 1) = optPtr lAddrs.head? := by simp [s14, s13, s12, Store.put]
    rw [hr1]
    exact packet10_mono h1 (fun a ha => by
      have haR : a ∈ retRows := Finmap.mem_keys.mp (hRetKeys ▸ List.mem_toFinset.mpr ha)
      have haNotE : a ∉ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := fun m => hdisT1R a (by
        rw [hth1Eq]; rcases Finmap.mem_insert.mp m with rfl | m4
        · exact Finmap.mem_insert.mpr (.inl rfl)
        · exact Finmap.mem_insert.mpr (.inr (by
            rcases Finmap.mem_union.mp m4 with h1 | hr
            · rcases Finmap.mem_union.mp h1 with he | hl
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
            · exact Finmap.mem_union.mpr (.inr hr)))) haR
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr haR)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr haR)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haR)), Finmap.lookup_union_right haNotE])
  obtain ⟨s15, ownM', rawRows, loc', phiM', wRep, rawAddrs, hRepRun, hs15Heap, hdOM'Fr, hdRawFr, hdOM'Raw,
      hRawKeys, hRawNd, hs15r9, hRepMid', hLocEq, hRawPktMid, hWorkRep, hs15cReg⟩ :=
    bank_replace_runs M (d := dOld) (d' := dMid) (side := side) (p := p) (L := L)
      hRepM hdMid_old hLeg hheap14 hdisOwnRep hDirRepFr
      (by simp [s14, s13, s12, s11, s10, Store.put]) (by simp [s14, s13, s12, s11, Store.put])
      hPktL_repFr hRetNd
  rw [hI'Eq] at hRepMid' hLocEq hRawPktMid hWorkRep
  rw [hRepEqR] at hRawPktMid hWorkRep
  have hRepNew' : M.Rep dNew dir I' loc' phiM' ownM' :=
    M.rep_congr_dir hRepMid' (fun q hq => (hdMid_new q hq).symm)
  have hRawLen : rawAddrs.length = R.length := (packet10_length (reportPacket10_to_packet10 hRawPktMid)).symm
  have hRawHead : s15.reg (pubReg M 0) = optPtr rawAddrs.head? := reportPacket10_head_eq hRawPktMid
  have hRawPktNew : ReportPacket10 dNew rawRows loc' (optPtr rawAddrs.head?) R rawAddrs := by
    have h1 : ReportPacket10 dMid rawRows loc' (s15.reg (pubReg M 0)) R rawAddrs :=
      reportPacket10_restrict hRawPktMid (fun a ha => by
        have haRaw : a ∈ rawRows := Finmap.mem_keys.mp (hRawKeys ▸ List.mem_toFinset.mpr ha)
        have haNotM : a ∉ ownM' := fun hm => hdOM'Raw a hm haRaw
        rw [hs15Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haRaw)), Finmap.lookup_union_right haNotM])
    rw [hRawHead] at h1
    exact reportPacket10_congr_dir h1 (fun q hq => (hdMid_new q (by
      have : q ∈ UpperChain (l'.pts ∪ r'.pts) := (List.mem_filter.mp hq).1
      have : q ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := vertices_union_subset l'.pts r'.pts (mem_vertexFinset.mpr (mem_upperChain.mp this))
      simpa [I', inputsAt, Inputs.points, mem_upperChain] using this)).symm)
  have q13 : (ifEq (rA2 M) (rA3 M) ((M.replace false).bank 24) ((M.replace true).bank 24)).Runs s14 s15
      (wRep + 1) (max s14.size (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L.length) + repFr.keys.card)) := by
    simp only [inputsAt, Bool.false_eq_true, ↓reduceIte] at hRepRun
    cases hs : side with
    | false =>
      have heq : s14.reg (rA2 M) = s14.reg (rA3 M) := by simp [s14, s13, Store.put, hs]
      rw [hs] at hRepRun; exact ifEq_true heq hRepRun
    | true =>
      have hne : s14.reg (rA2 M) ≠ s14.reg (rA3 M) := by simp [s14, s13, Store.put, hs]
      rw [hs] at hRepRun; exact ifEq_false hne hRepRun
  have hsz15 : s15.size = ownM'.keys.card + R.length + (s9.size - ownM.keys.card) := by
    simp only [Store.size, hs15Heap]
    rw [rows_union_card (rows_disjoint_union_left.mpr ⟨hdOM'Fr, hdRawFr⟩), rows_union_card hdOM'Raw,
      hRawKeys, List.toFinset_card_of_nodup hRawNd, hRawLen, hrepFrCard]; rfl
  -- Step 14: free `retRows` (`L`) via `freeSpine 1 (rRet M) (rA2 M) (rNil M)`
  let postFreeFr : Rows 10 := ownM' ∪ rawRows ∪ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow ∪ savedPendRows ∪ baseRows' ∪ frame
  have hdisRetPost : retRows.Disjoint postFreeFr := by
    intro k hk hm
    rcases Finmap.mem_union.mp hm with h1 | hf
    · rcases Finmap.mem_union.mp h1 with h2 | hb
      · rcases Finmap.mem_union.mp h2 with h3 | hp
        · rcases Finmap.mem_union.mp h3 with h4 | hth
          · rcases Finmap.mem_union.mp h4 with hm' | hraw
            · exact hdOM'Fr k hm' (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk))))))))
            · exact hdRawFr k hraw (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk))))))))
          · exact hdisT1R k (by
              rw [hth1Eq]; rcases Finmap.mem_insert.mp hth with rfl | m4
              · exact Finmap.mem_insert.mpr (.inl rfl)
              · exact Finmap.mem_insert.mpr (.inr (by
                  rcases Finmap.mem_union.mp m4 with h1 | hr
                  · rcases Finmap.mem_union.mp h1 with he | hl
                    · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
                    · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
                  · exact Finmap.mem_union.mpr (.inr hr)))) hk
        · exact hdisRP k hk hp
      · exact hdisRB k hk hb
    · exact hdisRF k hk hf
  have hheap15 : s15.heap = retRows ∪ postFreeFr := by
    rw [hs15Heap]; apply Finmap.ext_lookup; intro k
    by_cases hkr : k ∈ retRows
    · have hnotP : k ∉ postFreeFr := fun mp => hdisRetPost k hkr mp
      have hnotMR : k ∉ ownM' ∪ rawRows := fun m => hnotP (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl m))))))))
      have hnotE : k ∉ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := fun m => hnotP (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr m))))))))
      rw [Finmap.lookup_union_left hkr, Finmap.lookup_union_right hnotMR,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkr)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkr)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkr)), Finmap.lookup_union_right hnotE]
    · rw [Finmap.lookup_union_right hkr]
      by_cases hkmr : k ∈ ownM' ∪ rawRows
      · rw [Finmap.lookup_union_left hkmr,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkmr)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkmr)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkmr)),
          Finmap.lookup_union_left hkmr]
      · rw [Finmap.lookup_union_right hkmr]
        by_cases hke : k ∈ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke)), Finmap.lookup_union_left hke,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hke)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hke)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hke)), Finmap.lookup_union_right hkmr]
        · by_cases hkp : k ∈ savedPendRows
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkp)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkp)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hke hkr),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkp)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkp)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkmr hke)]
          · by_cases hkb : k ∈ baseRows'
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hke hkr) hkp),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hkmr hke) hkp)]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hke hkr) hkp) hkb),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hkmr hke) hkp) hkb)]
  have hs15Ret : s15.reg (rRet M) = optPtr lAddrs.head? := by
    change s15.reg (cReg M 5) = _; rw [hs15cReg 5]; simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hretR]
  have hs15Nil : s15.reg (rNil M) = .nil := by
    change s15.reg (cReg M 8) = _; rw [hs15cReg 8]; simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hnil]
  obtain ⟨s16, q14, hs16Heap, _, hs16Nil, hs16Reg⟩ :=
    freeSpine_runs 1 (rRet M) (rA2 M) (rNil M) (by simp) (by simp) (by simp)
      (s := s15) (cells := retRows) (frame := postFreeFr) hheap15 hdisRetPost hRetKeys hRetNd
      (hs15Ret ▸ packet10_to_spine hRetPkt)
  have hsz16 : s16.size = s15.size - lAddrs.length := by
    have h1 : s15.size = lAddrs.length + s16.size := by
      change s15.heap.keys.card = lAddrs.length + s16.heap.keys.card
      rw [hheap15, hs16Heap, rows_union_card hdisRetPost, hRetKeys, List.toFinset_card_of_nodup hRetNd]
    omega
  have hlLeS9 : ownM.keys.card + lAddrs.length ≤ s9.size := by
    have h1 : s9.size = ownM.keys.card + repFr.keys.card := by
      change s14.heap.keys.card = _; rw [hheap14, rows_union_card hdisOwnRep]
    have h2 : lAddrs.length ≤ repFr.keys.card := by
      rw [← List.toFinset_card_of_nodup hRetNd, ← hRetKeys]
      exact Finset.card_le_card (fun k hk => by
        rw [Finmap.mem_keys] at hk ⊢
        exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk))))))))
    omega
  -- Step 15–16: save rawRep head in rRet, copy rNode -> rA0
  have hs16Pub0 : s16.reg (pubReg M 0) = optPtr rawAddrs.head? := by
    rw [hs16Reg _ (pubReg_ne_cReg M _ _) (pubReg_ne_cReg M _ _) (pubReg_ne_cReg M _ _), hRawHead]
  have hs16Node : s16.reg (rNode M) = .ptr forkNode := by
    rw [hs16Reg _ (by simp) (by simp) (by simp)]
    change s15.reg (cReg M 2) = _; rw [hs15cReg 2]; simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, Store.put]
  have hs16A1 : s16.reg (rA1 M) = .ptr eU := by
    rw [hs16Reg _ (by simp) (by simp) (by simp)]
    change s15.reg (cReg M 11) = _; rw [hs15cReg 11]; simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, Store.put]
  have hs16Stk : s16.reg (rStk M) = parentStk := by
    rw [hs16Reg _ (by simp) (by simp) (by simp)]
    change s15.reg (cReg M 1) = _; rw [hs15cReg 1]; simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, Store.put]
  have hs16Pend : s16.reg (rPend M) = optPtr savedPendAddrs.head? := by
    rw [hs16Reg _ (by simp) (by simp) (by simp)]
    change s15.reg (cReg M 6) = _; rw [hs15cReg 6]; simp [s14, s13, s12, s11, s10, s9, s8, s7, Store.put]
  have hs16Out : s16.reg (rOut M) = savedOut := by
    rw [hs16Reg _ (by simp) (by simp) (by simp)]
    change s15.reg (cReg M 7) = _; rw [hs15cReg 7]; simp [s14, s13, s12, s11, s10, s9, s8, Store.put]
  have hs16Done : s16.reg (rDone M) = .scalar 5 := by
    rw [hs16Reg _ (by simp) (by simp) (by simp)]
    change s15.reg (cReg M 9) = _; rw [hs15cReg 9]; simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, Store.put, hdone]
  have q15 := rCopy_runs s16 (pubReg M 0) (rRet M); let s17 := s16.put (rRet M) (optPtr rawAddrs.head?)
  have hq15 : s16.put (rRet M) (s16.reg (pubReg M 0)) = s17 := by simp [s17, hs16Pub0]
  rw [hq15] at q15
  have q16 := rCopy_runs s17 (rNode M) (rA0 M); let s18 := s17.put (rA0 M) (.ptr forkNode)
  have hq16 : s17.put (rA0 M) (s17.reg (rNode M)) = s18 := by simp [s18, s17, Store.put, hs16Node]
  rw [hq16] at q16
  -- Step 17: `unlinkDllCode M` on `entryRows1.insert forkNode fRow`!
  let mkOld : Point → Option ℕ → Option ℕ → Fin 10 → Word := fun q n p_ =>
    let b_ := t0.handleOf q
    let sd := decide (q ∈ vertexFinset r.pts)
    let bel := if sd then topR b_ else topL b_
    locEntryRow b_ n p_ (loc.locate q) forkNode sd bel (above b_)
  let mkNew : Point → Option ℕ → Option ℕ → Fin 10 → Word := fun q n p_ =>
    let b_ := dNew.base q
    let sd := decide (q ∈ vertexFinset r'.pts)
    let bel := if sd then topR' b_ else topL' b_
    locEntryRow b_ n p_ (loc'.locate q) forkNode sd bel (above b_)
  let mkTmp : Point → Option ℕ → Option ℕ → Fin 10 → Word := fun q n p_ =>
    if q = p then Function.update (mkOld q n p_) 6 .nil else mkNew q n p_
  have hndPtsOld : ((A ++ (eU, p) :: B).map Prod.snd).Nodup := by
    rw [hEntries]; exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  have hmkAgree : ∀ eq_ ∈ A ++ (eU, p) :: B, eq_.1 ≠ eU → ∀ n p_, mkTmp eq_.2 n p_ = mkOld eq_.2 n p_ := by
    intro eq_ hmem hne n p_
    have hqNeP : eq_.2 ≠ p := fun eq => by
      obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hmem
      obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem (show (eU, p) ∈ A ++ (eU, p) :: B by simp)
      have hij := nodup_getElem_inj hndPtsOld (i := i1) (j := i2) (by simpa using hi1) (by simpa using hi2)
        (by simp only [List.getElem_map, h1, h2, eq])
      subst hij; exact hne (congrArg Prod.fst (h1.symm.trans h2))
    have hqOldU : eq_.2 ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem hmem
    have hqOldV : eq_.2 ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqOldU)
    have hqOldLR : eq_.2 ∈ vertexFinset l.pts ∪ vertexFinset r.pts := vertices_union_subset l.pts r.pts hqOldV
    have hqInI : eq_.2 ∈ I.points := by simpa [I, inputsAt, Inputs.points, mem_upperChain] using hqOldLR
    have hqNewV : eq_.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := by
      have hsub : l'.pts ∪ r'.pts ⊆ l.pts ∪ r.pts := Finset.union_subset_union (image_subset_image hSubElemsL) (image_subset_image hSubElemsR)
      have hmIn : eq_.2 ∈ l'.pts ∪ r'.pts := by
        rcases Finset.mem_union.mp hqOldLR with hl | hr
        · cases hs : side with
          | false =>
            simp only [side, hs, ↓reduceIte] at hremChild
            have hm := TNode.handleOf_mem (t := l) (upperVertices_subset _ (mem_vertexFinset.mp hl))
            exact Finset.mem_union_left _ (mem_image.mpr ⟨_, hremChild.1.preserve _ hm hqNeP (.inr hl), rfl⟩)
          | true =>
            simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild
            exact Finset.mem_union_left _ (hremChild.2 ▸ upperVertices_subset _ (mem_vertexFinset.mp hl))
        · cases hs : side with
          | false =>
            simp only [side, hs, ↓reduceIte] at hremChild
            exact Finset.mem_union_right _ (hremChild.2 ▸ upperVertices_subset _ (mem_vertexFinset.mp hr))
          | true =>
            simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild
            have hm := TNode.handleOf_mem (t := r) (upperVertices_subset _ (mem_vertexFinset.mp hr))
            exact Finset.mem_union_right _ (mem_image.mpr ⟨_, hremChild.1.preserve _ hm hqNeP (.inr hr), rfl⟩)
      exact visible_in_child hsub hmIn hqOldV
    have hqNewLR : eq_.2 ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := vertices_union_subset l'.pts r'.pts hqNewV
    have hqInI' : eq_.2 ∈ I'.points := by simpa [I', inputsAt, Inputs.points, mem_upperChain] using hqNewLR
    have hdEq : dNew.base eq_.2 = t0.handleOf eq_.2 := (hOldNew_agree eq_.2 hqInI hqInI').trans (hv.forkDir_eq_handleOf hqOldV)
    have hlocEq_ : loc'.locate eq_.2 = loc.locate eq_.2 := hLocEq eq_.2 (by simpa [I] using hqOldU) (by simpa [I'] using mem_upperChain.mpr (mem_vertexFinset.mp hqNewV))
    have hsdEq : decide (eq_.2 ∈ vertexFinset r'.pts) = decide (eq_.2 ∈ vertexFinset r.pts) := by
      cases hs : side with
      | false => simp only [side, hs, ↓reduceIte] at hremChild; rw [hremChild.2]
      | true =>
        simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild
        by_cases hr' : eq_.2 ∈ vertexFinset r'.pts
        · have hr : eq_.2 ∈ vertexFinset r.pts :=
            (Finset.mem_union.mp hqOldLR).resolve_left (fun hl => Finset.disjoint_left.mp hDisV' (hremChild.2 ▸ hl) hr')
          simp [hr', hr]
        · have hnr : eq_.2 ∉ vertexFinset r.pts := fun hr =>
            hr' ((Finset.mem_union.mp hqNewLR).resolve_left (fun hl' => Finset.disjoint_left.mp hDisV (hremChild.2 ▸ hl') hr))
          simp [hr', hnr]
    have hbelEq : (if decide (eq_.2 ∈ vertexFinset r'.pts) then topR' (dNew.base eq_.2) else topL' (dNew.base eq_.2)) =
        (if decide (eq_.2 ∈ vertexFinset r.pts) then topR (t0.handleOf eq_.2) else topL (t0.handleOf eq_.2)) := by
      rw [hsdEq, hdEq]
      cases hsd : decide (eq_.2 ∈ vertexFinset r.pts) with
      | true =>
        have hsr : eq_.2 ∈ vertexFinset r.pts := of_decide_eq_true hsd
        have hnl : eq_.2 ∉ vertexFinset l.pts := fun hl => Finset.disjoint_left.mp hDisV hl hsr
        have hhr : t0.handleOf eq_.2 = r.handleOf eq_.2 := by
          rw [← hv.forkDir_eq_handleOf hqOldV]; simp only [TNode.forkDir, hnl, ↓reduceIte]
        simp only [↓reduceIte, hhr]; exact hTopRKeep eq_.2 hsr hqNeP
      | false =>
        have hnr : eq_.2 ∉ vertexFinset r.pts := of_decide_eq_false hsd
        have hsl : eq_.2 ∈ vertexFinset l.pts := (Finset.mem_union.mp hqOldLR).resolve_right hnr
        have hhl : t0.handleOf eq_.2 = l.handleOf eq_.2 := by
          rw [← hv.forkDir_eq_handleOf hqOldV]; simp only [TNode.forkDir, hsl, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte, hhl]; exact hTopLKeep eq_.2 hsl hqNeP
    simp only [mkTmp, hqNeP, ↓reduceIte, mkNew, mkOld]
    rw [hbelEq, hdEq, hlocEq_, hsdEq]
  have hDll1 : DLL mkTmp entryRows1 none headOpt (A ++ (eU, p) :: B) := by
    have hE1Eq : entryRows1 = entryRows.insert eU (mkTmp p cN0 cP0) := by
      apply Finmap.ext_lookup; intro k
      by_cases ek : k = eU
      · subst ek; rw [Finmap.lookup_insert, hlkE1]; simp only [eRow1, mkTmp, ↓reduceIte, mkOld, t0, heRowOldEq]
      · rw [Finmap.lookup_insert_of_ne _ ek, hE1Other k ek]
    rw [hE1Eq]
    exact hDllOld.update_point (show (eU, p) ∈ A ++ (eU, p) :: B by simp)
      (by simpa [mkOld, heRowOldEq] using hlkEOld) hmkAgree (fun n' p' eq => by
        simp only [mkTmp, ↓reduceIte]; exact congrArg (fun r => Function.update r 6 .nil) eq)
  let unlFr : Rows 10 := (lh' ∪ rh') ∪ baseRows' ∪ rawRows ∪ (ownM' ∪ savedPendRows ∪ frame)
  have hfNotE1 : forkNode ∉ entryRows1 := fun m => hNotIn' (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl m))))))
  have hdisE1F_unl : (entryRows1.insert forkNode fRow).Disjoint unlFr := by
    intro k hk hu
    have hkInRep : k ∈ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := by
      rcases Finmap.mem_insert.mp hk with rfl | he
      · exact Finmap.mem_insert.mpr (.inl rfl)
      · exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
    have hkT : k ∈ th1 := by
      rw [hth1Eq]; rcases Finmap.mem_insert.mp hk with rfl | he
      · exact Finmap.mem_insert.mpr (.inl rfl)
      · exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))))
    rcases Finmap.mem_union.mp hu with h1 | hrest
    · rcases Finmap.mem_union.mp h1 with h2 | hraw
      · rcases Finmap.mem_union.mp h2 with hlr | hb
        · rcases Finmap.mem_union.mp hlr with hl | hr
          · rcases Finmap.mem_insert.mp hk with rfl | he
            · exact hNotIn' (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl))))
            · exact hDisEL' k he hl
          · rcases Finmap.mem_insert.mp hk with rfl | he
            · exact hNotIn' (Finmap.mem_union.mpr (.inr hr))
            · exact hDisER' k he hr
        · exact hdisT1B k hkT hb
      · exact hdRawFr k hraw (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkInRep))))))))
    · rcases Finmap.mem_union.mp hrest with h2 | hf
      · rcases Finmap.mem_union.mp h2 with hm' | hp
        · exact hdOM'Fr k hm' (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkInRep))))))))
        · exact hdisT1P k hkT hp
      · exact hdisT1F k hkT hf
  have hheap18 : s18.heap = entryRows1.insert forkNode fRow ∪ unlFr := by
    change s16.heap = _; rw [hs16Heap]; dsimp only [postFreeFr, unlFr]
    apply Finmap.ext_lookup; intro k
    by_cases hke : k ∈ entryRows1.insert forkNode fRow
    · have hkNotUnl : k ∉ unlFr := fun mu => hdisE1F_unl k hke mu
      have hnotMR : k ∉ ownM' ∪ rawRows := fun m => (Finmap.mem_union.mp m).elim
        (fun hm' => hkNotUnl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm')))))))
        (fun hraw => hkNotUnl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hraw)))))
      have hkeFull : k ∈ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := by
        rcases Finmap.mem_insert.mp hke with rfl | he
        · exact Finmap.mem_insert.mpr (.inl rfl)
        · exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
      rw [Finmap.lookup_union_left hke,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkeFull)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkeFull)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkeFull)), Finmap.lookup_union_right hnotMR]
      rcases Finmap.mem_insert.mp hke with rfl | he
      · rw [Finmap.lookup_insert, Finmap.lookup_insert]
      · have hne : k ≠ forkNode := fun eq => hfNotE1 (eq ▸ he)
        rw [Finmap.lookup_insert_of_ne _ hne, Finmap.lookup_insert_of_ne _ hne,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl he)), Finmap.lookup_union_left he]
    · rw [Finmap.lookup_union_right hke]
      have hneF : k ≠ forkNode := fun eq => hke (eq ▸ Finmap.mem_insert.mpr (.inl rfl))
      have hnE1 : k ∉ entryRows1 := fun he => hke (Finmap.mem_insert.mpr (.inr he))
      by_cases hklr : k ∈ lh' ∪ rh'
      · have hnotMR : k ∉ ownM' ∪ rawRows := fun m => (Finmap.mem_union.mp m).elim
          (fun hm' => hdOM'Fr k hm' (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (by
            rcases Finmap.mem_union.mp hklr with hl | hr
            · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
            · exact Finmap.mem_union.mpr (.inr hr)))))))))))))
          (fun hraw => hdRawFr k hraw (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (by
            rcases Finmap.mem_union.mp hklr with hl | hr
            · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
            · exact Finmap.mem_union.mpr (.inr hr)))))))))))))
        have hkFull : k ∈ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := Finmap.mem_insert.mpr (.inr (by
          rcases Finmap.mem_union.mp hklr with hl | hr
          · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
          · exact Finmap.mem_union.mpr (.inr hr)))
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkFull)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkFull)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkFull)), Finmap.lookup_union_right hnotMR,
          Finmap.lookup_insert_of_ne _ hneF,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hklr)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hklr)), Finmap.lookup_union_left hklr]
        rcases Finmap.mem_union.mp hklr with hl | hr
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hl)), Finmap.lookup_union_right hnE1, Finmap.lookup_union_left hl]
        · have hnL : k ∉ lh' := fun ml => hDisLR' k ml hr
          rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnE1 hnL), Finmap.lookup_union_right hnL]
      · have hnFull : k ∉ (entryRows1 ∪ lh' ∪ rh').insert forkNode fRow := fun m =>
          (Finmap.mem_insert.mp m).elim hneF (fun m2 => (Finmap.mem_union.mp m2).elim
            (fun m3 => (Finmap.mem_union.mp m3).elim hnE1 (fun ml => hklr (Finmap.mem_union.mpr (.inl ml))))
            (fun mr => hklr (Finmap.mem_union.mpr (.inr mr))))
        by_cases hkb : k ∈ baseRows'
        · have hnotMR : k ∉ ownM' ∪ rawRows := fun m => (Finmap.mem_union.mp m).elim
            (fun hm' => hdOM'Fr k hm' (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkb)))))
            (fun hraw => hdRawFr k hraw (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkb)))))
          have hnotP : k ∉ savedPendRows := fun mp => hdisPB k mp hkb
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnotMR hnFull) hnotP),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkb)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hklr]
        · by_cases hkraw : k ∈ rawRows
          · have hnotM' : k ∉ ownM' := fun hm' => hdOM'Raw k hm' hkraw
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkraw)))))))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkraw)))))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkraw)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkraw)), Finmap.lookup_union_right hnotM',
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkraw)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hklr hkb)]
          · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hklr hkb) hkraw)]
            by_cases hkm' : k ∈ ownM'
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkm')))))))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkm')))))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkm')))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkm')), Finmap.lookup_union_left hkm',
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkm')), Finmap.lookup_union_left hkm']
            · by_cases hkp : k ∈ savedPendRows
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkp)))),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkp)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hkm' hkraw) hnFull),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkp)), Finmap.lookup_union_right hkm']
              · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim (fun m4 => (Finmap.mem_union.mp m4).elim hkm' hkraw) hnFull) hkp) hkb),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkm' hkp)]
  have hlenOld : (UpperChain (l.pts ∪ r.pts)).length = (A ++ (eU, p) :: B).length := by rw [← hEntries, List.length_map]
  obtain ⟨s19, entryRows2, q17, hs19Heap, hdisE2Unl, hfNotE2, hDll2Tmp, hs19A0, hs19A2, hs19A3, hpres19⟩ :=
    unlinkDll_runs M (mkRowFn := mkTmp)
      (fun x n n' p_ => by dsimp only [mkTmp]; split_ifs <;> (funext k; fin_cases k <;> simp [mkOld, mkNew, locEntryRow, mkRow]))
      (fun x n p_ p' => by dsimp only [mkTmp]; split_ifs <;> (funext k; fin_cases k <;> simp [mkOld, mkNew, locEntryRow, mkRow]))
      (fun x n p_ => by dsimp only [mkTmp]; split_ifs <;> simp [mkOld, mkNew, locEntryRow, mkRow])
      (fun x n p_ => by dsimp only [mkTmp]; split_ifs <;> simp [mkOld, mkNew, locEntryRow, mkRow])
      hDll1 hfNotE1 (by simp [fRow, forkNodeRow, mkRow, hlenOld]) (by simp [fRow, forkNodeRow, mkRow])
      hdisE1F_unl hheap18 (by simp [s18, Store.put]) (by simp [s18, s17, Store.put, hs16A1]) (by simp [s18, s17, Store.put, hs16Nil])
  have hsz19 : s19.size ≤ s16.size := q17.output_size
  let headAB := (A ++ B).head?.map Prod.fst
  let fRow2 := Function.update (Function.update fRow 2 (optPtr headAB)) 1 (.scalar ((A ++ B).length : ℝ))
  have hDll2 : DLL mkNew entryRows2 none headAB (A ++ B) := hDll2Tmp.congr (fun ax hax n p_ => by
    have hne : ax.2 ≠ p := fun eq => by
      rw [List.map_append, List.map_cons, List.nodup_append] at hndPtsOld
      rcases List.mem_append.mp hax with hA | hB
      · exact hndPtsOld.2.2 p (List.mem_map.mpr ⟨ax, hA, eq⟩) p (.head _) rfl
      · exact (List.nodup_cons.mp hndPtsOld.2.1).1 (List.mem_map.mpr ⟨ax, hB, eq⟩)
    simp [mkTmp, hne])
  -- Steps 18–19: copy rRet -> rA1, rPend -> rA4
  have hs19Ret : s19.reg (rRet M) = optPtr rawAddrs.head? := by
    have := hpres19 ⟨5, by decide⟩; dsimp only at this
    change s19.reg (cReg M ⟨5, by omega⟩) = _; rw [this]; simp [s18, s17, Store.put]
  have hs19Pend : s19.reg (rPend M) = optPtr savedPendAddrs.head? := by
    have := hpres19 ⟨6, by decide⟩; dsimp only at this
    change s19.reg (cReg M ⟨6, by omega⟩) = _; rw [this]; simp [s18, s17, Store.put, hs16Pend]
  have hs19Nil : s19.reg (rNil M) = .nil := by
    have := hpres19 ⟨8, by decide⟩; dsimp only at this
    change s19.reg (cReg M ⟨8, by omega⟩) = _; rw [this]; simp [s18, s17, Store.put, hs16Nil]
  have q18 := rCopy_runs s19 (rRet M) (rA1 M); let s20 := s19.put (rA1 M) (optPtr rawAddrs.head?)
  have hq18 : s19.put (rA1 M) (s19.reg (rRet M)) = s20 := by simp [s20, hs19Ret]
  rw [hq18] at q18
  have q19 := rCopy_runs s20 (rPend M) (rA4 M); let s21 := s20.put (rA4 M) (optPtr savedPendAddrs.head?)
  have hq19 : s20.put (rA4 M) (s20.reg (rPend M)) = s21 := by simp [s21, s20, Store.put, hs19Pend]
  rw [hq19] at q19
  -- Step 20: `spliceReportCode M`!
  let abL0 := Function.update (fun x => if x ∈ l.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == x)).map Prod.fst else none) b none
  let abR0 := Function.update (fun x => if x ∈ r.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == x)).map Prod.fst else none) b none
  have hR_sub : ∀ q ∈ R, q ∈ UpperChain (l'.pts ∪ r'.pts) := fun q hq => (List.mem_filter.mp hq).1
  have hR_nd : R.Nodup := ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
  have hR_notOld : ∀ q ∈ R, q ∉ UpperChain (l.pts ∪ r.pts) := fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2
  have hAbR : ∀ q ∈ R, above (dNew.base q) = none := by
    intro q hq
    by_contra hne
    obtain ⟨q0, hq0V, hq0Eq⟩ := hAbOrig (dNew.base q) hne
    have hq0U : q0 ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp hq0V)
    have hq0NeP : q0 ≠ p := fun eq => hne (hq0Eq.symm.trans (eq ▸ hbEq.symm) ▸ habB)
    have hq0InI : q0 ∈ I.points := by simpa [I, inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l.pts r.pts hq0V
    have hqInI' : q ∈ I'.points := by simpa [I', inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l'.pts r'.pts (mem_vertexFinset.mpr (mem_upperChain.mp (hR_sub q hq)))
    have hq0InI' : q0 ∈ I'.points := by
      have hq0LR := vertices_union_subset l.pts r.pts hq0V
      have : q0 ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := by
        cases hs : side with
        | false =>
          simp only [side, hs, ↓reduceIte] at hremChild
          rcases Finset.mem_union.mp hq0LR with hl | hr
          · have hm := TNode.handleOf_mem (t := l) (upperVertices_subset _ (mem_vertexFinset.mp hl))
            exact Finset.mem_union_left _ (visible_in_child hremChild.1.pts_subset (mem_image.mpr ⟨_, hremChild.1.preserve _ hm hq0NeP (.inr hl), rfl⟩) hl)
          · exact Finset.mem_union_right _ (hremChild.2 ▸ hr)
        | true =>
          simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild
          rcases Finset.mem_union.mp hq0LR with hl | hr
          · exact Finset.mem_union_left _ (hremChild.2 ▸ hl)
          · have hm := TNode.handleOf_mem (t := r) (upperVertices_subset _ (mem_vertexFinset.mp hr))
            exact Finset.mem_union_right _ (visible_in_child hremChild.1.pts_subset (mem_image.mpr ⟨_, hremChild.1.preserve _ hm hq0NeP (.inr hr), rfl⟩) hr)
      simpa [I', inputsAt, Inputs.points, mem_upperChain] using this
    have hq0Eq' : dNew.base q0 = dNew.base q := (hOldNew_agree q0 hq0InI hq0InI').trans ((hv.forkDir_eq_handleOf hq0V).trans hq0Eq)
    have hqEq : q0 = q := TNode.Valid.forkDir_injOn hvL' hvR' hDisA'
      (Finset.mem_coe.mpr (by simpa [I', inputsAt, Inputs.points, mem_upperChain] using hq0InI'))
      (Finset.mem_coe.mpr (by simpa [I', inputsAt, Inputs.points, mem_upperChain] using hqInI')) hq0Eq'
    exact hR_notOld q hq (hqEq ▸ hq0U)
  have hBaseR : ∀ q ∈ R,
      let b_ := dNew.base q
      let leafB := if b_ ∈ l'.addrs then leafL' b_ else leafR' b_
      let topB := if b_ ∈ l'.addrs then topL' b_ else topR' b_
      ∃ row, baseRows'.lookup b_ = some row ∧ row 6 = optPtr (leafB.map Prod.fst) ∧ row 8 = optPtr topB := by
    intro q hq
    have hqV' : q ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := vertices_union_subset l'.pts r'.pts (mem_vertexFinset.mpr (mem_upperChain.mp (hR_sub q hq)))
    have hnotFind : ∀ x, (x = dNew.base q) → ((A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == x)) = none := by
      intro x hx; subst hx
      apply List.find?_eq_none.mpr; intro eq_ hmem
      simp only [beq_iff_eq]; intro eqH
      have hq0U : eq_.2 ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem hmem
      have hq0V : eq_.2 ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hq0U)
      by_cases hqp : eq_.2 = p
      · have hpInT0 : p ∈ t0.pts := by rw [TNode.pts_fork]; exact upperVertices_subset _ (mem_vertexFinset.mp hpV)
        have hpe := TNode.handleOf_mem hpInT0
        have hqe : (dNew.base q, q) ∈ l'.elems ∪ r'.elems := by
          rcases Finset.mem_union.mp hqV' with hl' | hr'
          · exact Finset.mem_union_left _ (by simp only [dNew, TNode.forkDir, hl', ↓reduceIte]; exact TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hl')))
          · have hnl' : q ∉ vertexFinset l'.pts := fun hl => Finset.disjoint_left.mp hDisV' hl hr'
            exact Finset.mem_union_right _ (by simp only [dNew, TNode.forkDir, hnl', ↓reduceIte]; exact TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hr')))
        have hqe0 : (dNew.base q, q) ∈ t0.elems := Finset.union_subset_union hSubElemsL hSubElemsR hqe
        have hEqH : t0.handleOf p = dNew.base q := hqp ▸ eqH
        have heqElem := hv.addr_unique hpe hqe0 hEqH
        exact hR_notOld q hq ((show p = q from congrArg Prod.snd heqElem) ▸ hpU)
      · have hq0InI : eq_.2 ∈ I.points := by simpa [I, inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l.pts r.pts hq0V
        have hq0LR := vertices_union_subset l.pts r.pts hq0V
        have hq0NewLR : eq_.2 ∈ vertexFinset l'.pts ∪ vertexFinset r'.pts := by
          cases hs : side with
          | false =>
            simp only [side, hs, ↓reduceIte] at hremChild
            rcases Finset.mem_union.mp hq0LR with hl | hr
            · have hm := TNode.handleOf_mem (t := l) (upperVertices_subset _ (mem_vertexFinset.mp hl))
              exact Finset.mem_union_left _ (visible_in_child hremChild.1.pts_subset (mem_image.mpr ⟨_, hremChild.1.preserve _ hm hqp (.inr hl), rfl⟩) hl)
            · exact Finset.mem_union_right _ (hremChild.2 ▸ hr)
          | true =>
            simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild
            rcases Finset.mem_union.mp hq0LR with hl | hr
            · exact Finset.mem_union_left _ (hremChild.2 ▸ hl)
            · have hm := TNode.handleOf_mem (t := r) (upperVertices_subset _ (mem_vertexFinset.mp hr))
              exact Finset.mem_union_right _ (visible_in_child hremChild.1.pts_subset (mem_image.mpr ⟨_, hremChild.1.preserve _ hm hqp (.inr hr), rfl⟩) hr)
        have hq0InI' : eq_.2 ∈ I'.points := by simpa [I', inputsAt, Inputs.points, mem_upperChain] using hq0NewLR
        have hq0Eq' : dNew.base eq_.2 = dNew.base q := (hOldNew_agree eq_.2 hq0InI hq0InI').trans ((hv.forkDir_eq_handleOf hq0V).trans eqH)
        have hqEq := TNode.Valid.forkDir_injOn hvL' hvR' hDisA' (Finset.mem_coe.mpr hq0NewLR) (Finset.mem_coe.mpr hqV') hq0Eq'
        exact hR_notOld q hq (hqEq ▸ hq0U)
    rcases Finset.mem_union.mp hqV' with hl' | hr'
    · have hm := TNode.handleOf_mem (t := l') (upperVertices_subset _ (mem_vertexFinset.mp hl'))
      have hbInL' : l'.handleOf q ∈ l'.addrs := mem_image_of_mem Prod.fst hm
      have hfd : dNew.base q = l'.handleOf q := by simp only [dNew, TNode.forkDir, hl', ↓reduceIte]
      have habNone : abL0 (l'.handleOf q) = none := by
        dsimp only [abL0]; by_cases eqb : l'.handleOf q = b
        · simp [eqb]
        · simp only [Function.update_of_ne eqb]; split_ifs
          · rw [← hfd, hnotFind _ rfl]; rfl
          · rfl
      obtain ⟨row, lk, _, _, _, r6, _, r8⟩ := hsbL' _ hm
      exact ⟨row, by rw [hfd]; exact lk, by simpa [hfd, hbInL'] using r6, by simpa [hfd, hbInL'] using r8 habNone⟩
    · have hnl' : q ∉ vertexFinset l'.pts := fun hl => Finset.disjoint_left.mp hDisV' hl hr'
      have hm := TNode.handleOf_mem (t := r') (upperVertices_subset _ (mem_vertexFinset.mp hr'))
      have hbInR' : r'.handleOf q ∈ r'.addrs := mem_image_of_mem Prod.fst hm
      have hbNotL' : r'.handleOf q ∉ l'.addrs := fun m => Finset.disjoint_left.mp hDisA' m hbInR'
      have hfd : dNew.base q = r'.handleOf q := by simp only [dNew, TNode.forkDir, hnl', ↓reduceIte]
      have habNone : abR0 (r'.handleOf q) = none := by
        dsimp only [abR0]; by_cases eqb : r'.handleOf q = b
        · simp [eqb]
        · simp only [Function.update_of_ne eqb]; split_ifs
          · rw [← hfd, hnotFind _ rfl]; rfl
          · rfl
      obtain ⟨row, lk, _, _, _, r6, _, r8⟩ := hsbR' _ hm
      exact ⟨row, by rw [hfd]; exact lk, by simpa [hfd, hbNotL'] using r6, by simpa [hfd, hbNotL'] using r8 habNone⟩
  let splFr : Rows 10 := ownM' ∪ savedPendRows ∪ frame
  have hdisSpl_E2L : (entryRows2.insert forkNode fRow2).Disjoint lh' := fun k hk hl =>
    hdisE2Unl k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hl))))))))
  have hdisSpl_E2R : (entryRows2.insert forkNode fRow2).Disjoint rh' := fun k hk hr =>
    hdisE2Unl k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hr))))))))
  have hdisSpl_E2B : (entryRows2.insert forkNode fRow2).Disjoint baseRows' := fun k hk hb =>
    hdisE2Unl k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))))
  have hdisSpl_E2O : (entryRows2.insert forkNode fRow2).Disjoint rawRows := fun k hk ho =>
    hdisE2Unl k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ho))))
  have hdisSpl_E2F : (entryRows2.insert forkNode fRow2).Disjoint splFr := fun k hk hf =>
    hdisE2Unl k hk (Finmap.mem_union.mpr (.inr hf))
  have hLInT : ∀ k ∈ lh', k ∈ th1 := fun k hk => hth1Eq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk)))))
  have hRInT : ∀ k ∈ rh', k ∈ th1 := fun k hk => hth1Eq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hk)))
  have hLInRep : ∀ k ∈ lh', k ∈ repFr := fun k hk =>
    Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk)))))))))))))
  have hRInRep : ∀ k ∈ rh', k ∈ repFr := fun k hk =>
    Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hk)))))))))))
  have hBInRep : ∀ k ∈ baseRows', k ∈ repFr := fun k hk => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk)))
  have hdisSpl_LB : lh'.Disjoint baseRows' := fun k hl hb => hdisT1B k (hLInT k hl) hb
  have hdisSpl_LO : lh'.Disjoint rawRows := fun k hl ho => hdRawFr k ho (hLInRep k hl)
  have hdisSpl_LF : lh'.Disjoint splFr := fun k hl hf => (Finmap.mem_union.mp hf).elim (fun h1 => (Finmap.mem_union.mp h1).elim (fun hm' => hdOM'Fr k hm' (hLInRep k hl)) (fun hp => hdisT1P k (hLInT k hl) hp)) (fun hfr => hdisT1F k (hLInT k hl) hfr)
  have hdisSpl_RB : rh'.Disjoint baseRows' := fun k hr hb => hdisT1B k (hRInT k hr) hb
  have hdisSpl_RO : rh'.Disjoint rawRows := fun k hr ho => hdRawFr k ho (hRInRep k hr)
  have hdisSpl_RF : rh'.Disjoint splFr := fun k hr hf => (Finmap.mem_union.mp hf).elim (fun h1 => (Finmap.mem_union.mp h1).elim (fun hm' => hdOM'Fr k hm' (hRInRep k hr)) (fun hp => hdisT1P k (hRInT k hr) hp)) (fun hfr => hdisT1F k (hRInT k hr) hfr)
  have hdisSpl_BO : baseRows'.Disjoint rawRows := fun k hb ho => hdRawFr k ho (hBInRep k hb)
  have hdisSpl_BF : baseRows'.Disjoint splFr := fun k hb hf => (Finmap.mem_union.mp hf).elim (fun h1 => (Finmap.mem_union.mp h1).elim (fun hm' => hdOM'Fr k hm' (hBInRep k hb)) (fun hp => hdisPB k hp hb)) (fun hfr => hdisBF k hb hfr)
  have hdisSpl_OF : rawRows.Disjoint splFr := fun k ho hf => (Finmap.mem_union.mp hf).elim (fun h1 => (Finmap.mem_union.mp h1).elim (fun hm' => hdOM'Raw k hm' ho) (fun hp => hdRawFr k ho (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hp)))))))) (fun hfr => hdRawFr k ho (Finmap.mem_union.mpr (.inr hfr)))
  have hheap21 : s21.heap = entryRows2.insert forkNode fRow2 ∪ (lh' ∪ rh') ∪ baseRows' ∪ rawRows ∪ splFr := by
    change s19.heap = _; rw [hs19Heap]; dsimp only [unlFr, splFr, fRow2, headAB]
    simp only [rows_union_assoc]
  obtain ⟨s22, entryRows', lh'', rh'', baseRows'', segList, abL', abR',
      q20, hs22Heap, hfNotE', hkL'', hkR'', hkB'', hdE'L'', hdE'R'', hdE'B'', hdE'Raw', hdE'Spl,
      hSegMap, hDll', hL'', hR'', habL'Eq, habR'Eq, hB''Out, hB''In, hs22A4, hpres22⟩ :=
    spliceReport_runs M (tailWord := optPtr savedPendAddrs.head?) hvL' hvR' hDisA' hDisV' hL' hR' hR_sub hR_nd hAbR hBaseR hDll2 hfNotE2
      (by simp [fRow2]) (by simp [fRow2]) (by simp [fRow2, fRow, forkNodeRow, mkRow]) hRawPktNew
      hDisLR' hdisSpl_E2L hdisSpl_E2R hdisSpl_E2B hdisSpl_E2O hdisSpl_E2F
      hdisSpl_LB hdisSpl_LO hdisSpl_LF hdisSpl_RB hdisSpl_RO hdisSpl_RF hdisSpl_BO hdisSpl_BF hdisSpl_OF
      hheap21 (by simp [s21, s20, Store.put, hs19A0]) (by simp [s21, s20, Store.put])
      (by simp [s21, s20, Store.put, hs19A2]) (by simp [s21, s20, Store.put, hs19A3])
      (by simp [s21, Store.put]) (by simp [s21, s20, Store.put, hs19Nil])
  -- Steps 21–22: rPend := rA4, rMode := 2
  have q21 := rCopy_runs s22 (rA4 M) (rPend M)
  let newPendHead := if rawAddrs = [] then optPtr savedPendAddrs.head? else optPtr rawAddrs.head?
  let s23 := s22.put (rPend M) newPendHead
  have hq21 : s22.put (rPend M) (s22.reg (rA4 M)) = s23 := by simp [s23, newPendHead, hs22A4]
  rw [hq21] at q21
  have q22 := rConst_runs s23 2 (rMode M); let t := s23.put (rMode M) (.scalar 2)
  -- Peak algebra!
  let s0Size := (th1 ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card
  let repPeak := M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L.length) + (s0Size - ownM.keys.card)
  let splPeak := s0Size - ownM.keys.card + ownM'.keys.card - lAddrs.length + 2 * R.length
  let P := max s.size (max repPeak splPeak)
  have hP_s : s.size ≤ P := le_max_left _ _
  have hP_rep : repPeak ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hP_spl : splPeak ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  have hsz15Le : s15.size ≤ P := (hRepRun.output_size).trans (by rw [hrepFrCard]; exact hP_rep)
  have hsz16Le : s16.size ≤ P := (q14.output_size).trans hsz15Le
  have hsz19Le : s19.size ≤ P := hsz19.trans hsz16Le
  have hsz19R : s19.size + R.length ≤ P := by
    have : s16.size + R.length = splPeak := by omega
    omega
  have hsz22Le : s22.size ≤ P := (q20.output_size).trans hsz19R
  have hwfBody : (seqList (rNil M) [
      rCopy (rStk M) (rA0 M), rRead (rA0 M) 1 (rStk M), rRead (rA0 M) 2 (rNode M),
      rRead (rA0 M) 3 (rA1 M), rRead (rA0 M) 4 (rPend M), rRead (rA0 M) 5 (rOut M),
      rFree (rA0 M), rRead (rNode M) 5 (pubReg M 9), rRead (rA1 M) 3 (pubReg M 0),
      rCopy (rRet M) (pubReg M 1), rRead (rA1 M) 5 (rA2 M), rConst 0 (rA3 M),
      ifEq (rA2 M) (rA3 M) ((M.replace false).bank 24) ((M.replace true).bank 24),
      freeSpine 1 (rRet M) (rA2 M) (rNil M), rCopy (pubReg M 0) (rRet M),
      rCopy (rNode M) (rA0 M), unlinkDllCode M, rCopy (rRet M) (rA1 M),
      rCopy (rPend M) (rA4 M), spliceReportCode M, rCopy (rA4 M) (rPend M),
      rConst 2 (rMode M)]).Runs s2 t (wRep + 7 * lAddrs.length + 65 * R.length + 103) P := by
    have c : (seqList (rNil M) [
        rCopy (rStk M) (rA0 M), rRead (rA0 M) 1 (rStk M), rRead (rA0 M) 2 (rNode M),
        rRead (rA0 M) 3 (rA1 M), rRead (rA0 M) 4 (rPend M), rRead (rA0 M) 5 (rOut M),
        rFree (rA0 M), rRead (rNode M) 5 (pubReg M 9), rRead (rA1 M) 3 (pubReg M 0),
        rCopy (rRet M) (pubReg M 1), rRead (rA1 M) 5 (rA2 M), rConst 0 (rA3 M),
        ifEq (rA2 M) (rA3 M) ((M.replace false).bank 24) ((M.replace true).bank 24),
        freeSpine 1 (rRet M) (rA2 M) (rNil M), rCopy (pubReg M 0) (rRet M),
        rCopy (rNode M) (rA0 M), unlinkDllCode M, rCopy (rRet M) (rA1 M),
        rCopy (rPend M) (rA4 M), spliceReportCode M, rCopy (rA4 M) (rPend M),
        rConst 2 (rMode M)]).Runs s2 t _ P :=
      seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q2.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q3.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q4.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q5.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q6.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q7.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q8.mono le_rfl (hsz9.trans hP_s))
      (seqList_cons_le (rNil M) (q9.mono le_rfl (by change s9.size ≤ _; exact hsz9.trans hP_s))
      (seqList_cons_le (rNil M) (q10.mono le_rfl (by change s9.size ≤ _; exact hsz9.trans hP_s))
      (seqList_cons_le (rNil M) (q11.mono le_rfl (by change s9.size ≤ _; exact hsz9.trans hP_s))
      (seqList_cons_le (rNil M) (q12.mono le_rfl (by change s9.size ≤ _; exact hsz9.trans hP_s))
      (seqList_cons_le (rNil M) (q13.mono le_rfl (max_le (by change s9.size ≤ _; exact hsz9.trans hP_s) (by rw [hrepFrCard]; exact hP_rep)))
      (seqList_cons_le (rNil M) (q14.mono le_rfl hsz15Le)
      (seqList_cons_le (rNil M) (q15.mono le_rfl hsz16Le)
      (seqList_cons_le (rNil M) (q16.mono le_rfl (by change s16.size ≤ _; exact hsz16Le))
      (seqList_cons_le (rNil M) (q17.mono le_rfl (by change s16.size ≤ _; exact hsz16Le))
      (seqList_cons_le (rNil M) (q18.mono le_rfl hsz19Le)
      (seqList_cons_le (rNil M) (q19.mono le_rfl (by change s19.size ≤ _; exact hsz19Le))
      (seqList_cons_le (rNil M) (q20.mono le_rfl (by change s19.size + R.length ≤ _; exact hsz19R))
      (seqList_pair_le (rNil M) (q21.mono le_rfl hsz22Le)
        (q22.mono le_rfl (by change s22.size ≤ _; exact hsz22Le))))))))))))))))))))))
    exact c.mono (returnFork_work_arith wRep lAddrs.length R.length) le_rfl
  have hretStep : (returnStep M).Runs s0 t (wRep + 7 * lAddrs.length + 65 * R.length + 109) P := by
    exact (ifEq_false hneStk
      (seqList_cons_le (p := P) (rNil M) (p1.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_pair_le (p := P) (rNil M) (p2.mono le_rfl (by change s.size ≤ _; exact hP_s))
      ((ifEq_true heqKind hwfBody).mono le_rfl (max_le (by change s.size ≤ _; exact hP_s) le_rfl))))).mono
      (returnFork_work_arith2 wRep lAddrs.length R.length) (max_le (by change s.size ≤ _; exact hP_s) le_rfl)
  have hstep := dispatch_mode1 hmode hdone hretStep
  -- Mathematical postconditions: `t'.Valid M`, `TRemoval`, `TreeRep.fork`, `SubBase`, `Packet10`!
  let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
  have hv' : t'.Valid M := ⟨hvL', hvR', hDisA', hDisV', hRepNew'⟩
  have hremFork : TNode.TRemoval live t0 t' p := by
    cases hs : side with
    | false =>
      simp only [side, hs, ↓reduceIte] at hremChild
      have hpNotR : p ∉ r.pts := fun h => of_decide_eq_false hs (visible_in_child subset_union_right h hpV)
      have := hremChild.1.union (d := false) (dir := dir) (dir' := dir) (loc := loc) (loc' := loc')
        (phi := phiM) (phi' := phiM') (own := ownM) (own' := ownM') hpNotR
      simpa [TNode.forkAt, t0, t', hremChild.2] using this
    | true =>
      simp only [side, hs, Bool.true_eq_false, ↓reduceIte] at hremChild
      have hpR : p ∈ vertexFinset r.pts := of_decide_eq_true hs
      have hpNotL : p ∉ l.pts := fun h => Finset.disjoint_left.mp hDisV (visible_in_child subset_union_left h hpV) hpR
      have := hremChild.1.union (d := true) (dir := dir) (dir' := dir) (loc := loc) (loc' := loc')
        (phi := phiM) (phi' := phiM') (own := ownM) (own' := ownM') hpNotL
      simpa [TNode.forkAt, t0, t', hremChild.2] using this
  have hEntries' : (A ++ segList ++ B).map Prod.snd = UpperChain (l'.pts ∪ r'.pts) := by
    have hbefore : UpperChain (l.pts ∪ r.pts) = A.map Prod.snd ++ p :: B.map Prod.snd := by
      rw [← hEntries]; simp [List.map_append]
    have hsp := hremFork.splice (by rw [TNode.pts_fork]; exact hbefore)
    dsimp only [t0, t'] at hsp
    simp only [TNode.pts_fork] at hsp
    rw [List.map_append, List.map_append, hSegMap, hsp]
  let head' := (A ++ segList ++ B).head?.map Prod.fst
  let fRow' := forkNodeRow isProper (UpperChain (l'.pts ∪ r'.pts)).length head' leftNode rightNode dir
  have hfRow'Eq : Function.update (Function.update fRow2 1 (.scalar ((A ++ segList ++ B).length : ℝ))) 2 (optPtr head') = fRow' := by
    have hlen' : (UpperChain (l'.pts ∪ r'.pts)).length = (A ++ segList ++ B).length := by rw [← hEntries', List.length_map]
    funext k; fin_cases k <;> simp [fRow2, fRow, fRow', forkNodeRow, mkRow, hlen', head']
  -- Build `th'`, `pendRows'`, disjointness, and heap equality
  let rawRows' := updField rawRows rawAddrs.getLast? 1 (optPtr savedPendAddrs.head?)
  let pendRows' := rawRows' ∪ savedPendRows
  let th' := (entryRows' ∪ ownM' ∪ lh'' ∪ rh'').insert forkNode fRow'
  have hdisL''R'' : lh''.Disjoint rh'' := by rw [rows_disjoint_iff_keys, hkL'', hkR'', ← rows_disjoint_iff_keys]; exact hDisLR'
  have hdisOM'L'' : ownM'.Disjoint lh'' := fun k hm hl => hdOM'Fr k hm (hLInRep k (Finmap.mem_keys.mp (hkL'' ▸ Finmap.mem_keys.mpr hl)))
  have hdisOM'R'' : ownM'.Disjoint rh'' := fun k hm hr => hdOM'Fr k hm (hRInRep k (Finmap.mem_keys.mp (hkR'' ▸ Finmap.mem_keys.mpr hr)))
  have hdisE'OM' : entryRows'.Disjoint ownM' := fun k he hm => hdE'Spl k (Finmap.mem_insert.mpr (.inr he)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm))))
  have hdisE'L'' : entryRows'.Disjoint lh'' := fun k he hl => hdE'L'' k (Finmap.mem_insert.mpr (.inr he)) hl
  have hdisE'R'' : entryRows'.Disjoint rh'' := fun k he hr => hdE'R'' k (Finmap.mem_insert.mpr (.inr he)) hr
  have hfNotOM' : forkNode ∉ ownM' := fun hm => hdE'Spl forkNode (Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm))))
  have hfNotL'' : forkNode ∉ lh'' := fun hl => hdE'L'' forkNode (Finmap.mem_insert.mpr (.inl rfl)) hl
  have hfNotR'' : forkNode ∉ rh'' := fun hr => hdE'R'' forkNode (Finmap.mem_insert.mpr (.inl rfl)) hr
  have hfNotUnion : forkNode ∉ entryRows' ∪ ownM' ∪ lh'' ∪ rh'' := fun m =>
    (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hfNotE' hfNotOM') hfNotL'') hfNotR''
  have hraw'Keys : rawRows'.keys = rawRows.keys := updField_keys ..
  have hdisRaw'Saved : rawRows'.Disjoint savedPendRows := by
    rw [rows_disjoint_iff_keys, hraw'Keys, ← rows_disjoint_iff_keys]
    exact fun k ho hp => hdRawFr k ho (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hp))))))
  have hdisTh'P : th'.Disjoint pendRows' := by
    intro k hk hp
    rcases Finmap.mem_union.mp hp with hraw | hsav
    · rcases Finmap.mem_insert.mp hk with rfl | h1
      · exact hdE'Raw' k (Finmap.mem_insert.mpr (.inl rfl)) hraw
      · rcases Finmap.mem_union.mp h1 with h2 | hr
        · rcases Finmap.mem_union.mp h2 with h3 | hl
          · rcases Finmap.mem_union.mp h3 with he | hm
            · exact hdE'Raw' k (Finmap.mem_insert.mpr (.inr he)) hraw
            · exact hdOM'Raw k hm (Finmap.mem_keys.mp (hraw'Keys ▸ Finmap.mem_keys.mpr hraw))
          · exact hdisSpl_LO k (Finmap.mem_keys.mp (hkL'' ▸ Finmap.mem_keys.mpr hl)) (Finmap.mem_keys.mp (hraw'Keys ▸ Finmap.mem_keys.mpr hraw))
        · exact hdisSpl_RO k (Finmap.mem_keys.mp (hkR'' ▸ Finmap.mem_keys.mpr hr)) (Finmap.mem_keys.mp (hraw'Keys ▸ Finmap.mem_keys.mpr hraw))
    · rcases Finmap.mem_insert.mp hk with rfl | h1
      · exact hdE'Spl k (Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hsav))))
      · rcases Finmap.mem_union.mp h1 with h2 | hr
        · rcases Finmap.mem_union.mp h2 with h3 | hl
          · rcases Finmap.mem_union.mp h3 with he | hm
            · exact hdE'Spl k (Finmap.mem_insert.mpr (.inr he)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hsav))))
            · exact hdOM'Fr k hm (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hsav))))))
          · exact hdisT1P k (hLInT k (Finmap.mem_keys.mp (hkL'' ▸ Finmap.mem_keys.mpr hl))) hsav
        · exact hdisT1P k (hRInT k (Finmap.mem_keys.mp (hkR'' ▸ Finmap.mem_keys.mpr hr))) hsav
  have hdisTh'B : th'.Disjoint baseRows'' := by
    intro k hk hb
    have hb' : k ∈ baseRows' := Finmap.mem_keys.mp (hkB'' ▸ Finmap.mem_keys.mpr hb)
    rcases Finmap.mem_insert.mp hk with rfl | h1
    · exact hdE'B'' k (Finmap.mem_insert.mpr (.inl rfl)) hb
    · rcases Finmap.mem_union.mp h1 with h2 | hr
      · rcases Finmap.mem_union.mp h2 with h3 | hl
        · rcases Finmap.mem_union.mp h3 with he | hm
          · exact hdE'B'' k (Finmap.mem_insert.mpr (.inr he)) hb
          · exact hdOM'Fr k hm (hBInRep k hb')
        · exact hdisT1B k (hLInT k (Finmap.mem_keys.mp (hkL'' ▸ Finmap.mem_keys.mpr hl))) hb'
      · exact hdisT1B k (hRInT k (Finmap.mem_keys.mp (hkR'' ▸ Finmap.mem_keys.mpr hr))) hb'
  have hdisTh'F : th'.Disjoint frame := by
    intro k hk hf
    rcases Finmap.mem_insert.mp hk with rfl | h1
    · exact hdE'Spl k (Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_union.mpr (.inr hf))
    · rcases Finmap.mem_union.mp h1 with h2 | hr
      · rcases Finmap.mem_union.mp h2 with h3 | hl
        · rcases Finmap.mem_union.mp h3 with he | hm
          · exact hdE'Spl k (Finmap.mem_insert.mpr (.inr he)) (Finmap.mem_union.mpr (.inr hf))
          · exact hdOM'Fr k hm (Finmap.mem_union.mpr (.inr hf))
        · exact hdisT1F k (hLInT k (Finmap.mem_keys.mp (hkL'' ▸ Finmap.mem_keys.mpr hl))) hf
      · exact hdisT1F k (hRInT k (Finmap.mem_keys.mp (hkR'' ▸ Finmap.mem_keys.mpr hr))) hf
  have hdisPB'' : pendRows'.Disjoint baseRows'' := by
    intro k hp hb
    have hb' : k ∈ baseRows' := Finmap.mem_keys.mp (hkB'' ▸ Finmap.mem_keys.mpr hb)
    rcases Finmap.mem_union.mp hp with hraw | hsav
    · exact hdisSpl_BO k hb' (Finmap.mem_keys.mp (hraw'Keys ▸ Finmap.mem_keys.mpr hraw))
    · exact hdisPB k hsav hb'
  have hdisPF'' : pendRows'.Disjoint frame := by
    intro k hp hf
    rcases Finmap.mem_union.mp hp with hraw | hsav
    · exact hdRawFr k (Finmap.mem_keys.mp (hraw'Keys ▸ Finmap.mem_keys.mpr hraw)) (Finmap.mem_union.mpr (.inr hf))
    · exact hdisPF k hsav hf
  have hdisBF'' : baseRows''.Disjoint frame := by rw [rows_disjoint_iff_keys, hkB'', ← rows_disjoint_iff_keys]; exact hdisBF
  have htHeap : t.heap = th' ∪ pendRows' ∪ baseRows'' ∪ frame := by
    change s22.heap = _; rw [hs22Heap, hfRow'Eq]; dsimp only [th', pendRows', rawRows', splFr]
    apply Finmap.ext_lookup; intro k
    by_cases hkf : k = forkNode
    · subst k
      have h1 : forkNode ∈ entryRows'.insert forkNode fRow' := Finmap.mem_insert.mpr (.inl rfl)
      have h2 : forkNode ∈ (entryRows' ∪ ownM' ∪ lh'' ∪ rh'').insert forkNode fRow' := Finmap.mem_insert.mpr (.inl rfl)
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1, Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2, Finmap.lookup_insert]
    · by_cases hke : k ∈ entryRows'
      · have h1 : k ∈ entryRows'.insert forkNode fRow' := Finmap.mem_insert.mpr (.inr hke)
        have h2 : k ∈ (entryRows' ∪ ownM' ∪ lh'' ∪ rh'').insert forkNode fRow' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke)))))))
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1, Finmap.lookup_insert_of_ne _ hkf,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2, Finmap.lookup_insert_of_ne _ hkf,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke)), Finmap.lookup_union_left hke]
      · have hnEF : k ∉ entryRows'.insert forkNode fRow' := fun m => (Finmap.mem_insert.mp m).elim hkf hke
        by_cases hkm : k ∈ ownM'
        · have hnLR : k ∉ lh'' ∪ rh'' := fun m => (Finmap.mem_union.mp m).elim (fun ml => hdisOM'L'' k hkm ml) (fun mr => hdisOM'R'' k hkm mr)
          have hnB : k ∉ baseRows'' := fun mb => hdisTh'B k (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))))) mb
          have hnR : k ∉ rawRows' := fun mr => hdisTh'P k (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))))) (Finmap.mem_union.mpr (.inl mr))
          have h2 : k ∈ (entryRows' ∪ ownM' ∪ lh'' ∪ rh'').insert forkNode fRow' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))))
          rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hnEF hnLR) hnB) hnR),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkm)), Finmap.lookup_union_left hkm,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2, Finmap.lookup_insert_of_ne _ hkf,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkm)), Finmap.lookup_union_right hke]
        · by_cases hklr : k ∈ lh'' ∪ rh''
          · have h2 : k ∈ (entryRows' ∪ ownM' ∪ lh'' ∪ rh'').insert forkNode fRow' := Finmap.mem_insert.mpr (.inr (by
              rcases Finmap.mem_union.mp hklr with hl | hr
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hl)))
              · exact Finmap.mem_union.mpr (.inr hr)))
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hklr)))))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hklr)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hklr)), Finmap.lookup_union_right hnEF,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2, Finmap.lookup_insert_of_ne _ hkf]
            rcases Finmap.mem_union.mp hklr with hl | hr
            · rw [Finmap.lookup_union_left hl, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hl)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hke hkm)]
            · have hnL : k ∉ lh'' := fun ml => hdisL''R'' k ml hr
              rw [Finmap.lookup_union_right hnL,
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hke hkm) hnL)]
          · have hnTh : k ∉ (entryRows' ∪ ownM' ∪ lh'' ∪ rh'').insert forkNode fRow' := fun m =>
              (Finmap.mem_insert.mp m).elim hkf (fun m1 => (Finmap.mem_union.mp m1).elim
                (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hke hkm)
                  (fun ml => hklr (Finmap.mem_union.mpr (.inl ml)))) (fun mr => hklr (Finmap.mem_union.mpr (.inr mr))))
            by_cases hkb : k ∈ baseRows''
            · have hnP : k ∉ pendRows' := fun mp => hdisPB'' k mp hkb
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkb)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnEF hklr),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnTh hnP)]
            · by_cases hkraw : k ∈ rawRows'
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkraw)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnEF hklr) hkb),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hkraw)))))),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hkraw)))),
                  Finmap.lookup_union_right hnTh, Finmap.lookup_union_left hkraw]
              · by_cases hkp : k ∈ savedPendRows
                · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hnEF hklr) hkb) hkraw),
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkp)), Finmap.lookup_union_right hkm,
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hkp)))))),
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hkp)))),
                    Finmap.lookup_union_right hnTh, Finmap.lookup_union_right hkraw]
                · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hnEF hklr) hkb) hkraw),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkm hkp),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnTh (fun mp => (Finmap.mem_union.mp mp).elim hkraw hkp)) hkb)]
  -- Build `TreeRep.fork` using `ab_after_splice` & `ab_after_splice_right`
  have hAbL0_eq : ∀ x, abL0 x = if x ∈ l'.addrs then ((A ++ B).find? (fun eq_ => dNew.base eq_.2 == x)).map Prod.fst else none := by
    intro x
    by_cases hxl' : x ∈ l'.addrs
    · have hxl : x ∈ l.addrs := hSubAddrsL hxl'
      have hneB : x ≠ b := fun eq => by
        subst eq
        obtain ⟨e, he, hfb⟩ := mem_image.mp hxl'
        have hpInT0 : p ∈ t0.pts := by rw [TNode.pts_fork]; exact upperVertices_subset _ (mem_vertexFinset.mp hpV)
        have hpe := TNode.handleOf_mem hpInT0
        have he0 : e ∈ t0.elems := Finset.mem_union_left _ (hSubElemsL he)
        have hEq := hv.addr_unique hpe he0 (hbEq.symm.trans hfb.symm)
        exact hremFork.absent (mem_image.mpr ⟨e, Finset.mem_union_left _ he, congrArg Prod.snd hEq.symm⟩)
      have hfind : (A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == x) = (A ++ B).find? (fun eq_ => dNew.base eq_.2 == x) := by
        have hagreeAB : ∀ eq_ ∈ A ++ B, t0.handleOf eq_.2 = dNew.base eq_.2 := fun eq_ hmem => by
          have hqU : eq_.2 ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem ((List.mem_append.mp hmem).elim (fun hA => List.mem_append_left _ hA) (fun hB => List.mem_append_right _ (List.mem_cons_of_mem _ hB)))
          have hqV : eq_.2 ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
          have hqU' : eq_.2 ∈ UpperChain (l'.pts ∪ r'.pts) := hEntries' ▸ List.mem_map_of_mem ((List.mem_append.mp hmem).elim (fun hA => List.mem_append_left _ (List.mem_append_left _ hA)) (fun hB => List.mem_append_right _ hB))
          have hqV' : eq_.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU')
          exact (hv.forkDir_eq_handleOf hqV).symm.trans (hOldNew_agree eq_.2 (by simpa [I, inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l.pts r.pts hqV) (by simpa [I', inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l'.pts r'.pts hqV')).symm
        have hsubF : ∀ (xs : List (ℕ × Point)), (∀ eq_ ∈ xs, t0.handleOf eq_.2 = dNew.base eq_.2) →
            xs.find? (fun eq_ => t0.handleOf eq_.2 == x) = xs.find? (fun eq_ => dNew.base eq_.2 == x) := by
          intro xs ha; induction xs with | nil => rfl | cons y ys ih => simp only [List.find?_cons, ha y (.head _)]; cases dNew.base y.2 == x <;> [exact ih (fun z hz => ha z (.tail _ hz)); rfl]
        rw [List.find?_append, List.find?_cons, show (t0.handleOf p == x) = false from beq_eq_false_iff_ne.mpr (hbEq ▸ hneB.symm)]
        simp only [List.find?_append]
        rw [hsubF A (fun eq_ h => hagreeAB eq_ (List.mem_append_left _ h)), hsubF B (fun eq_ h => hagreeAB eq_ (List.mem_append_right _ h))]
      simp only [abL0, Function.update_of_ne hneB, hxl, hxl', ↓reduceIte, hfind]
    · simp only [hxl', ↓reduceIte]
      by_contra hne
      obtain ⟨q, hqV', hqEq⟩ := hL'.above_visible x hne
      exact hxl' (hqEq ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV'))))
  have hAbR0_eq : ∀ x, abR0 x = if x ∈ r'.addrs then ((A ++ B).find? (fun eq_ => dNew.base eq_.2 == x)).map Prod.fst else none := by
    intro x
    by_cases hxr' : x ∈ r'.addrs
    · have hxr : x ∈ r.addrs := hSubAddrsR hxr'
      have hneB : x ≠ b := fun eq => by
        subst eq
        obtain ⟨e, he, hfb⟩ := mem_image.mp hxr'
        have hpInT0 : p ∈ t0.pts := by rw [TNode.pts_fork]; exact upperVertices_subset _ (mem_vertexFinset.mp hpV)
        have hpe := TNode.handleOf_mem hpInT0
        have he0 : e ∈ t0.elems := Finset.mem_union_right _ (hSubElemsR he)
        have hEq := hv.addr_unique hpe he0 (hbEq.symm.trans hfb.symm)
        exact hremFork.absent (mem_image.mpr ⟨e, Finset.mem_union_right _ he, congrArg Prod.snd hEq.symm⟩)
      have hfind : (A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == x) = (A ++ B).find? (fun eq_ => dNew.base eq_.2 == x) := by
        have hagreeAB : ∀ eq_ ∈ A ++ B, t0.handleOf eq_.2 = dNew.base eq_.2 := fun eq_ hmem => by
          have hqU : eq_.2 ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem ((List.mem_append.mp hmem).elim (fun hA => List.mem_append_left _ hA) (fun hB => List.mem_append_right _ (List.mem_cons_of_mem _ hB)))
          have hqV : eq_.2 ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
          have hqU' : eq_.2 ∈ UpperChain (l'.pts ∪ r'.pts) := hEntries' ▸ List.mem_map_of_mem ((List.mem_append.mp hmem).elim (fun hA => List.mem_append_left _ (List.mem_append_left _ hA)) (fun hB => List.mem_append_right _ hB))
          have hqV' : eq_.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU')
          exact (hv.forkDir_eq_handleOf hqV).symm.trans (hOldNew_agree eq_.2 (by simpa [I, inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l.pts r.pts hqV) (by simpa [I', inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l'.pts r'.pts hqV')).symm
        have hsubF : ∀ (xs : List (ℕ × Point)), (∀ eq_ ∈ xs, t0.handleOf eq_.2 = dNew.base eq_.2) →
            xs.find? (fun eq_ => t0.handleOf eq_.2 == x) = xs.find? (fun eq_ => dNew.base eq_.2 == x) := by
          intro xs ha; induction xs with | nil => rfl | cons y ys ih => simp only [List.find?_cons, ha y (.head _)]; cases dNew.base y.2 == x <;> [exact ih (fun z hz => ha z (.tail _ hz)); rfl]
        rw [List.find?_append, List.find?_cons, show (t0.handleOf p == x) = false from beq_eq_false_iff_ne.mpr (hbEq ▸ hneB.symm)]
        simp only [List.find?_append]
        rw [hsubF A (fun eq_ h => hagreeAB eq_ (List.mem_append_left _ h)), hsubF B (fun eq_ h => hagreeAB eq_ (List.mem_append_right _ h))]
      simp only [abR0, Function.update_of_ne hneB, hxr, hxr', ↓reduceIte, hfind]
    · simp only [hxr', ↓reduceIte]
      by_contra hne
      obtain ⟨q, hqV', hqEq⟩ := hR'.above_visible x hne
      exact hxr' (hqEq ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV'))))
  have habL'_final := ab_after_splice hv' hEntries' hAbL0_eq habL'Eq
  have habR'_final := ab_after_splice_right hv' hEntries' hAbR0_eq habR'Eq
  rw [habL'_final] at hL''
  rw [habR'_final] at hR''
  have hDll'_t' : DLL (fun q n p_ =>
      let b_ := t'.handleOf q
      let sd := decide (q ∈ vertexFinset r'.pts)
      let bel := if sd then topR' b_ else topL' b_
      locEntryRow b_ n p_ (loc'.locate q) forkNode sd bel (above b_)) entryRows' none head' (A ++ segList ++ B) :=
    hDll'.congr (fun ax hax n p_ => by
      have hqV' : ax.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries' ▸ List.mem_map_of_mem hax))
      have heq := hv'.forkDir_eq_handleOf hqV'
      dsimp only; rw [heq])
  have hAb' : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (l'.pts ∪ r'.pts), t'.handleOf q = b_ := by
    intro b_ hb_
    obtain ⟨q, hqV, hqEq⟩ := hAbOrig b_ hb_
    have hneB : b_ ≠ b := fun eq => hb_ (eq ▸ habB)
    have hneP : q ≠ p := fun eq => hneB (hqEq.symm.trans (eq ▸ hbEq.symm))
    have hm := TNode.handleOf_mem (t := t0) (upperVertices_subset _ (mem_vertexFinset.mp (by rw [TNode.pts_fork]; exact hqV)))
    have hm' := hremFork.preserve _ hm hneP (.inr (by rw [TNode.pts_fork]; exact hqV))
    have hsubP : l'.pts ∪ r'.pts ⊆ l.pts ∪ r.pts := by simpa only [t0, t', TNode.pts_fork] using hremFork.pts_subset
    have hqIn' : q ∈ l'.pts ∪ r'.pts := by
      rw [← TNode.pts_fork (l := l') (r := r') (dir := dir) (loc := loc') (phiM := phiM') (ownM := ownM')]
      exact mem_image.mpr ⟨_, hm', rfl⟩
    have hqV' : q ∈ vertexFinset (l'.pts ∪ r'.pts) := visible_in_child hsubP hqIn' hqV
    exact ⟨q, hqV', (hv'.handleOf_eq (by rw [TNode.pts_fork]; exact hqV') (hqEq ▸ hm')).symm⟩
  let topIn' : ℕ → Option ℕ := fun b_ =>
    match (A ++ segList ++ B).find? (fun eq_ => t'.handleOf eq_.2 == b_) with
    | some eq_ => some eq_.1
    | none => if b_ ∈ l'.addrs then topL' b_ else topR' b_
  let leafMap' : ℕ → Option (ℕ × ℕ) := fun b_ => if b_ ∈ l'.addrs then leafL' b_ else leafR' b_
  have htr' : TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' :=
    TreeRep.fork isProper fl fr l' r' dir loc' phiM' ownM' forkNode leftNode rightNode
      above topL' topR' leafL' leafR' headL' headR' head' lh'' rh'' entryRows' (A ++ segList ++ B)
      hEntries' hDll'_t'
      (fun q hq => by obtain ⟨⟨a, q'⟩, hm, rfl⟩ := List.mem_map.mp (hEntries'.symm ▸ hq); exact ⟨a, hm⟩)
      hL'' hR''
      hdisL''R'' hdisOM'L'' hdisOM'R'' hdisE'L'' hdisE'R'' hdisE'OM' hfNotUnion hAb'
  -- Prove `SubBase live t' above topIn' leafMap' baseRows''`
  have hsb' : SubBase live t' above topIn' leafMap' baseRows'' := by
    intro e he
    have heL_or_R : e ∈ l'.elems ∨ e ∈ r'.elems := Finset.mem_union.mp he
    have hndQ' : ((A ++ segList ++ B).map Prod.snd).Nodup := by
      rw [hEntries']; exact (upperChain_increasing _).imp fun h eq => h.ne (congrArg Prod.fst eq)
    by_cases hinR : e.1 ∈ R.map dNew.base
    · obtain ⟨q, hqR, hqEq⟩ := List.mem_map.mp hinR
      obtain ⟨⟨eNew, q'⟩, hmemSeg, rfl⟩ := List.mem_map.mp (hSegMap ▸ hqR)
      have hqV' : q' ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hR_sub q' hqR))
      have hfdT' : dNew.base q' = t'.handleOf q' := hv'.forkDir_eq_handleOf hqV'
      have heEq : e = (t'.handleOf q', q') := hv'.addr_unique he (TNode.handleOf_mem (t := t') (upperVertices_subset _ (mem_vertexFinset.mp (by rw [TNode.pts_fork]; exact hqV')))) (hqEq.symm.trans hfdT')
      have hBaseRow : ∃ row, baseRows'.lookup e.1 = some row ∧ row 0 = .scalar e.2.1 ∧ row 1 = .scalar e.2.2 ∧
          row 3 = (if live e.1 then .nil else .scalar 1) ∧
          row 6 = optPtr ((leafMap' e.1).map Prod.fst) ∧ row 7 = optPtr ((leafMap' e.1).map Prod.snd) := by
        rcases heL_or_R with hL_ | hR_
        · have hmL : e.1 ∈ l'.addrs := mem_image_of_mem Prod.fst hL_
          obtain ⟨row, lk, r0, r1, r3, r6, r7, _⟩ := hsbL' e hL_
          exact ⟨row, lk, r0, r1, r3, by simpa [leafMap', hmL] using r6, by simpa [leafMap', hmL] using r7⟩
        · have hmR : e.1 ∈ r'.addrs := mem_image_of_mem Prod.fst hR_
          have hnotL : e.1 ∉ l'.addrs := fun m => Finset.disjoint_left.mp hDisA' m hmR
          obtain ⟨row, lk, r0, r1, r3, r6, r7, _⟩ := hsbR' e hR_
          exact ⟨row, lk, r0, r1, r3, by simpa [leafMap', hnotL] using r6, by simpa [leafMap', hnotL] using r7⟩
      obtain ⟨row, lk, r0, r1, r3, r6, r7⟩ := hBaseRow
      have hlkNew : baseRows''.lookup e.1 = some (Function.update row 8 (.ptr eNew)) := by
        rw [← hqEq]; exact hB''In eNew q' hmemSeg row (hqEq ▸ lk)
      have hfindNew : (A ++ segList ++ B).find? (fun eq_ => t'.handleOf eq_.2 == e.1) = some (eNew, q') := by
        have hAnone : A.find? (fun eq_ => t'.handleOf eq_.2 == e.1) = none := by
          apply List.find?_eq_none.mpr; intro x hx; simp only [beq_iff_eq]; intro eqH
          have hxV' : x.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries' ▸ List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hx))))
          have hxq := hv'.handleOf_injOn (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hxV')) (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hqV')) (eqH.trans (congrArg Prod.fst heEq))
          rw [List.map_append, List.map_append, List.nodup_append] at hndQ'
          exact (List.nodup_append.mp hndQ'.1).2.2 x.2 (List.mem_map_of_mem hx) q' (List.mem_map_of_mem hmemSeg) hxq
        have hSsome : segList.find? (fun eq_ => t'.handleOf eq_.2 == e.1) = some (eNew, q') := by
          have hndS : (segList.map Prod.snd).Nodup := hSegMap ▸ hR_nd
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmemSeg
          have hEqP : (t'.handleOf q' == e.1) = true := beq_iff_eq.mpr (congrArg Prod.fst heEq).symm
          have hnonePre : ∀ x ∈ segList, (t'.handleOf x.2 == e.1) = true → x = (eNew, q') := by
            intro x hx htx
            have hxV' : x.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries' ▸ List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hx))))
            have hxq := hv'.handleOf_injOn (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hxV')) (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hqV')) ((beq_iff_eq.mp htx).trans (congrArg Prod.fst heEq))
            obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hx
            have hij := nodup_getElem_inj hndS (i := j) (j := i) (by simpa using hj) (by simpa using hi) (by simp [hgj, hget, hxq])
            subst hij; exact hgj.symm.trans hget
          cases hf : segList.find? (fun eq_ => t'.handleOf eq_.2 == e.1) with
          | none => exact absurd (List.find?_eq_none.mp hf (eNew, q') hmemSeg) (by simp [hEqP])
          | some x => rw [hnonePre x (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)]
        rw [List.find?_append, List.find?_append, hAnone, hSsome]; rfl
      refine ⟨Function.update row 8 (.ptr eNew), hlkNew, by simpa using r0, by simpa using r1,
        by simpa using r3, by simpa using r6, by simpa using r7, fun _ => ?_⟩
      simp only [topIn', hfindNew, optPtr, Function.update_self]
    · have hlkSame : baseRows''.lookup e.1 = baseRows'.lookup e.1 := hB''Out e.1 hinR
      have hsegNone : segList.find? (fun eq_ => t'.handleOf eq_.2 == e.1) = none := by
        apply List.find?_eq_none.mpr; intro x hx; simp only [beq_iff_eq]; intro eqH
        have hxR : x.2 ∈ R := hSegMap ▸ List.mem_map_of_mem hx
        have hxV' : x.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hR_sub x.2 hxR))
        exact hinR (List.mem_map.mpr ⟨x.2, hxR, (hv'.forkDir_eq_handleOf hxV').trans eqH⟩)
      have hBaseRow : ∃ row, baseRows'.lookup e.1 = some row ∧ row 0 = .scalar e.2.1 ∧ row 1 = .scalar e.2.2 ∧
          row 3 = (if live e.1 then .nil else .scalar 1) ∧
          row 6 = optPtr ((leafMap' e.1).map Prod.fst) ∧ row 7 = optPtr ((leafMap' e.1).map Prod.snd) ∧
          (((A ++ B).find? (fun eq_ => t'.handleOf eq_.2 == e.1)) = none →
            row 8 = optPtr (if e.1 ∈ l'.addrs then topL' e.1 else topR' e.1)) := by
        have hfindAB : ((A ++ B).find? (fun eq_ => dNew.base eq_.2 == e.1)) = ((A ++ B).find? (fun eq_ => t'.handleOf eq_.2 == e.1)) := by
          have hsubF : ∀ (xs : List (ℕ × Point)), (∀ eq_ ∈ xs, dNew.base eq_.2 = t'.handleOf eq_.2) →
              xs.find? (fun eq_ => dNew.base eq_.2 == e.1) = xs.find? (fun eq_ => t'.handleOf eq_.2 == e.1) := by
            intro xs ha; induction xs with | nil => rfl | cons y ys ih => simp only [List.find?_cons, ha y (.head _)]; cases t'.handleOf y.2 == e.1 <;> [exact ih (fun z hz => ha z (.tail _ hz)); rfl]
          exact hsubF (A ++ B) (fun eq_ h => hv'.forkDir_eq_handleOf (mem_vertexFinset.mpr (mem_upperChain.mp (hEntries' ▸ List.mem_map_of_mem ((List.mem_append.mp h).elim (fun hA => List.mem_append_left _ (List.mem_append_left _ hA)) (fun hB => List.mem_append_right _ hB))))))
        rcases heL_or_R with hL_ | hR_
        · have hmL : e.1 ∈ l'.addrs := mem_image_of_mem Prod.fst hL_
          obtain ⟨row, lk, r0, r1, r3, r6, r7, r8⟩ := hsbL' e hL_
          refine ⟨row, lk, r0, r1, r3, by simpa [leafMap', hmL] using r6, by simpa [leafMap', hmL] using r7, fun hnone => ?_⟩
          have habNone : abL0 e.1 = none := by simp only [hAbL0_eq e.1, hmL, ↓reduceIte, hfindAB, hnone]; rfl
          simpa [hmL] using r8 habNone
        · have hmR : e.1 ∈ r'.addrs := mem_image_of_mem Prod.fst hR_
          have hnotL : e.1 ∉ l'.addrs := fun m => Finset.disjoint_left.mp hDisA' m hmR
          obtain ⟨row, lk, r0, r1, r3, r6, r7, r8⟩ := hsbR' e hR_
          refine ⟨row, lk, r0, r1, r3, by simpa [leafMap', hnotL] using r6, by simpa [leafMap', hnotL] using r7, fun hnone => ?_⟩
          have habNone : abR0 e.1 = none := by simp only [hAbR0_eq e.1, hmR, ↓reduceIte, hfindAB, hnone]; rfl
          simpa [hnotL] using r8 habNone
      obtain ⟨row, lk, r0, r1, r3, r6, r7, r8none⟩ := hBaseRow
      refine ⟨row, hlkSame.trans lk, r0, r1, r3, r6, r7, fun habE => ?_⟩
      have hfindSplit : (A ++ segList ++ B).find? (fun eq_ => t'.handleOf eq_.2 == e.1) = (A ++ B).find? (fun eq_ => t'.handleOf eq_.2 == e.1) := by
        rw [List.find?_append, List.find?_append, List.find?_append, hsegNone]; cases A.find? (fun eq_ => t'.handleOf eq_.2 == e.1) <;> rfl
      cases hfAB : (A ++ B).find? (fun eq_ => t'.handleOf eq_.2 == e.1) with
      | none =>
        simp only [topIn', hfindSplit, hfAB]
        exact r8none hfAB
      | some eq_ =>
        simp only [topIn', hfindSplit, hfAB]
        have hmemAB : eq_ ∈ A ++ B := List.mem_of_find?_eq_some hfAB
        have heqH' : t'.handleOf eq_.2 = e.1 := beq_iff_eq.mp (by simpa using List.find?_some hfAB)
        have hqOldU : eq_.2 ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem ((List.mem_append.mp hmemAB).elim (fun hA => List.mem_append_left _ hA) (fun hB => List.mem_append_right _ (List.mem_cons_of_mem _ hB)))
        have hqOldV : eq_.2 ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqOldU)
        have hqNewV : eq_.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries' ▸ List.mem_map_of_mem ((List.mem_append.mp hmemAB).elim (fun hA => List.mem_append_left _ (List.mem_append_left _ hA)) (fun hB => List.mem_append_right _ hB))))
        have heqH0 : t0.handleOf eq_.2 = e.1 := by
          have := (hv.forkDir_eq_handleOf hqOldV).symm.trans ((hOldNew_agree eq_.2 (by simpa [I, inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l.pts r.pts hqOldV) (by simpa [I', inputsAt, Inputs.points, mem_upperChain] using vertices_union_subset l'.pts r'.pts hqNewV)).symm.trans (hv'.forkDir_eq_handleOf hqNewV))
          exact this.trans heqH'
        obtain ⟨row2, lk2, r8_2⟩ := hSurvTop eq_.1 eq_.2 hmemAB (heqH0 ▸ habE)
        rw [heqH0] at lk2
        obtain rfl := Option.some.inj (lk.symm.trans lk2)
        exact r8_2
  -- Prove `topIn'` preservation on surviving vertices `q ∈ vertexFinset (l.pts ∪ r.pts), q ≠ p`
  have hTopKeep : ∀ q ∈ vertexFinset (l.pts ∪ r.pts), q ≠ p → topIn' (t'.handleOf q) =
      ((A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == t0.handleOf q)).map Prod.fst := by
    intro q hqV hneP
    have hqU : q ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp hqV)
    obtain ⟨⟨eQ, q'⟩, hmemOld, rfl⟩ := List.mem_map.mp (hEntries ▸ hqU)
    have hmemAB : (eQ, q') ∈ A ++ B := by
      rcases List.mem_append.mp hmemOld with hA | hPB
      · exact List.mem_append_left _ hA
      · rcases List.mem_cons.mp hPB with hpeq | hB
        · exact (hneP (congrArg Prod.snd hpeq)).elim
        · exact List.mem_append_right _ hB
    have hmemAll : (eQ, q') ∈ A ++ segList ++ B := (List.mem_append.mp hmemAB).elim (fun hA => List.mem_append_left _ (List.mem_append_left _ hA)) (fun hB => List.mem_append_right _ hB)
    have hqV' : q' ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries' ▸ List.mem_map_of_mem hmemAll))
    have hndQ' : ((A ++ segList ++ B).map Prod.snd).Nodup := by
      rw [hEntries']; exact (upperChain_increasing _).imp fun h eq => h.ne (congrArg Prod.fst eq)
    have hfindNew : (A ++ segList ++ B).find? (fun eq_ => t'.handleOf eq_.2 == t'.handleOf q') = some (eQ, q') := by
      cases hf : (A ++ segList ++ B).find? (fun eq_ => t'.handleOf eq_.2 == t'.handleOf q') with
      | none => exact absurd (List.find?_eq_none.mp hf (eQ, q') hmemAll) (by simp)
      | some x =>
        have hxMem := List.mem_of_find?_eq_some hf
        have hxV' : x.2 ∈ vertexFinset (l'.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries' ▸ List.mem_map_of_mem hxMem))
        have hxq := hv'.handleOf_injOn (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hxV')) (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hqV')) (beq_iff_eq.mp (by simpa using List.find?_some hf))
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hxMem
        obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmemAll
        have hij := nodup_getElem_inj hndQ' (i := i) (j := j) (by simpa using hi) (by simpa using hj) (by simp only [List.getElem_map, hgi, hgj, hxq])
        subst hij; rw [hgi.symm.trans hgj]
    have hfindOld : (A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == t0.handleOf q') = some (eQ, q') := by
      have hndOld : ((A ++ (eU, p) :: B).map Prod.snd).Nodup := by
        rw [hEntries]; exact (upperChain_increasing _).imp fun h eq => h.ne (congrArg Prod.fst eq)
      cases hf : (A ++ (eU, p) :: B).find? (fun eq_ => t0.handleOf eq_.2 == t0.handleOf q') with
      | none => exact absurd (List.find?_eq_none.mp hf (eQ, q') hmemOld) (by simp)
      | some x =>
        have hxMem := List.mem_of_find?_eq_some hf
        have hxV : x.2 ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ List.mem_map_of_mem hxMem))
        have hxq := hv.handleOf_injOn (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hxV)) (Finset.mem_coe.mpr (by rw [TNode.pts_fork]; exact hqV)) (beq_iff_eq.mp (by simpa using List.find?_some hf))
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hxMem
        obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmemOld
        have hij := nodup_getElem_inj hndOld (i := i) (j := j) (by simpa using hi) (by simpa using hj) (by simp only [List.getElem_map, hgi, hgj, hxq])
        subst hij; rw [hgi.symm.trans hgj]
    simp only [topIn', hfindNew, hfindOld]; rfl
  -- Prove `Packet10 dNew pendRows' (t.reg (rPend M)) (R ++ savedPendPts) (rawAddrs ++ savedPendAddrs)`!
  have hPktPend' : Packet10 dNew pendRows' newPendHead (R ++ savedPendPts) (rawAddrs ++ savedPendAddrs) :=
    reportPacket10_link_tail hRawPktNew hRawNd hSavedPkt (fun k ho hp => hdRawFr k ho (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hp)))))))
  have hPendKeys' : pendRows'.keys = (rawAddrs ++ savedPendAddrs).toFinset := by
    simp [pendRows', Finmap.keys_union, hraw'Keys, hRawKeys, hSavedKeys]
  have hPendNd' : (rawAddrs ++ savedPendAddrs).Nodup := List.nodup_append.mpr ⟨hRawNd, hSavedNd, fun a ha b_ hb eq => by
    subst eq
    exact hdisRaw'Saved a (Finmap.mem_keys.mp (hraw'Keys.symm ▸ hRawKeys.symm ▸ List.mem_toFinset.mpr ha))
      (Finmap.mem_keys.mp (hSavedKeys.symm ▸ List.mem_toFinset.mpr hb))⟩
  -- Register postconditions
  have htStk : t.reg (rStk M) = parentStk := by
    have := hpres22 ⟨1, by decide⟩; dsimp only at this
    have h19 := hpres19 ⟨1, by decide⟩; dsimp only at h19
    simp only [t, s23, Store.put, Function.update_of_ne (by simp : rStk M ≠ rMode M), Function.update_of_ne (by simp : rStk M ≠ rPend M)]
    change s22.reg (cReg M ⟨1, by omega⟩) = _; rw [this]
    simp only [s21, s20, Store.put, Function.update_of_ne (by simp [rA4, cReg] : cReg M ⟨1, by omega⟩ ≠ rA4 M), Function.update_of_ne (by simp [rA1, cReg] : cReg M ⟨1, by omega⟩ ≠ rA1 M)]
    rw [h19]; simp [s18, s17, Store.put, hs16Stk]
  have htNode : t.reg (rNode M) = .ptr forkNode := by
    have := hpres22 ⟨2, by decide⟩; dsimp only at this
    have h19 := hpres19 ⟨2, by decide⟩; dsimp only at h19
    simp only [t, s23, Store.put, Function.update_of_ne (by simp : rNode M ≠ rMode M), Function.update_of_ne (by simp : rNode M ≠ rPend M)]
    change s22.reg (cReg M ⟨2, by omega⟩) = _; rw [this]
    simp only [s21, s20, Store.put, Function.update_of_ne (by simp [rA4, cReg] : cReg M ⟨2, by omega⟩ ≠ rA4 M), Function.update_of_ne (by simp [rA1, cReg] : cReg M ⟨2, by omega⟩ ≠ rA1 M)]
    rw [h19]; simp [s18, s17, Store.put, hs16Node]
  have htOut : t.reg (rOut M) = savedOut := by
    have := hpres22 ⟨7, by decide⟩; dsimp only at this
    have h19 := hpres19 ⟨7, by decide⟩; dsimp only at h19
    simp only [t, s23, Store.put, Function.update_of_ne (by simp : rOut M ≠ rMode M), Function.update_of_ne (by simp : rOut M ≠ rPend M)]
    change s22.reg (cReg M ⟨7, by omega⟩) = _; rw [this]
    simp only [s21, s20, Store.put, Function.update_of_ne (by simp [rA4, cReg] : cReg M ⟨7, by omega⟩ ≠ rA4 M), Function.update_of_ne (by simp [rA1, cReg] : cReg M ⟨7, by omega⟩ ≠ rA1 M)]
    rw [h19]; simp [s18, s17, Store.put, hs16Out]
  have htNil : t.reg (rNil M) = .nil := by
    have := hpres22 ⟨8, by decide⟩; dsimp only at this
    simp only [t, s23, Store.put, Function.update_of_ne (by simp : rNil M ≠ rMode M), Function.update_of_ne (by simp : rNil M ≠ rPend M)]
    change s22.reg (cReg M ⟨8, by omega⟩) = _; rw [this]
    simp [s21, s20, Store.put, hs19Nil]
  have htDone : t.reg (rDone M) = .scalar 5 := by
    have := hpres22 ⟨9, by decide⟩; dsimp only at this
    have h19 := hpres19 ⟨9, by decide⟩; dsimp only at h19
    simp only [t, s23, Store.put, Function.update_of_ne (by simp : rDone M ≠ rMode M), Function.update_of_ne (by simp : rDone M ≠ rPend M)]
    change s22.reg (cReg M ⟨9, by omega⟩) = _; rw [this]
    simp only [s21, s20, Store.put, Function.update_of_ne (by simp [rA4, cReg] : cReg M ⟨9, by omega⟩ ≠ rA4 M), Function.update_of_ne (by simp [rA1, cReg] : cReg M ⟨9, by omega⟩ ≠ rA1 M)]
    rw [h19]; simp [s18, s17, Store.put, hs16Done]
  have htPend : t.reg (rPend M) = newPendHead := by simp [t, s23, Store.put]
  exact ⟨t, ownM', entryRows', lh'', rh'', th', pendRows', baseRows'', loc', phiM', wRep,
    segList, rawAddrs, head', topIn', leafMap',
    hstep.mono (returnFork_work_final wRep lAddrs.length R.length) (max_le (max_le hP_s le_rfl) (by change s22.size ≤ P; exact hsz22Le)),
    hWorkRep, htHeap, hdisTh'P, hdisTh'B, hdisTh'F, hdisPB'', hdisPF'', hdisBF'',
    hv', hremFork, htr', hsb', hTopKeep, hkB'', hB''Out, hB''In, hSegMap,
    hPendKeys', hPendNd', htPend.symm ▸ hPktPend',
    by simp [t, Store.put], htStk, htNode, htOut, htNil, htDone⟩

/-- Mode `4 (EXTRACT)` finish branch (`rPend = nil`):
reclaims old merger `oldOwnM`, rebuilds extractor leaf `xNode` from `u[2]`, creates fresh merger
for `(c', leaf V)`, writes `u[5] := newDir`, updates `u[2]` `LocEntry`s in lockstep & frees report,
and transitions to `RETURN (1)` with a fresh valid `TreeRep.fork` and `SubBase`! -/
theorem extractFinish_step (M : PhysMerger) {live : ℕ → Bool} {fc : Form}
    {c' : TNode M} {oldDir : ℕ} {dOld : Directory} {Iold : Inputs} {oldLoc : LocatorTable}
    {oldPhi : ℕ} {oldOwnM : Rows 10}
    {uNode cNode xNode : ℕ} {above topC' : ℕ → Option ℕ} {leafC' : ℕ → Option (ℕ × ℕ)}
    {headOpt headC' oldXHead : Option ℕ} {oldXRow : Fin 10 → Word}
    {ch' oldXCells entryRows baseRows frame : Rows 10}
    {entries : List (ℕ × Point)} {oldXAs : List ℕ}
    {hndOf : Point → ℕ} {oldSide : Point → Bool}
    (hvC' : c'.Valid M)
    (hC' : TreeRep M fc c' cNode (fun _ => none) topC' leafC' headC' ch')
    (hRepOld : M.Rep dOld oldDir Iold oldLoc oldPhi oldOwnM)
    (hOldX0 : oldXRow 0 = .scalar 0) (hOldXHead : oldXRow 2 = optPtr oldXHead)
    (hOldXRest : ∀ k : Fin 10, 3 ≤ k.val → oldXRow k = .nil)
    (hOldXKeys : oldXCells.keys = oldXAs.toFinset) (hOldXNd : oldXAs.Nodup)
    (hOldXSp : Spine 1 oldXCells (optPtr oldXHead) oldXAs) (hxNotOldX : xNode ∉ oldXCells)
    (hEntriesV : entries.map Prod.snd = UpperChain (c'.pts ∪ (entries.map Prod.snd).toFinset))
    (hEntriesChain : entries.map Prod.snd = UpperChain (entries.map Prod.snd).toFinset)
    (hHndNd : (entries.map (fun eq_ => hndOf eq_.2)).Nodup)
    (hDisAddrs : Disjoint c'.addrs (entries.map (fun eq_ => hndOf eq_.2)).toFinset)
    (hDisVerts : Disjoint (vertexFinset c'.pts) (vertexFinset (entries.map Prod.snd).toFinset))
    (hDllE : DLL (fun q n p_ => locEntryRow (hndOf q) n p_ (oldLoc.locate q) uNode (oldSide q) none (above (hndOf q)))
      entryRows none headOpt entries)
    (hsbC' : SubBase live c' (fun _ => none) topC' leafC' baseRows)
    (hBaseEntries : ∀ e q, (e, q) ∈ entries → ∃ row, baseRows.lookup (hndOf q) = some row ∧
      row 0 = .scalar q.1 ∧ row 1 = .scalar q.2 ∧
      row 3 = (if live (hndOf q) then .nil else .scalar 1) ∧
      (above (hndOf q) = none → row 8 = .ptr e))
    (hAbEntries : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (c'.pts ∪ (entries.map Prod.snd).toFinset),
      (if q ∈ vertexFinset c'.pts then c'.handleOf q else hndOf q) = b_)
    (hDisCX : ch'.Disjoint (oldXCells.insert xNode oldXRow))
    (hDisMC : oldOwnM.Disjoint ch') (hDisMX : oldOwnM.Disjoint (oldXCells.insert xNode oldXRow))
    (hDisEC : entryRows.Disjoint ch') (hDisEX : entryRows.Disjoint (oldXCells.insert xNode oldXRow))
    (hDisEM : entryRows.Disjoint oldOwnM)
    (huNotIn : uNode ∉ entryRows ∪ oldOwnM ∪ ch' ∪ (oldXCells.insert xNode oldXRow))
    {th : Rows 10} (hthEq : th = (entryRows ∪ oldOwnM ∪ ch' ∪ (oldXCells.insert xNode oldXRow)).insert uNode
      (forkNodeRow true entries.length headOpt cNode xNode oldDir))
    (hdisTB : th.Disjoint baseRows) (hdisTF : th.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 4) (hnode : s.reg (rNode M) = .ptr uNode)
    (hpend : s.reg (rPend M) = .nil)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    let V_elems : List Elem := entries.map (fun eq_ => (hndOf eq_.2, eq_.2))
    let xNew : TNode M := .leaf V_elems
    ∃ (t : Store (Regs M) 10) (newDir phiM' wRec wCre : ℕ) (locNew : LocatorTable)
      (ownM' th' baseRows' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)),
      let u' : TNode M := .fork c' xNew newDir locNew phiM' ownM'
      let sPostReb := s.size - oldOwnM.keys.card - oldXAs.length + entries.length
      LoopRunsTo (engine M) s t (wRec + wCre + 7 * oldXAs.length + 45 * entries.length + 80)
        (max s.size (M.C * (1 + (UpperChain c'.pts).length + entries.length) + sPostReb)) ∧
      wRec ≤ M.C * (1 + oldOwnM.keys.card) ∧
      wCre + phiM' ≤ M.C * (1 + (UpperChain c'.pts).length + entries.length) ∧
      t.heap = th' ∪ baseRows' ∪ frame ∧
      th'.Disjoint baseRows' ∧ th'.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      u'.Valid M ∧
      TreeRep M (.branch true fc .leaf) u' uNode above topIn' leafMap' headOpt th' ∧
      SubBase live u' above topIn' leafMap' baseRows' ∧
      (∀ b_, topIn' b_ = (((entries.find? (fun eq_ => u'.handleOf eq_.2 == b_)).map Prod.fst).or
        (if b_ ∈ c'.addrs then topC' b_ else none))) ∧
      baseRows'.keys = baseRows.keys ∧
      (∀ k, k ∉ entries.map (fun eq_ => hndOf eq_.2) → baseRows'.lookup k = baseRows.lookup k) ∧
      (∀ e q, (e, q) ∈ entries → ∀ r1 r2, baseRows.lookup (hndOf q) = some r1 → baseRows'.lookup (hndOf q) = some r2 →
        r2 0 = r1 0 ∧ r2 1 = r1 1 ∧ r2 2 = r1 2 ∧ r2 3 = r1 3 ∧ r2 4 = r1 4 ∧ r2 5 = r1 5 ∧ r2 8 = r1 8 ∧ r2 9 = r1 9) ∧
      t.reg (rMode M) = .scalar 1 ∧ t.reg (rStk M) = s.reg (rStk M) ∧
      t.reg (rNode M) = .ptr uNode ∧ t.reg (rRet M) = s.reg (rRet M) ∧
      t.reg (rNil M) = .nil ∧ t.reg (rDone M) = .scalar 5 := by
  let V_elems : List Elem := entries.map (fun eq_ => (hndOf eq_.2, eq_.2))
  let xNew : TNode M := .leaf V_elems
  let xOld := oldXCells.insert xNode oldXRow
  let uRow := forkNodeRow true entries.length headOpt cNode xNode oldDir
  have hXNewPts : xNew.pts = (entries.map Prod.snd).toFinset := by
    simp [xNew, TNode.pts_leaf, V_elems, List.map_map]; rfl
  have hXNewAddrs : xNew.addrs = (entries.map (fun eq_ => hndOf eq_.2)).toFinset := by
    ext a; simp [xNew, TNode.addrs, TNode.elems, V_elems]
  have hvXNew : xNew.Valid M := by
    refine ⟨?_, ?_⟩
    · have hm : V_elems.map Prod.snd = entries.map Prod.snd := by simp [V_elems, List.map_map]
      rw [hm]; exact hEntriesChain
    · have hm : V_elems.map Prod.fst = entries.map (fun eq_ => hndOf eq_.2) := by simp [V_elems, List.map_map]
      rw [hm]; exact hHndNd
  have hDisA' : Disjoint c'.addrs xNew.addrs := hXNewAddrs ▸ hDisAddrs
  have hDisV' : Disjoint (vertexFinset c'.pts) (vertexFinset xNew.pts) := hXNewPts ▸ hDisVerts
  have hXNewHnd : ∀ q ∈ entries.map Prod.snd, xNew.handleOf q = hndOf q := by
    intro q hq
    obtain ⟨⟨e, q'⟩, hmem, rfl⟩ := List.mem_map.mp hq
    have hqV : q' ∈ vertexFinset xNew.pts := by
      rw [hXNewPts]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntriesChain ▸ List.mem_map_of_mem hmem))
    have hmemE : (hndOf q', q') ∈ xNew.elems := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, q'), hmem, rfl⟩)
    exact (hvXNew.handleOf_eq hqV hmemE).symm
  -- Steps 0..1: read oldDir into pubReg 9, run `bank_reclaim_runs` on `oldOwnM`
  let s0 := s.put (rA0 M) (.scalar 3)
  have heqP : s0.reg (rPend M) = s0.reg (rNil M) := by simp [s0, Store.put, hpend, hnil]
  have hlkU0 : s0.heap.lookup uNode = some uRow := by
    change s.heap.lookup uNode = _
    rw [hheap, hthEq, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have q1 := rRead_runs s0 (rNode M) 5 (pubReg M 9) (by simp [s0, Store.put, hnode]) hlkU0
  let s1 := s0.put (pubReg M 9) (.ptr oldDir)
  have hq1 : s0.put (pubReg M 9) (uRow 5) = s1 := rfl; rw [hq1] at q1
  let postRecFr : Rows 10 := (entryRows ∪ ch' ∪ xOld).insert uNode uRow ∪ baseRows ∪ frame
  have hdisOM_rec : oldOwnM.Disjoint postRecFr := by
    intro k hm hr
    have hmT : k ∈ th := hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hm)))))))
    rcases Finmap.mem_union.mp hr with h1 | hf
    · rcases Finmap.mem_union.mp h1 with h2 | hb
      · rcases Finmap.mem_insert.mp h2 with rfl | h3
        · exact huNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hm))))))
        · rcases Finmap.mem_union.mp h3 with h4 | hx
          · rcases Finmap.mem_union.mp h4 with he | hc
            · exact hDisEM k he hm
            · exact hDisMC k hm hc
          · exact hDisMX k hm hx
      · exact hdisTB k hmT hb
    · exact hdisTF k hmT hf
  have hheap1 : s1.heap = oldOwnM ∪ postRecFr := by
    change s.heap = _; rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases hkm : k ∈ oldOwnM
    · have hkT : k ∈ th := hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))))
      have hkneU : k ≠ uNode := fun eq => huNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm))))))
      have hkNotE : k ∉ entryRows := fun me => hDisEM k me hkm
      rw [Finmap.lookup_union_left hkm,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkT)), Finmap.lookup_union_left hkT,
        hthEq, Finmap.lookup_insert_of_ne _ hkneU,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkm)), Finmap.lookup_union_right hkNotE]
    · rw [Finmap.lookup_union_right hkm]
      by_cases hku : k = uNode
      · subst k
        have h1 : uNode ∈ th := hthEq ▸ Finmap.mem_insert.mpr (.inl rfl)
        have h2 : uNode ∈ (entryRows ∪ ch' ∪ xOld).insert uNode uRow := Finmap.mem_insert.mpr (.inl rfl)
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1, hthEq, Finmap.lookup_insert,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2, Finmap.lookup_insert]
      · by_cases hkE : k ∈ entryRows ∪ ch' ∪ xOld
        · have hk1 : k ∈ th := hthEq ▸ Finmap.mem_insert.mpr (.inr (by
            rcases Finmap.mem_union.mp hkE with h1 | hx
            · rcases Finmap.mem_union.mp h1 with he | hc
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
              · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hc)))
            · exact Finmap.mem_union.mpr (.inr hx)))
          have hk2 : k ∈ (entryRows ∪ ch' ∪ xOld).insert uNode uRow := Finmap.mem_insert.mpr (.inr hkE)
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hk1)), Finmap.lookup_union_left hk1,
            hthEq, Finmap.lookup_insert_of_ne _ hku,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hk2)), Finmap.lookup_union_left hk2,
            Finmap.lookup_insert_of_ne _ hku]
          rcases Finmap.mem_union.mp hkE with h1 | hx
          · rcases Finmap.mem_union.mp h1 with he | hc
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl he)), Finmap.lookup_union_left he,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl he)), Finmap.lookup_union_left he]
            · have hnE : k ∉ entryRows := fun me => hDisEC k me hc
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hc)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnE hkm),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hc)), Finmap.lookup_union_right hnE]
          · have hnE : k ∉ entryRows := fun me => hDisEX k me hx
            have hnC : k ∉ ch' := fun mc => hDisCX k mc hx
            rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnE hkm) hnC),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnE hnC)]
        · have hn1 : k ∉ th := fun m => by
            rw [hthEq] at m; rcases Finmap.mem_insert.mp m with rfl | h2
            · exact hku rfl
            · rcases Finmap.mem_union.mp h2 with h3 | hx
              · rcases Finmap.mem_union.mp h3 with h4 | hc
                · rcases Finmap.mem_union.mp h4 with he | hm
                  · exact hkE (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he))))
                  · exact hkm hm
                · exact hkE (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hc))))
              · exact hkE (Finmap.mem_union.mpr (.inr hx))
          have hn2 : k ∉ (entryRows ∪ ch' ∪ xOld).insert uNode uRow := fun m => (Finmap.mem_insert.mp m).elim hku hkE
          by_cases hkb : k ∈ baseRows
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hn1,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hn2]
          · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn1 hkb),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn2 hkb)]
  obtain ⟨s2, wRec, q2, hs2Heap, hwRec, hs2cReg⟩ :=
    bank_reclaim_runs M hRepOld hheap1 hdisOM_rec (by simp [s1, Store.put])
  have hsz2 : s2.size = s.size - oldOwnM.keys.card := by
    have h1 : s.size = oldOwnM.keys.card + s2.size := by
      change s1.heap.keys.card = oldOwnM.keys.card + s2.heap.keys.card
      rw [hheap1, hs2Heap, rows_union_card hdisOM_rec]
    omega
  -- Steps 3–5: read u[2], u[4], run `rebuildExtractorLeafCode M`!
  have hs2Node : s2.reg (rNode M) = .ptr uNode := by
    change s2.reg (cReg M 2) = _; rw [hs2cReg 2]; simp [s1, s0, Store.put, hnode]
  have hs2Nil : s2.reg (rNil M) = .nil := by
    change s2.reg (cReg M 8) = _; rw [hs2cReg 8]; simp [s1, s0, Store.put, hnil]
  have hlkU2 : s2.heap.lookup uNode = some uRow := by
    rw [hs2Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have q3 := rRead_runs s2 (rNode M) 2 (rA0 M) hs2Node hlkU2
  let s3 := s2.put (rA0 M) (optPtr headOpt)
  have hq3 : s2.put (rA0 M) (uRow 2) = s3 := rfl; rw [hq3] at q3
  have q4 := rRead_runs s3 (rNode M) 4 (rA1 M) (by simp [s3, Store.put, hs2Node]) hlkU2
  let s4 := s3.put (rA1 M) (.ptr xNode)
  have hq4 : s3.put (rA1 M) (uRow 4) = s4 := rfl; rw [hq4] at q4
  let rebFr : Rows 10 := (entryRows ∪ ch').insert uNode uRow ∪ frame
  have hXInT : ∀ k ∈ xOld, k ∈ th := fun k hk => hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hk)))
  have hdisX_B : xOld.Disjoint baseRows := fun k hx hb => hdisTB k (hXInT k hx) hb
  have hdisX_rebFr : xOld.Disjoint rebFr := by
    intro k hx hr
    rcases Finmap.mem_union.mp hr with h1 | hf
    · rcases Finmap.mem_insert.mp h1 with rfl | h2
      · exact huNotIn (Finmap.mem_union.mpr (.inr hx))
      · rcases Finmap.mem_union.mp h2 with he | hc
        · exact hDisEX k he hx
        · exact hDisCX k hc hx
    · exact hdisTF k (hXInT k hx) hf
  have hdisB_rebFr : baseRows.Disjoint rebFr := by
    intro k hb hr
    rcases Finmap.mem_union.mp hr with h1 | hf
    · exact hdisTB k (by
        rw [hthEq]; rcases Finmap.mem_insert.mp h1 with rfl | h2
        · exact Finmap.mem_insert.mpr (.inl rfl)
        · exact Finmap.mem_insert.mpr (.inr (by
            rcases Finmap.mem_union.mp h2 with he | hc
            · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))
            · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hc)))))) hb
    · exact hdisBF k hb hf
  have hheap4 : s4.heap = xOld ∪ baseRows ∪ rebFr := by
    change s2.heap = _; rw [hs2Heap]; dsimp only [postRecFr, rebFr]
    apply Finmap.ext_lookup; intro k
    by_cases hkx : k ∈ xOld
    · have hnU : k ≠ uNode := fun eq => huNotIn (eq ▸ Finmap.mem_union.mpr (.inr hkx))
      have hnEC : k ∉ entryRows ∪ ch' := fun m => (Finmap.mem_union.mp m).elim (fun he => hDisEX k he hkx) (fun hc => hDisCX k hc hkx)
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hkx)))))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hkx)))),
        Finmap.lookup_insert_of_ne _ hnU, Finmap.lookup_union_right hnEC,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkx)), Finmap.lookup_union_left hkx]
    · by_cases hkb : k ∈ baseRows
      · have hn1 : k ∉ (entryRows ∪ ch' ∪ xOld).insert uNode uRow := fun m =>
          (Finmap.mem_insert.mp m).elim (fun eq => hdisB_rebFr k hkb (Finmap.mem_union.mpr (.inl (eq ▸ Finmap.mem_insert.mpr (.inl rfl)))))
            (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => hdisB_rebFr k hkb (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr m3))))) hkx)
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hn1,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hkx]
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkx hkb)]
        by_cases hku : k = uNode
        · subst k
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert,
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
        · by_cases hkec : k ∈ entryRows ∪ ch'
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl hkec)))))),
              Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl hkec)))),
              Finmap.lookup_insert_of_ne _ hku, Finmap.lookup_union_left hkec,
              Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hkec)), Finmap.lookup_insert_of_ne _ hku]
          · have hn1 : k ∉ (entryRows ∪ ch' ∪ xOld).insert uNode uRow := fun m => (Finmap.mem_insert.mp m).elim hku (fun m2 => (Finmap.mem_union.mp m2).elim hkec hkx)
            have hn2 : k ∉ (entryRows ∪ ch').insert uNode uRow := fun m => (Finmap.mem_insert.mp m).elim hku hkec
            rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn1 hkb), Finmap.lookup_union_right hn2]
  let entriesElem : List (ℕ × Elem) := entries.map (fun eq_ => (eq_.1, (hndOf eq_.2, eq_.2)))
  have hentSp : ∀ i (hi : i < entriesElem.length), ∃ row, rebFr.lookup entriesElem[i].1 = some row ∧
      row 0 = .ptr entriesElem[i].2.1 ∧ row 1 = optPtr (entriesElem[i + 1]?.map Prod.fst) := by
    intro i hi
    have hi' : i < entries.length := by simpa [entriesElem] using hi
    have hlk := hDllE.lookup_at hi'
    have heInE : entries[i].1 ∈ entryRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlk)
    have hneU : entries[i].1 ≠ uNode := fun eq => huNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE))))))
    have hnext : (entriesElem[i + 1]?.map Prod.fst) = (entries[i + 1]?.map Prod.fst) := by
      simp [entriesElem, List.getElem?_map, Option.map_map]; rfl
    refine ⟨locEntryRow (hndOf entries[i].2) (entries[i + 1]?.map Prod.fst)
        (if _h0 : i = 0 then none else some entries[i - 1].1) (oldLoc.locate entries[i].2) uNode (oldSide entries[i].2)
        none (above (hndOf entries[i].2)), ?_, by simp [entriesElem, locEntryRow, mkRow], by rw [hnext]; simp [locEntryRow, mkRow]⟩
    rw [show entriesElem[i].1 = entries[i].1 by simp [entriesElem]]
    rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl heInE)))),
      Finmap.lookup_insert_of_ne _ hneU, Finmap.lookup_union_left heInE, hlk]
  have hentHead : optPtr (entriesElem.head?.map Prod.fst) = optPtr headOpt := by
    rw [hDllE.head_eq]; cases entries <;> rfl
  have hMapFst : entriesElem.map (fun x => x.2.1) = entries.map (fun eq_ => hndOf eq_.2) := by
    simp [entriesElem, List.map_map]
  obtain ⟨s5, newXCells, baseRows', newXList, newXHead, q5, hs5Heap, hxNotNewX, hdNewX_B', hdNewX_rebFr, hdB'_rebFr,
      hNewXMap, hNewXDll, hkB', hB'Out, hB'In, hpres5⟩ :=
    rebuildExtractorLeaf_runs M hOldX0 hOldXHead hOldXRest hxNotOldX hOldXKeys hOldXNd hOldXSp hentSp
      (hMapFst ▸ hHndNd)
      (fun x hx => by
        obtain ⟨⟨e, q⟩, hmem, rfl⟩ := List.mem_map.mp hx
        obtain ⟨_, lk, _⟩ := hBaseEntries e q hmem
        exact Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lk))
      hdisX_B hdisX_rebFr hdisB_rebFr hheap4
      (by simp [s4, s3, Store.put, hentHead]) (by simp [s4, Store.put]) (by simp [s4, s3, Store.put, hs2Nil])
  let xNewH : Rows 10 := newXCells.insert xNode (leafNodeRow entries.length newXHead)
  have hlenE : entriesElem.length = entries.length := List.length_map ..
  rw [hlenE] at hs5Heap hdNewX_B' hdNewX_rebFr
  have hNewXMap' : newXList.map Prod.snd = V_elems := by
    have : entriesElem.map Prod.snd = V_elems := by simp [entriesElem, V_elems, List.map_map]
    exact hNewXMap.trans this
  have hsz5 : s5.size = s.size - oldOwnM.keys.card - oldXAs.length + entries.length := by
    have hcardNew : xNewH.keys.card = entries.length + 1 := by
      rw [keys_insert_card_of_notMem _ (fun m => hxNotNewX (Finmap.mem_keys.mp m)), hNewXDll.card_eq]
      have : newXList.length = entries.length := by simpa [V_elems] using congrArg List.length hNewXMap'
      omega
    have hcardOld : xOld.keys.card = oldXAs.length + 1 := by
      rw [keys_insert_card_of_notMem _ (fun m => hxNotOldX (Finmap.mem_keys.mp m)), hOldXKeys, List.toFinset_card_of_nodup hOldXNd]
    have h1 : s2.size = xOld.keys.card + baseRows.keys.card + rebFr.keys.card := by
      change s4.heap.keys.card = _; rw [hheap4, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisX_rebFr, hdisB_rebFr⟩), rows_union_card hdisX_B]
    have h2 : s5.size = xNewH.keys.card + baseRows'.keys.card + rebFr.keys.card := by
      simp only [Store.size, hs5Heap]
      rw [rows_union_card (rows_disjoint_union_left.mpr ⟨hdNewX_rebFr, hdB'_rebFr⟩), rows_union_card hdNewX_B']
    rw [hkB'] at h2; omega
  -- Steps 6–10: read cNode, c'[2] -> pubReg 0, xNode, X'[2] -> pubReg 1, run `M.create.bank 24`!
  have hs5Node : s5.reg (rNode M) = .ptr uNode := by
    have := hpres5 ⟨2, by decide⟩; dsimp only at this
    change s5.reg (cReg M ⟨2, by omega⟩) = _; rw [this]; simp [s4, s3, Store.put, hs2Node]
  have hs5Stk : s5.reg (rStk M) = s.reg (rStk M) := by
    have := hpres5 ⟨1, by decide⟩; dsimp only at this
    change s5.reg (cReg M ⟨1, by omega⟩) = _; rw [this]; simp [s4, s3, Store.put]
    change s2.reg (cReg M 1) = _; rw [hs2cReg 1]; simp [s1, s0, Store.put]
  have hs5Ret : s5.reg (rRet M) = s.reg (rRet M) := by
    have := hpres5 ⟨5, by decide⟩; dsimp only at this
    change s5.reg (cReg M ⟨5, by omega⟩) = _; rw [this]; simp [s4, s3, Store.put]
    rw [hs2cReg 5]; simp [s1, s0, Store.put]
  have hs5Nil : s5.reg (rNil M) = .nil := by
    have := hpres5 ⟨8, by decide⟩; dsimp only at this
    change s5.reg (cReg M ⟨8, by omega⟩) = _; rw [this]; simp [s4, s3, Store.put, hs2Nil]
  have hs5Done : s5.reg (rDone M) = .scalar 5 := by
    have := hpres5 ⟨9, by decide⟩; dsimp only at this
    change s5.reg (cReg M ⟨9, by omega⟩) = _; rw [this]; simp [s4, s3, Store.put]
    rw [hs2cReg 9]; simp [s1, s0, Store.put, hdone]
  have huNotXB' : uNode ∉ xNewH ∪ baseRows' := fun m => (Finmap.mem_union.mp m).elim
    (fun hx => hdNewX_rebFr uNode hx (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))
    (fun hb => hdB'_rebFr uNode hb (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))
  have hlkU5 : s5.heap.lookup uNode = some uRow := by
    rw [hs5Heap, Finmap.lookup_union_right huNotXB', Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have q6 := rRead_runs s5 (rNode M) 3 (rA0 M) hs5Node hlkU5
  let s6 := s5.put (rA0 M) (.ptr cNode); have hq6 : s5.put (rA0 M) (uRow 3) = s6 := rfl; rw [hq6] at q6
  obtain ⟨cRow, hlkC_ch', hcRow2⟩ := hC'.root_row_head
  have hcInCh' : cNode ∈ ch' := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkC_ch')
  have hcNotXB' : cNode ∉ xNewH ∪ baseRows' := fun m => (Finmap.mem_union.mp m).elim
    (fun hx => hdNewX_rebFr cNode hx (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hcInCh')))))))
    (fun hb => hdB'_rebFr cNode hb (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hcInCh')))))))
  have hcNeU : cNode ≠ uNode := fun eq => huNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hcInCh'))))
  have hcNotE : cNode ∉ entryRows := fun me => hDisEC cNode me hcInCh'
  have hlkC6 : s6.heap.lookup cNode = some cRow := by
    change s5.heap.lookup cNode = _
    rw [hs5Heap, Finmap.lookup_union_right hcNotXB',
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hcInCh')))),
      Finmap.lookup_insert_of_ne _ hcNeU, Finmap.lookup_union_right hcNotE, hlkC_ch']
  have q7 := rRead_runs s6 (rA0 M) 2 (pubReg M 0) (by simp [s6, Store.put]) hlkC6
  let s7 := s6.put (pubReg M 0) (optPtr headC')
  have hq7 : s6.put (pubReg M 0) (cRow 2) = s7 := by simp [s7, hcRow2]
  rw [hq7] at q7
  have q8 := rRead_runs s7 (rNode M) 4 (rA1 M) (by simp [s7, s6, Store.put, hs5Node]) hlkU5
  let s8 := s7.put (rA1 M) (.ptr xNode); have hq8 : s7.put (rA1 M) (uRow 4) = s8 := rfl; rw [hq8] at q8
  have hlkX8 : s8.heap.lookup xNode = some (leafNodeRow entries.length newXHead) := by
    change s5.heap.lookup xNode = _
    rw [hs5Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have q9 := rRead_runs s8 (rA1 M) 2 (pubReg M 1) (by simp [s8, Store.put]) hlkX8
  let s9 := s8.put (pubReg M 1) (optPtr newXHead)
  have hq9 : s8.put (pubReg M 1) (leafNodeRow entries.length newXHead 2) = s9 := rfl; rw [hq9] at q9
  -- Prepare `M.create.bank 24` inputs: `I_new`, `DirStored10`, `Packet10` for `c'` and `xNew`
  let dNew := TNode.forkDir c' xNew
  let I_new := inputsAt false c'.pts xNew.pts
  have hLegNew : I_new.Legal := by simp [I_new, inputsAt, Inputs.Legal]
  have hLenV : V_elems.length = entries.length := List.length_map ..
  let hXNewRep_tr : TreeRep M .leaf xNew xNode (fun _ => none) (fun _ => none)
      (fun b_ => (newXList.find? (fun ce => ce.2.1 == b_)).map (fun ce => (xNode, ce.1))) newXHead xNewH := by
    have hx := TreeRep.leaf (M := M) V_elems newXList xNode (fun _ => none) newXHead newXCells hNewXMap' hNewXDll hxNotNewX (fun _ h => (h rfl).elim)
    simpa [xNewH, hLenV] using hx
  obtain ⟨cAddrs, hcNd, hcInKeys, hcPkt⟩ := hC'.packet10 hvC' (intDir := dNew) (fun q hq => by
    dsimp only [dNew, TNode.forkDir]; simp only [hq, ↓reduceIte])
  obtain ⟨xAddrs, hxNd, hxInKeys, hxPkt⟩ := hXNewRep_tr.packet10 hvXNew (intDir := dNew) (fun q hq => by
    have hnotC : q ∉ vertexFinset c'.pts := fun hc => Finset.disjoint_left.mp hDisV' hc hq
    dsimp only [dNew, TNode.forkDir]; simp only [hnotC, ↓reduceIte])
  have hcPktFull : Packet10 dNew s9.heap (s9.reg (pubReg M 0)) I_new.left cAddrs := by
    have hr0 : s9.reg (pubReg M 0) = optPtr headC' := by simp [s9, s8, s7, Store.put]
    rw [hr0]
    exact packet10_mono hcPkt (fun a ha => by
      have haC : a ∈ ch' := Finmap.mem_keys.mp (hcInKeys a ha)
      have haNotXB' : a ∉ xNewH ∪ baseRows' := fun m => (Finmap.mem_union.mp m).elim
        (fun hx => hdNewX_rebFr a hx (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr haC)))))))
        (fun hb => hdB'_rebFr a hb (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr haC)))))))
      have haNeU : a ≠ uNode := fun eq => huNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr haC))))
      have haNotE : a ∉ entryRows := fun me => hDisEC a me haC
      change s5.heap.lookup a = _
      rw [hs5Heap, Finmap.lookup_union_right haNotXB',
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr haC)))),
        Finmap.lookup_insert_of_ne _ haNeU, Finmap.lookup_union_right haNotE])
  have hxPktFull : Packet10 dNew s9.heap (s9.reg (pubReg M 1)) I_new.right xAddrs := by
    have hr1 : s9.reg (pubReg M 1) = optPtr newXHead := by simp [s9, Store.put]
    rw [hr1]
    exact packet10_mono hxPkt (fun a ha => by
      have haX : a ∈ xNewH := Finmap.mem_keys.mp (hxInKeys a ha)
      change s5.heap.lookup a = _
      rw [hs5Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl haX)), Finmap.lookup_union_left haX])
  have hDirNew : DirStored10 dNew s9.heap I_new.points := by
    have hstored : ∀ q ∈ I_new.points, ∃ row, baseRows'.lookup (dNew.base q) = some row ∧
        row 0 = .scalar q.1 ∧ row 1 = .scalar q.2 := by
      intro q hq
      have hqLR : q ∈ vertexFinset c'.pts ∪ vertexFinset xNew.pts := by simpa [I_new, inputsAt, Inputs.points, mem_upperChain] using hq
      rcases Finset.mem_union.mp hqLR with hqC | hqX
      · have hm := TNode.handleOf_mem (t := c') (upperVertices_subset _ (mem_vertexFinset.mp hqC))
        have hnotX : c'.handleOf q ∉ entriesElem.map (fun x => x.2.1) := fun m => by
          have : c'.handleOf q ∈ xNew.addrs := by rw [hXNewAddrs]; simpa [entriesElem, List.map_map] using m
          exact Finset.disjoint_left.mp hDisA' (mem_image_of_mem Prod.fst hm) this
        obtain ⟨row, lk, r0, r1, _, _, _, _⟩ := hsbC' _ hm
        have hdn : dNew.base q = c'.handleOf q := by dsimp only [dNew, TNode.forkDir]; simp only [hqC, ↓reduceIte]
        exact ⟨row, by rw [hdn, hB'Out _ hnotX, lk], r0, r1⟩
      · have hnotC : q ∉ vertexFinset c'.pts := fun hc => Finset.disjoint_left.mp hDisV' hc hqX
        have hqInE : q ∈ entries.map Prod.snd := List.mem_toFinset.mp (hXNewPts ▸ upperVertices_subset _ (mem_vertexFinset.mp hqX))
        obtain ⟨⟨e, q'⟩, hmemE, rfl⟩ := List.mem_map.mp hqInE
        have hmemV : (hndOf q', q') ∈ newXList.map Prod.snd := hNewXMap' ▸ List.mem_map.mpr ⟨(e, q'), hmemE, rfl⟩
        obtain ⟨⟨nc, el⟩, hmemN, helEq⟩ := List.mem_map.mp hmemV
        subst helEq
        obtain ⟨row, lk, r0, r1, _, _⟩ := hBaseEntries e q' hmemE
        refine ⟨Function.update (Function.update row 6 (.ptr xNode)) 7 (.ptr nc), ?_, by simpa using r0, by simpa using r1⟩
        have hdn : dNew.base q' = hndOf q' := by
          dsimp only [dNew, TNode.forkDir]; simp only [hnotC, ↓reduceIte]; exact hXNewHnd q' (List.mem_map_of_mem hmemE)
        rw [hdn]; exact hB'In nc (hndOf q', q') hmemN row lk
    refine ⟨fun q hq => ?_, fun q1 hq1 q2 hq2 eq => ?_⟩
    · obtain ⟨row, lk, r0, r1⟩ := hstored q hq
      have hbIn : dNew.base q ∈ baseRows' := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lk)
      have hbNotX : dNew.base q ∉ xNewH := fun hx => hdNewX_B' _ hx hbIn
      exact ⟨row, by change s5.heap.lookup _ = _; rw [hs5Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbIn)), Finmap.lookup_union_right hbNotX, lk], r0, r1⟩
    · obtain ⟨r1, lk1, x1, y1⟩ := hstored q1 (Finset.mem_coe.mp hq1)
      obtain ⟨r2, lk2, x2, y2⟩ := hstored q2 (Finset.mem_coe.mp hq2)
      rw [eq] at lk1; obtain rfl := Option.some.inj (lk1.symm.trans lk2)
      exact Prod.ext (Word.scalar.inj (x1.symm.trans x2)) (Word.scalar.inj (y1.symm.trans y2))
  obtain ⟨s10, ownM', rawRows, newDir, locNew, phiM', wCre, rawAddrs, q10, hs10Heap,
      hdOM'S9, hdRawS9, hdOM'Raw, hRawKeys, hRawNd, hs10r9, hRepNew, hRawPkt, hwCre, hs10cReg⟩ :=
    bank_create_runs M (d := dNew) (I := I_new) hLegNew rfl hDirNew hcPktFull hxPktFull hcNd hxNd
  -- Steps 11–13: write uNode[5] := newDir, read u[2] -> rA0, copy pubReg 0 -> rA1
  have hs10Node : s10.reg (rNode M) = .ptr uNode := by
    change s10.reg (cReg M 2) = _; rw [hs10cReg 2]; simp [s9, s8, s7, s6, Store.put, hs5Node]
  have hs10Stk : s10.reg (rStk M) = s.reg (rStk M) := by
    change s10.reg (cReg M 1) = _; rw [hs10cReg 1]; simp [s9, s8, s7, s6, Store.put, hs5Stk]
  have hs10Ret : s10.reg (rRet M) = s.reg (rRet M) := by
    change s10.reg (cReg M 5) = _; rw [hs10cReg 5]; simp [s9, s8, s7, s6, Store.put, hs5Ret]
  have hs10Nil : s10.reg (rNil M) = .nil := by
    change s10.reg (cReg M 8) = _; rw [hs10cReg 8]; simp [s9, s8, s7, s6, Store.put, hs5Nil]
  have hs10Done : s10.reg (rDone M) = .scalar 5 := by
    change s10.reg (cReg M 9) = _; rw [hs10cReg 9]; simp [s9, s8, s7, s6, Store.put, hs5Done]
  have huInS9 : uNode ∈ s9.heap := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkU5)
  have huNotMR : uNode ∉ ownM' ∪ rawRows := fun m => (Finmap.mem_union.mp m).elim (fun hm => hdOM'S9 uNode hm huInS9) (fun hr => hdRawS9 uNode hr huInS9)
  have hlkU10 : s10.heap.lookup uNode = some uRow := by
    rw [hs10Heap, Finmap.lookup_union_right huNotMR]; exact hlkU5
  have q11 := rWrite_runs s10 (rNode M) 5 (pubReg M 9) hs10Node hlkU10
  let uRow' := forkNodeRow true entries.length headOpt cNode xNode newDir
  have huRow'Eq : Function.update uRow 5 (s10.reg (pubReg M 9)) = uRow' := by
    rw [hs10r9]; funext k; fin_cases k <;> simp [uRow, uRow', forkNodeRow, mkRow]
  let rebFr' : Rows 10 := (entryRows ∪ ch').insert uNode uRow' ∪ frame
  have hq11h : s10.heap.insert uNode (Function.update uRow 5 (s10.reg (pubReg M 9))) = ownM' ∪ rawRows ∪ (xNewH ∪ baseRows' ∪ rebFr') := by
    rw [huRow'Eq, hs10Heap, rows_insert_union_right huNotMR]
    congr 1; change s5.heap.insert uNode uRow' = _
    rw [hs5Heap, rows_insert_union_right huNotXB']
    congr 1; dsimp only [rebFr, rebFr']
    have huNotF : uNode ∉ frame := fun hf => hdisTF uNode (hthEq ▸ Finmap.mem_insert.mpr (.inl rfl)) hf
    rw [rows_insert_union huNotF, rows_insert_insert]
  rw [hq11h] at q11
  let s11 : Store (Regs M) 10 := ⟨s10.reg, ownM' ∪ rawRows ∪ (xNewH ∪ baseRows' ∪ rebFr')⟩
  have hsz11 : s11.size = s10.size := by simp only [Store.size, s11]; rw [← hq11h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkU10)
  have hlkU11 : s11.heap.lookup uNode = some uRow' := by
    rw [Finmap.lookup_union_right huNotMR, Finmap.lookup_union_right huNotXB',
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have q12 := rRead_runs s11 (rNode M) 2 (rA0 M) hs10Node hlkU11
  let s12 := s11.put (rA0 M) (optPtr headOpt); have hq12 : s11.put (rA0 M) (uRow' 2) = s12 := rfl; rw [hq12] at q12
  have hRawHead : s10.reg (pubReg M 0) = optPtr rawAddrs.head? := reportPacket10_head_eq hRawPkt
  have q13 := rCopy_runs s12 (pubReg M 0) (rA1 M); let s13 := s12.put (rA1 M) (optPtr rawAddrs.head?)
  have hq13 : s12.put (rA1 M) (s12.reg (pubReg M 0)) = s13 := by simp [s13, s12, s11, Store.put, hRawHead]
  rw [hq13] at q13
  -- Step 14: `lockstepUpdateLocsCode M` on `(entryRows, rawRows)`!
  let lockFr : Rows 10 := ownM' ∪ xNewH ∪ baseRows' ∪ (ch'.insert uNode uRow' ∪ frame)
  have huNotE : uNode ∉ entryRows := fun me => huNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl me))))))
  have hEInS9 : ∀ k ∈ entryRows, k ∈ s9.heap := fun k hk => by
    change k ∈ s5.heap; rw [hs5Heap]
    exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl hk)))))))
  have hdisE_Raw : entryRows.Disjoint rawRows := fun k he hr => hdRawS9 k hr (hEInS9 k he)
  have hdisE_Lock : entryRows.Disjoint lockFr := by
    intro k he hl
    rcases Finmap.mem_union.mp hl with h1 | hrest
    · rcases Finmap.mem_union.mp h1 with h2 | hb
      · rcases Finmap.mem_union.mp h2 with hm | hx
        · exact hdOM'S9 k hm (hEInS9 k he)
        · exact hdNewX_rebFr k hx (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl he))))))
      · exact hdB'_rebFr k hb (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl he))))))
    · rcases Finmap.mem_union.mp hrest with hcu | hf
      · rcases Finmap.mem_insert.mp hcu with rfl | hc
        · exact huNotE he
        · exact hDisEC k he hc
      · exact hdisTF k (hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he)))))))) hf
  have hdisRaw_Lock : rawRows.Disjoint lockFr := by
    intro k hr hl
    rcases Finmap.mem_union.mp hl with h1 | hrest
    · rcases Finmap.mem_union.mp h1 with h2 | hb
      · rcases Finmap.mem_union.mp h2 with hm | hx
        · exact hdOM'Raw k hm hr
        · exact hdRawS9 k hr (by change k ∈ s5.heap; rw [hs5Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hx))))
      · exact hdRawS9 k hr (by change k ∈ s5.heap; rw [hs5Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
    · rcases Finmap.mem_union.mp hrest with hcu | hf
      · exact hdRawS9 k hr (by
          change k ∈ s5.heap; rw [hs5Heap]; apply Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl _)))
          rcases Finmap.mem_insert.mp hcu with rfl | hc
          · exact Finmap.mem_insert.mpr (.inl rfl)
          · exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hc))))
      · exact hdRawS9 k hr (by change k ∈ s5.heap; rw [hs5Heap]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hf))))
  have hheap13 : s13.heap = entryRows ∪ rawRows ∪ lockFr := by
    change ownM' ∪ rawRows ∪ (xNewH ∪ baseRows' ∪ rebFr') = entryRows ∪ rawRows ∪ lockFr
    dsimp only [rebFr', lockFr]; apply Finmap.ext_lookup; intro k
    by_cases hke : k ∈ entryRows
    · have hnLock : k ∉ lockFr := fun ml => hdisE_Lock k hke ml
      have hnMR : k ∉ ownM' ∪ rawRows := fun m => (Finmap.mem_union.mp m).elim
        (fun hm => hnLock (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm)))))))
        (fun hr => hdisE_Raw k hke hr)
      have hnXB : k ∉ xNewH ∪ baseRows' := fun m => (Finmap.mem_union.mp m).elim
        (fun hx => hnLock (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hx)))))))
        (fun hb => hnLock (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb)))))
      have hneU : k ≠ uNode := fun eq => huNotE (eq ▸ hke)
      rw [Finmap.lookup_union_right hnMR, Finmap.lookup_union_right hnXB,
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl hke)))),
        Finmap.lookup_insert_of_ne _ hneU, Finmap.lookup_union_left hke,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke)), Finmap.lookup_union_left hke]
    · by_cases hkr : k ∈ rawRows
      · have hnM : k ∉ ownM' := fun hm => hdOM'Raw k hm hkr
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkr)), Finmap.lookup_union_right hnM,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkr)), Finmap.lookup_union_right hke]
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hke hkr)]
        by_cases hkm : k ∈ ownM'
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkm)), Finmap.lookup_union_left hkm,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkm)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkm)), Finmap.lookup_union_left hkm]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkm hkr)]
          by_cases hkx : k ∈ xNewH
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkx)), Finmap.lookup_union_left hkx,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkx)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkx)), Finmap.lookup_union_right hkm]
          · by_cases hkb : k ∈ baseRows'
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hkx,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkm hkx)]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkx hkb),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hkm hkx) hkb)]
              by_cases hku : k = uNode
              · subst k
                rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert,
                  Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
              · by_cases hkc : k ∈ ch'
                · rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hkc)))),
                    Finmap.lookup_insert_of_ne _ hku, Finmap.lookup_union_right hke,
                    Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hkc)), Finmap.lookup_insert_of_ne _ hku]
                · have hn1 : k ∉ (entryRows ∪ ch').insert uNode uRow' := fun m => (Finmap.mem_insert.mp m).elim hku (fun m2 => (Finmap.mem_union.mp m2).elim hke hkc)
                  have hn2 : k ∉ ch'.insert uNode uRow' := fun m => (Finmap.mem_insert.mp m).elim hku hkc
                  rw [Finmap.lookup_union_right hn1, Finmap.lookup_union_right hn2]
  have hDllE_dNew : DLL (fun q n p_ => locEntryRow (dNew.base q) n p_ (oldLoc.locate q) uNode (oldSide q) none (above (dNew.base q)))
      entryRows none headOpt entries :=
    hDllE.congr (fun ax hax n p_ => by
      have hqX : ax.2 ∈ vertexFinset xNew.pts := by rw [hXNewPts]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntriesChain ▸ List.mem_map_of_mem hax))
      have hnotC : ax.2 ∉ vertexFinset c'.pts := fun hc => Finset.disjoint_left.mp hDisV' hc hqX
      have hdEq : dNew.base ax.2 = hndOf ax.2 := by simp only [dNew, TNode.forkDir, hnotC, ↓reduceIte]; exact hXNewHnd ax.2 (List.mem_map_of_mem hax)
      rw [hdEq])
  have hRawPkt13 : ReportPacket10 dNew (entryRows ∪ rawRows ∪ lockFr) locNew (optPtr rawAddrs.head?) (entries.map Prod.snd) rawAddrs := by
    have hvisEq : I_new.visible = entries.map Prod.snd := by
      simp only [I_new, inputsAt_visible, hXNewPts]; exact hEntriesV.symm
    rw [← hvisEq, ← hRawHead]
    exact reportPacket10_restrict hRawPkt (fun a ha => by
      have haR : a ∈ rawRows := Finmap.mem_keys.mp (hRawKeys ▸ List.mem_toFinset.mpr ha)
      have haNotE : a ∉ entryRows := fun me => hdisE_Raw a me haR
      have haNotM : a ∉ ownM' := fun hm => hdOM'Raw a hm haR
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haR)), Finmap.lookup_union_right haNotE,
        hs10Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haR)), Finmap.lookup_union_right haNotM])
  obtain ⟨s14, entryRows', q14, hs14Heap, hkE', hDllE', hpres14⟩ :=
    lockstepUpdateLocs_runs M hDllE_dNew hRawPkt13 hRawKeys hRawNd hdisE_Raw hdisE_Lock hdisRaw_Lock
      hheap13 (by simp [s13, s12, Store.put]) (by simp [s13, Store.put]) (by simp [s13, s12, s11, Store.put, hs10Nil])
  -- Step 15: rMode := 1
  have q15 := rConst_runs s14 1 (rMode M); let t := s14.put (rMode M) (.scalar 1)
  -- Peak algebra!
  let sPostReb := s.size - oldOwnM.keys.card - oldXAs.length + entries.length
  let P := max s.size (M.C * (1 + (UpperChain c'.pts).length + entries.length) + sPostReb)
  have hP_s : s.size ≤ P := le_max_left _ _
  have hP_cre : M.C * (1 + (UpperChain c'.pts).length + entries.length) + sPostReb ≤ P := le_max_right _ _
  have hsz2Le : s2.size ≤ P := (by omega : s2.size ≤ s.size).trans hP_s
  have hsz5Le : s5.size ≤ P := (by omega : s5.size ≤ M.C * (1 + (UpperChain c'.pts).length + entries.length) + sPostReb).trans hP_cre
  have hLenRight : I_new.right.length = entries.length := by
    simp only [I_new, inputsAt, Bool.false_eq_true, ↓reduceIte]
    rw [hXNewPts, ← hEntriesChain, List.length_map]
  have hCrePeak : M.C * (1 + I_new.left.length + I_new.right.length) + s9.heap.keys.card ≤ P := by
    have hcard9 : s9.heap.keys.card = sPostReb := hsz5
    rw [hLenRight, hcard9]; exact hP_cre
  have hsz10Le : s10.size ≤ P := (q10.output_size).trans hCrePeak
  have hsz11Le : s11.size ≤ P := hsz11.symm ▸ hsz10Le
  have hsz14Le : s14.size ≤ P := (q14.output_size).trans (by change s11.size ≤ P; exact hsz11Le)
  have hfinBody : (seqList (rNil M) [
      rRead (rNode M) 5 (pubReg M 9), M.reclaim.bank 24,
      rRead (rNode M) 2 (rA0 M), rRead (rNode M) 4 (rA1 M), rebuildExtractorLeafCode M,
      rRead (rNode M) 3 (rA0 M), rRead (rA0 M) 2 (pubReg M 0),
      rRead (rNode M) 4 (rA1 M), rRead (rA1 M) 2 (pubReg M 1), M.create.bank 24,
      rWrite (rNode M) 5 (pubReg M 9), rRead (rNode M) 2 (rA0 M),
      rCopy (pubReg M 0) (rA1 M), lockstepUpdateLocsCode M, rConst 1 (rMode M)]).Runs s0 t
      (wRec + wCre + 7 * oldXAs.length + 45 * entries.length + 62) P := by
    have c : (seqList (rNil M) [
        rRead (rNode M) 5 (pubReg M 9), M.reclaim.bank 24,
        rRead (rNode M) 2 (rA0 M), rRead (rNode M) 4 (rA1 M), rebuildExtractorLeafCode M,
        rRead (rNode M) 3 (rA0 M), rRead (rA0 M) 2 (pubReg M 0),
        rRead (rNode M) 4 (rA1 M), rRead (rA1 M) 2 (pubReg M 1), M.create.bank 24,
        rWrite (rNode M) 5 (pubReg M 9), rRead (rNode M) 2 (rA0 M),
        rCopy (pubReg M 0) (rA1 M), lockstepUpdateLocsCode M, rConst 1 (rMode M)]).Runs s0 t _ P :=
      seqList_cons_le (rNil M) (q1.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q2.mono le_rfl (by change s.size ≤ _; exact hP_s))
      (seqList_cons_le (rNil M) (q3.mono le_rfl hsz2Le)
      (seqList_cons_le (rNil M) (q4.mono le_rfl (by change s2.size ≤ _; exact hsz2Le))
      (seqList_cons_le (rNil M) (q5.mono le_rfl (max_le (by change s2.size ≤ _; exact hsz2Le) (by change s2.size - oldXAs.length + entriesElem.length ≤ P; rw [hlenE, hsz2]; exact hsz5 ▸ hsz5Le)))
      (seqList_cons_le (rNil M) (q6.mono le_rfl hsz5Le)
      (seqList_cons_le (rNil M) (q7.mono le_rfl (by change s5.size ≤ _; exact hsz5Le))
      (seqList_cons_le (rNil M) (q8.mono le_rfl (by change s5.size ≤ _; exact hsz5Le))
      (seqList_cons_le (rNil M) (q9.mono le_rfl (by change s5.size ≤ _; exact hsz5Le))
      (seqList_cons_le (rNil M) (q10.mono le_rfl hCrePeak)
      (seqList_cons_le (rNil M) (q11.mono le_rfl hsz10Le)
      (seqList_cons_le (rNil M) (q12.mono le_rfl hsz11Le)
      (seqList_cons_le (rNil M) (q13.mono le_rfl (by change s11.size ≤ _; exact hsz11Le))
      (seqList_pair_le (rNil M) (q14.mono le_rfl (by change s11.size ≤ _; exact hsz11Le))
        (q15.mono le_rfl hsz14Le))))))))))))))
    exact c.mono (by rw [hlenE]; omega) le_rfl
  have hex : (extractStep M).Runs s0 t (wRec + wCre + 7 * oldXAs.length + 45 * entries.length + 64) P :=
    (ifEq_true heqP hfinBody).mono (by omega) (max_le (by change s.size ≤ _; exact hP_s) le_rfl)
  have hstep := dispatch_mode4 hmode hdone hex
  -- Mathematical postconditions: `u'.Valid M`, `TreeRep.fork`, `SubBase`, heap regrouping!
  let u' : TNode M := .fork c' xNew newDir locNew phiM' ownM'
  have hvU' : u'.Valid M := ⟨hvC', hvXNew, hDisA', hDisV', hRepNew⟩
  have hU'Entries : entries.map Prod.snd = UpperChain (c'.pts ∪ xNew.pts) := hXNewPts ▸ hEntriesV
  have hU'Hnd : ∀ q ∈ entries.map Prod.snd, u'.handleOf q = hndOf q := by
    intro q hq
    have hqV : q ∈ vertexFinset (c'.pts ∪ xNew.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hU'Entries ▸ hq))
    have hqX : q ∈ vertexFinset xNew.pts := by rw [hXNewPts]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntriesChain ▸ hq))
    have hnotC : q ∉ vertexFinset c'.pts := fun hc => Finset.disjoint_left.mp hDisV' hc hqX
    rw [← hvU'.forkDir_eq_handleOf hqV]; simp only [TNode.forkDir, hnotC, ↓reduceIte]; exact hXNewHnd q hq
  have hAbC_zero : (fun x => if x ∈ c'.addrs then (entries.find? (fun eq_ => u'.handleOf eq_.2 == x)).map Prod.fst else none) = (fun _ => none) := by
    funext x; by_cases hx : x ∈ c'.addrs
    · simp only [hx, ↓reduceIte]
      have hnone : entries.find? (fun eq_ => u'.handleOf eq_.2 == x) = none := by
        apply List.find?_eq_none.mpr; intro eq_ hmem; simp only [beq_iff_eq]; intro eqH
        have : x ∈ xNew.addrs := by rw [← eqH, hU'Hnd _ (List.mem_map_of_mem hmem), hXNewAddrs]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hmem)
        exact Finset.disjoint_left.mp hDisA' hx this
      rw [hnone]; rfl
    · simp [hx]
  let abX' : ℕ → Option ℕ := fun x => if x ∈ xNew.addrs then (entries.find? (fun eq_ => u'.handleOf eq_.2 == x)).map Prod.fst else none
  have hX'Rep : TreeRep M .leaf xNew xNode abX' (fun _ => none)
      (fun b_ => (newXList.find? (fun ce => ce.2.1 == b_)).map (fun ce => (xNode, ce.1))) newXHead xNewH := by
    have hx := TreeRep.leaf (M := M) V_elems newXList xNode abX' newXHead newXCells hNewXMap' hNewXDll hxNotNewX (fun b_ hb_ => by
      dsimp only [abX'] at hb_
      split_ifs at hb_ with hbx
      · cases hf : entries.find? (fun eq_ => u'.handleOf eq_.2 == b_) with
        | none => simp [hf] at hb_
        | some eq_ =>
          have hmem := List.mem_of_find?_eq_some hf
          have hqX : eq_.2 ∈ vertexFinset xNew.pts := by rw [hXNewPts]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntriesChain ▸ List.mem_map_of_mem hmem))
          have hbe : u'.handleOf eq_.2 = b_ := beq_iff_eq.mp (by simpa using List.find?_some hf)
          exact ⟨eq_.2, hqX, (hXNewHnd eq_.2 (List.mem_map_of_mem hmem)).trans ((hU'Hnd eq_.2 (List.mem_map_of_mem hmem)).symm.trans hbe)⟩
      · exact (hb_ rfl).elim)
    simpa [xNewH, hLenV] using hx
  have hC'Rep : TreeRep M fc c' cNode (fun x => if x ∈ c'.addrs then (entries.find? (fun eq_ => u'.handleOf eq_.2 == x)).map Prod.fst else none)
      topC' leafC' headC' ch' := hAbC_zero.symm ▸ hC'
  have hDllE'_u' : DLL (fun q n p_ =>
      let b_ := u'.handleOf q
      let sd := decide (q ∈ vertexFinset xNew.pts)
      let bel := if sd then (fun _ => none) b_ else topC' b_
      locEntryRow b_ n p_ (locNew.locate q) uNode sd bel (above b_)) entryRows' none headOpt entries :=
    hDllE'.congr (fun ax hax n p_ => by
      have hqV : ax.2 ∈ vertexFinset (c'.pts ∪ xNew.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hU'Entries ▸ List.mem_map_of_mem hax))
      have hqX : ax.2 ∈ vertexFinset xNew.pts := by rw [hXNewPts]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntriesChain ▸ List.mem_map_of_mem hax))
      dsimp only; rw [show dNew.base ax.2 = u'.handleOf ax.2 from hvU'.forkDir_eq_handleOf hqV]
      simp only [decide_eq_true hqX, ↓reduceIte])
  have hAbU' : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (c'.pts ∪ xNew.pts), u'.handleOf q = b_ := by
    intro b_ hb_
    obtain ⟨q, hqV, hqEq⟩ := hAbEntries b_ hb_
    have hqV' : q ∈ vertexFinset (c'.pts ∪ xNew.pts) := hXNewPts.symm ▸ hqV
    refine ⟨q, hqV', ?_⟩
    rw [← hvU'.forkDir_eq_handleOf hqV']; dsimp only [TNode.forkDir]
    split_ifs with hqc
    · simpa [hqc] using hqEq
    · have hqX : q ∈ vertexFinset xNew.pts := (Finset.mem_union.mp (vertices_union_subset c'.pts xNew.pts hqV')).resolve_left hqc
      have hqM : q ∈ entries.map Prod.snd := List.mem_toFinset.mp (hXNewPts ▸ upperVertices_subset _ (mem_vertexFinset.mp hqX))
      rw [hXNewHnd q hqM]; simpa [hqc] using hqEq
  let th' := (entryRows' ∪ ownM' ∪ ch' ∪ xNewH).insert uNode (forkNodeRow true (UpperChain (c'.pts ∪ xNew.pts)).length headOpt cNode xNode newDir)
  have huRow'Len : forkNodeRow true (UpperChain (c'.pts ∪ xNew.pts)).length headOpt cNode xNode newDir = uRow' := by
    have : (UpperChain (c'.pts ∪ xNew.pts)).length = entries.length := by rw [← hU'Entries, List.length_map]
    simp [uRow', this]
  have hdisC'X' : ch'.Disjoint xNewH := fun k hc hx => hdNewX_rebFr k hx (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hc))))))
  have hdisOM'C' : ownM'.Disjoint ch' := fun k hm hc => hdOM'S9 k hm (by change k ∈ s5.heap; rw [hs5Heap]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hc))))))))
  have hdisOM'X' : ownM'.Disjoint xNewH := fun k hm hx => hdOM'S9 k hm (by change k ∈ s5.heap; rw [hs5Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hx))))
  have hdisE'C' : entryRows'.Disjoint ch' := by rw [rows_disjoint_iff_keys, hkE', ← rows_disjoint_iff_keys]; exact hDisEC
  have hdisE'X' : entryRows'.Disjoint xNewH := fun k he hx => hdNewX_rebFr k hx (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hkE' ▸ Finmap.mem_keys.mpr he))))))))
  have hdisE'OM' : entryRows'.Disjoint ownM' := fun k he hm => hdOM'S9 k hm (hEInS9 k (Finmap.mem_keys.mp (hkE' ▸ Finmap.mem_keys.mpr he)))
  have huNotUnion : uNode ∉ entryRows' ∪ ownM' ∪ ch' ∪ xNewH := fun m =>
    (Finmap.mem_union.mp m).elim (fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim
      (fun he => huNotE (Finmap.mem_keys.mp (hkE' ▸ Finmap.mem_keys.mpr he)))
      (fun hm => huNotMR (Finmap.mem_union.mpr (.inl hm))))
      (fun hc => huNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hc))))))
      (fun hx => huNotXB' (Finmap.mem_union.mpr (.inl hx)))
  let topIn' : ℕ → Option ℕ := fun b_ =>
    match entries.find? (fun eq_ => u'.handleOf eq_.2 == b_) with
    | some eq_ => some eq_.1
    | none => if b_ ∈ c'.addrs then topC' b_ else none
  let leafMap' : ℕ → Option (ℕ × ℕ) := fun b_ => if b_ ∈ c'.addrs then leafC' b_ else (newXList.find? (fun ce => ce.2.1 == b_)).map (fun ce => (xNode, ce.1))
  have htr' : TreeRep M (.branch true fc .leaf) u' uNode above topIn' leafMap' headOpt th' :=
    TreeRep.fork true fc .leaf c' xNew newDir locNew phiM' ownM' uNode cNode xNode
      above topC' (fun _ => none) leafC' (fun b_ => (newXList.find? (fun ce => ce.2.1 == b_)).map (fun ce => (xNode, ce.1)))
      headC' newXHead headOpt ch' xNewH entryRows' entries hU'Entries hDllE'_u'
      (fun q hq => by obtain ⟨⟨a, q'⟩, hm, rfl⟩ := List.mem_map.mp (hU'Entries.symm ▸ hq); exact ⟨a, hm⟩)
      hC'Rep hX'Rep
      hdisC'X' hdisOM'C' hdisOM'X' hdisE'C' hdisE'X' hdisE'OM' huNotUnion hAbU'
  -- Heap disjointness & regrouping
  have hdisTh'B' : th'.Disjoint baseRows' := by
    intro k hk hb
    rcases Finmap.mem_insert.mp hk with rfl | h1
    · exact huNotXB' (Finmap.mem_union.mpr (.inr hb))
    · rcases Finmap.mem_union.mp h1 with h2 | hx
      · rcases Finmap.mem_union.mp h2 with h3 | hc
        · rcases Finmap.mem_union.mp h3 with he | hm
          · exact hdB'_rebFr k hb (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hkE' ▸ Finmap.mem_keys.mpr he))))))))
          · exact hdOM'S9 k hm (by change k ∈ s5.heap; rw [hs5Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
        · exact hdB'_rebFr k hb (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hc))))))
      · exact hdNewX_B' k hx hb
  have hdisTh'F : th'.Disjoint frame := by
    intro k hk hf
    rcases Finmap.mem_insert.mp hk with hku | h1
    · subst hku; exact hdisTF k (hthEq ▸ Finmap.mem_insert.mpr (.inl rfl)) hf
    · rcases Finmap.mem_union.mp h1 with h2 | hx
      · rcases Finmap.mem_union.mp h2 with h3 | hc
        · rcases Finmap.mem_union.mp h3 with he | hm
          · exact hdisTF k (hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hkE' ▸ Finmap.mem_keys.mpr he)))))))))) hf
          · exact hdOM'S9 k hm (by change k ∈ s5.heap; rw [hs5Heap]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hf))))
        · exact hdisTF k (hthEq ▸ Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hc)))))) hf
      · exact hdNewX_rebFr k hx (Finmap.mem_union.mpr (.inr hf))
  have hdisB'F : baseRows'.Disjoint frame := by rw [rows_disjoint_iff_keys, hkB', ← rows_disjoint_iff_keys]; exact hdisBF
  have htHeap : t.heap = th' ∪ baseRows' ∪ frame := by
    change s14.heap = _; rw [hs14Heap]; dsimp only [th', lockFr]; rw [huRow'Len]
    apply Finmap.ext_lookup; intro k
    by_cases hku : k = uNode
    · subst k
      have hnPre : uNode ∉ entryRows' := fun he => huNotUnion (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl he))))))
      have hnPre2 : uNode ∉ ownM' ∪ xNewH ∪ baseRows' := fun m => (Finmap.mem_union.mp m).elim
        (fun m1 => (Finmap.mem_union.mp m1).elim (fun hm => huNotMR (Finmap.mem_union.mpr (.inl hm))) (fun hx => huNotXB' (Finmap.mem_union.mpr (.inl hx))))
        (fun hb => huNotXB' (Finmap.mem_union.mpr (.inr hb)))
      rw [Finmap.lookup_union_right hnPre, Finmap.lookup_union_right hnPre2,
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · by_cases hke : k ∈ entryRows'
      · have h1 : k ∈ (entryRows' ∪ ownM' ∪ ch' ∪ xNewH).insert uNode uRow' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke)))))))
        rw [Finmap.lookup_union_left hke,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
          Finmap.lookup_insert_of_ne _ hku,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke)), Finmap.lookup_union_left hke]
      · rw [Finmap.lookup_union_right hke]
        by_cases hkm : k ∈ ownM'
        · have h1 : k ∈ (entryRows' ∪ ownM' ∪ ch' ∪ xNewH).insert uNode uRow' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))))
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkm)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkm)), Finmap.lookup_union_left hkm,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
            Finmap.lookup_insert_of_ne _ hku,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkm)), Finmap.lookup_union_right hke]
        · by_cases hkx : k ∈ xNewH
          · have h1 : k ∈ (entryRows' ∪ ownM' ∪ ch' ∪ xNewH).insert uNode uRow' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hkx)))
            have hnC : k ∉ ch' := fun hc => hdisC'X' k hc hkx
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkx)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkx)), Finmap.lookup_union_right hkm,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
              Finmap.lookup_insert_of_ne _ hku,
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hke hkm) hnC)]
          · by_cases hkb : k ∈ baseRows'
            · have hnTh : k ∉ (entryRows' ∪ ownM' ∪ ch' ∪ xNewH).insert uNode uRow' := fun mt => by
                have mt' : k ∈ th' := by dsimp only [th']; rwa [huRow'Len]
                exact hdisTh'B' k mt' hkb
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkm hkx),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hnTh]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hkm hkx) hkb)]
              by_cases hkc : k ∈ ch'
              · have h1 : k ∈ (entryRows' ∪ ownM' ∪ ch' ∪ xNewH).insert uNode uRow' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkc)))))
                rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hkc)), Finmap.lookup_insert_of_ne _ hku,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
                  Finmap.lookup_insert_of_ne _ hku, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkc)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hke hkm)]
              · have hn1 : k ∉ ch'.insert uNode uRow' := fun m => (Finmap.mem_insert.mp m).elim hku hkc
                have hnTh : k ∉ (entryRows' ∪ ownM' ∪ ch' ∪ xNewH).insert uNode uRow' := fun m =>
                  (Finmap.mem_insert.mp m).elim hku (fun m1 => (Finmap.mem_union.mp m1).elim
                    (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hke hkm) hkc) hkx)
                rw [Finmap.lookup_union_right hn1, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnTh hkb)]
  -- Prove `SubBase live u' above topIn' leafMap' baseRows'`
  have hsb' : SubBase live u' above topIn' leafMap' baseRows' := by
    intro e he
    rcases Finset.mem_union.mp he with hC_ | hX_
    · have hmC : e.1 ∈ c'.addrs := mem_image_of_mem Prod.fst hC_
      have hnotE : e.1 ∉ entriesElem.map (fun x => x.2.1) := fun m =>
        Finset.disjoint_left.mp hDisA' hmC (by rw [hXNewAddrs]; simpa [entriesElem, List.map_map] using m)
      have hfindNone : entries.find? (fun eq_ => u'.handleOf eq_.2 == e.1) = none := by
        apply List.find?_eq_none.mpr; intro eq_ hmem; simp only [beq_iff_eq]; intro eqH
        have : e.1 ∈ xNew.addrs := by rw [← eqH, hU'Hnd _ (List.mem_map_of_mem hmem), hXNewAddrs]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hmem)
        exact Finset.disjoint_left.mp hDisA' hmC this
      obtain ⟨row, lk, r0, r1, r3, r6, r7, r8⟩ := hsbC' e hC_
      exact ⟨row, (hB'Out e.1 hnotE).trans lk, r0, r1, r3,
        by simpa [leafMap', hmC] using r6, by simpa [leafMap', hmC] using r7,
        fun _ => by simpa [topIn', hfindNone, hmC] using r8 rfl⟩
    · have hmX : e.1 ∈ xNew.addrs := mem_image_of_mem Prod.fst hX_
      have hnotC : e.1 ∉ c'.addrs := fun m => Finset.disjoint_left.mp hDisA' m hmX
      have hmemV : e ∈ newXList.map Prod.snd := hNewXMap' ▸ List.mem_toFinset.mp hX_
      obtain ⟨⟨nc, el⟩, hmemN, helEq⟩ := List.mem_map.mp hmemV
      subst helEq
      obtain ⟨⟨eU, q⟩, hmemE, hqEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hX_)
      subst hqEq
      obtain ⟨row, lk, r0, r1, r3, r8⟩ := hBaseEntries eU q hmemE
      have hlkNew := hB'In nc (hndOf q, q) hmemN row lk
      have hfindX : newXList.find? (fun ce => ce.2.1 == hndOf q) = some (nc, (hndOf q, q)) := by
        have hndX : (newXList.map (fun ce => ce.2.1)).Nodup := by
          have : newXList.map (fun ce => ce.2.1) = entries.map (fun eq_ => hndOf eq_.2) := by
            rw [show newXList.map (fun ce => ce.2.1) = (newXList.map Prod.snd).map Prod.fst by simp [List.map_map],
              hNewXMap']; simp [V_elems, List.map_map]
          rw [this]; exact hHndNd
        cases hf : newXList.find? (fun ce => ce.2.1 == hndOf q) with
        | none => exact absurd (List.find?_eq_none.mp hf (nc, (hndOf q, q)) hmemN) (by simp)
        | some ce =>
          have hbe : ce.2.1 = hndOf q := beq_iff_eq.mp (by simpa using List.find?_some hf)
          obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
          obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmemN
          have hij := nodup_getElem_inj hndX (i := i) (j := j) (by simpa using hi) (by simpa using hj) (by simp [hgi, hgj, hbe])
          subst hij; rw [hgi.symm.trans hgj]
      have hfindEnt : entries.find? (fun eq_ => u'.handleOf eq_.2 == hndOf q) = some (eU, q) := by
        cases hf : entries.find? (fun eq_ => u'.handleOf eq_.2 == hndOf q) with
        | none => exact absurd (List.find?_eq_none.mp hf (eU, q) hmemE) (by simp [hU'Hnd q (List.mem_map_of_mem hmemE)])
        | some eq_ =>
          have hmem := List.mem_of_find?_eq_some hf
          have hbe : u'.handleOf eq_.2 = hndOf q := beq_iff_eq.mp (by simpa using List.find?_some hf)
          have hEqH : hndOf eq_.2 = hndOf q := (hU'Hnd eq_.2 (List.mem_map_of_mem hmem)).symm.trans hbe
          obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmem
          obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmemE
          have hij := nodup_getElem_inj hHndNd (i := i) (j := j) (by simpa using hi) (by simpa using hj) (by simp [hgi, hgj, hEqH])
          subst hij; rw [hgi.symm.trans hgj]
      refine ⟨Function.update (Function.update row 6 (.ptr xNode)) 7 (.ptr nc), hlkNew,
        by simpa using r0, by simpa using r1, by simpa using r3,
        by simp [leafMap', hnotC, hfindX, optPtr], by simp [leafMap', hnotC, hfindX, optPtr],
        fun hab => by simp [topIn', hfindEnt, optPtr]; exact r8 hab⟩
  -- Register postconditions
  have htStk : t.reg (rStk M) = s.reg (rStk M) := by
    have := hpres14 ⟨1, by decide⟩; dsimp only at this
    simp only [t, Store.put, Function.update_of_ne (by simp : rStk M ≠ rMode M)]
    change s14.reg (cReg M ⟨1, by omega⟩) = _; rw [this]; simp [s13, s12, s11, Store.put, hs10Stk]
  have htNode : t.reg (rNode M) = .ptr uNode := by
    have := hpres14 ⟨2, by decide⟩; dsimp only at this
    simp only [t, Store.put, Function.update_of_ne (by simp : rNode M ≠ rMode M)]
    change s14.reg (cReg M ⟨2, by omega⟩) = _; rw [this]; simp [s13, s12, s11, Store.put, hs10Node]
  have htRet : t.reg (rRet M) = s.reg (rRet M) := by
    have := hpres14 ⟨5, by decide⟩; dsimp only at this
    simp only [t, Store.put, Function.update_of_ne (by simp : rRet M ≠ rMode M)]
    change s14.reg (cReg M ⟨5, by omega⟩) = _; rw [this]; simp [s13, s12, s11, Store.put, hs10Ret]
  have htNil : t.reg (rNil M) = .nil := by
    have := hpres14 ⟨8, by decide⟩; dsimp only at this
    simp only [t, Store.put, Function.update_of_ne (by simp : rNil M ≠ rMode M)]
    change s14.reg (cReg M ⟨8, by omega⟩) = _; rw [this]; simp [s13, s12, s11, Store.put, hs10Nil]
  have htDone : t.reg (rDone M) = .scalar 5 := by
    have := hpres14 ⟨9, by decide⟩; dsimp only at this
    simp only [t, Store.put, Function.update_of_ne (by simp : rDone M ≠ rMode M)]
    change s14.reg (cReg M ⟨9, by omega⟩) = _; rw [this]; simp [s13, s12, s11, Store.put, hs10Done]
  have hBaseFields : ∀ e q, (e, q) ∈ entries → ∀ r1 r2, baseRows.lookup (hndOf q) = some r1 → baseRows'.lookup (hndOf q) = some r2 →
      r2 0 = r1 0 ∧ r2 1 = r1 1 ∧ r2 2 = r1 2 ∧ r2 3 = r1 3 ∧ r2 4 = r1 4 ∧ r2 5 = r1 5 ∧ r2 8 = r1 8 ∧ r2 9 = r1 9 := by
    intro e q hmem r1 r2 lk1 lk2
    have hmemV : (hndOf q, q) ∈ newXList.map Prod.snd := hNewXMap' ▸ List.mem_map.mpr ⟨(e, q), hmem, rfl⟩
    obtain ⟨⟨nc, el⟩, hmemN, helEq⟩ := List.mem_map.mp hmemV
    subst helEq
    have hlk := hB'In nc (hndOf q, q) hmemN r1 lk1
    obtain rfl := Option.some.inj (lk2.symm.trans hlk)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨t, newDir, phiM', wRec, wCre, locNew, ownM', th', baseRows', topIn', leafMap',
    hstep.mono (by omega) (max_le (max_le hP_s le_rfl) (by change s14.size ≤ P; exact hsz14Le)),
    hwRec, by rw [← hLenRight]; exact hwCre, htHeap, hdisTh'B', hdisTh'F, hdisB'F,
    hvU', htr', hsb', fun b_ => by dsimp only [topIn']; cases entries.find? (fun eq_ => u'.handleOf eq_.2 == b_) <;> rfl, hkB',
    fun k hk => hB'Out k (by simpa [entriesElem, List.map_map] using hk), hBaseFields,
    by simp [t, Store.put], htStk, htNode, htRet, htNil, htDone⟩

end DCH.Unified.JoinDelete
