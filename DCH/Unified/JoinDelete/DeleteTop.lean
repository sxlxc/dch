module

public import DCH.Unified.JoinDelete.Delete
import Mathlib.Tactic

/-! Top-level `deleteCode` and `delete_runs` for `PhysJoinDelete M`.
Runs in `TopRegs M := Regs M + 4` registers so the 4 outer saved registers
(`sRoot`, `sBase`, `sOldRc`, `sNil`) are preserved automatically across
`(engine M).bank 4` and `(spliceRootReportCode M).bank 4`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-! ### Top-Level Register Convention (`TopRegs M = Regs M + 4`) -/

/-- Total registers for `PhysJoinDelete M`: `Regs M` engine bank + 4 outer saved registers. -/
abbrev TopRegs (M : PhysMerger) : ℕ := Regs M + 4

theorem ten_le_topRegs (M : PhysMerger) : 10 ≤ TopRegs M := by
  dsimp [TopRegs, Regs]; have := M.hregs; omega

/-- Embed an engine-bank register into `TopRegs M`. -/
def liftReg (M : PhysMerger) (r : Fin (Regs M)) : Fin (TopRegs M) :=
  Fin.castAdd 4 r

/-- Public port register `i` (`0..9`) inside `TopRegs M`. -/
def topPub (M : PhysMerger) (i : Fin 10) : Fin (TopRegs M) :=
  liftReg M (pubReg M i)

/-- Outer saved register `i` (`0..3`), preserved across every `(P : Routine (Regs M) 10).bank 4`. -/
def sReg (M : PhysMerger) (i : Fin 4) : Fin (TopRegs M) :=
  Fin.natAdd (Regs M) i

@[simp] theorem liftReg_inj_iff (M : PhysMerger) (r1 r2 : Fin (Regs M)) :
    liftReg M r1 = liftReg M r2 ↔ r1 = r2 := by
  constructor
  · intro h; exact Fin.ext (by simpa [liftReg] using congrArg Fin.val h)
  · exact congrArg (liftReg M)

@[simp] theorem sReg_inj_iff (M : PhysMerger) (i j : Fin 4) :
    sReg M i = sReg M j ↔ i = j := by
  constructor
  · intro h; exact Fin.ext (by have := congrArg Fin.val h; simp [sReg] at this; omega)
  · exact congrArg (sReg M)

@[simp] theorem liftReg_ne_sReg (M : PhysMerger) (r : Fin (Regs M)) (i : Fin 4) :
    liftReg M r ≠ sReg M i := by
  intro h; have := congrArg Fin.val h; simp [liftReg, sReg] at this; omega

@[simp] theorem sReg_ne_liftReg (M : PhysMerger) (i : Fin 4) (r : Fin (Regs M)) :
    sReg M i ≠ liftReg M r := (liftReg_ne_sReg M r i).symm

@[simp] theorem topPub_inj_iff (M : PhysMerger) (i j : Fin 10) :
    topPub M i = topPub M j ↔ i = j := by
  simp [topPub]

@[simp] theorem topPub_ne_sReg (M : PhysMerger) (i : Fin 10) (j : Fin 4) :
    topPub M i ≠ sReg M j := liftReg_ne_sReg M (pubReg M i) j

@[simp] theorem sReg_ne_topPub (M : PhysMerger) (j : Fin 4) (i : Fin 10) :
    sReg M j ≠ topPub M i := (topPub_ne_sReg M i j).symm

@[simp] theorem topPub_ne_liftCReg (M : PhysMerger) (i : Fin 10) (j : Fin 24) :
    topPub M i ≠ liftReg M (cReg M j) := by
  simp [topPub]

@[simp] theorem liftCReg_ne_topPub (M : PhysMerger) (j : Fin 24) (i : Fin 10) :
    liftReg M (cReg M j) ≠ topPub M i := by
  simp [topPub]

theorem topPub_eq_fin (M : PhysMerger) (i : Fin 10) :
    topPub M i = ⟨i.val, by have := ten_le_topRegs M; omega⟩ := by
  ext; rfl

abbrev sRoot (M : PhysMerger) : Fin (TopRegs M) := sReg M 0
abbrev sBase (M : PhysMerger) : Fin (TopRegs M) := sReg M 1
abbrev sOldRc (M : PhysMerger) : Fin (TopRegs M) := sReg M 2
abbrev sNil (M : PhysMerger) : Fin (TopRegs M) := sReg M 3

abbrev tMode (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rMode M)
abbrev tStk  (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rStk M)
abbrev tNode (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rNode M)
abbrev tBase (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rBase M)
abbrev tLoc  (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rLoc M)
abbrev tRet  (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rRet M)
abbrev tNil  (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rNil M)
abbrev tDone (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rDone M)
abbrev tA0   (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA0 M)
abbrev tA1   (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA1 M)
abbrev tA2   (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA2 M)
abbrev tA4   (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA4 M)
abbrev tA9   (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA9 M)

/-- Lift any `Routine (Regs M) 10` execution to `TopRegs M` via `.bank 4`. -/
theorem bank4_runs {M : PhysMerger} {P : Routine (Regs M) 10}
    {s : Store (TopRegs M) 10} {tb : Store (Regs M) 10} {k p : ℕ}
    (hrun : P.Runs s.base tb k p) :
    (P.bank 4).Runs s (tb.extend s.extra) k p := by
  have h := Routine.bank_runs P s.extra hrun
  rwa [Store.extend_base] at h

@[simp] theorem extend_reg_liftReg {M : PhysMerger} (tb : Store (Regs M) 10) (ex : Fin 4 → Word)
    (r : Fin (Regs M)) : (tb.extend ex).reg (liftReg M r) = tb.reg r := by
  simp [liftReg, Store.extend]

@[simp] theorem extend_reg_sReg {M : PhysMerger} (tb : Store (Regs M) 10) (ex : Fin 4 → Word)
    (i : Fin 4) : (tb.extend ex).reg (sReg M i) = ex i := by
  simp [sReg, Store.extend]

@[simp] theorem base_reg_eq {M : PhysMerger} (s : Store (TopRegs M) 10) (r : Fin (Regs M)) :
    s.base.reg r = s.reg (liftReg M r) := rfl

@[simp] theorem extra_eq {M : PhysMerger} (s : Store (TopRegs M) 10) (i : Fin 4) :
    s.extra i = s.reg (sReg M i) := rfl

/-! ### Top-Level Delete Routine (`deleteCode`) -/

/-- Visible-branch body of `deleteCode M`. -/
def deleteVisibleCode (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    rWrite (sBase M) 4 (sNil M),
    rRead (sBase M) 5 (sOldRc M),
    rWrite (sBase M) 5 (sNil M),
    rRead (sRoot M) 1 (tNode M),
    rCopy (sBase M) (tBase M),
    rRead (sBase M) 8 (tLoc M),
    rConst 0 (tMode M),
    rClear (tStk M),
    rClear (tNil M),
    rConst 5 (tDone M),
    (engine M).bank 4,
    rCopy (sRoot M) (tA0 M),
    rCopy (sOldRc M) (tA1 M),
    rCopy (tRet M) (tA2 M),
    (spliceRootReportCode M).bank 4,
    rCopy (tA2 M) (topPub M 0),
    rConst 1 (topPub M 1),
    rCopy (sRoot M) (topPub M 9)
  ]

/-- Full Join–Delete `delete` routine (`reg 9 = ptr root`, `reg 0 = ptr (handle p)`).
Marks `baseRows[b]` dead, returns `O(1)` (`reg 1 = 0`, `reg 0 = nil`) when `p` is hidden,
or runs `(engine M).bank 4` + `(spliceRootReportCode M).bank 4` when `p` is visible. -/
def deleteCode (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    rClear (sNil M),
    rCopy (topPub M 9) (sRoot M),
    rCopy (topPub M 0) (sBase M),
    rConst 1 (tA9 M),
    rWrite (sBase M) 2 (sNil M),
    rWrite (sBase M) 3 (tA9 M),
    rRead (sBase M) 4 (tA4 M),
    ifEq (tA4 M) (sNil M)
      (seqList (sNil M) [
        rClear (topPub M 0),
        rConst 0 (topPub M 1)
      ])
      (deleteVisibleCode M)
  ]

/-! ### Pure Invariant Helpers for `delete_runs` -/

theorem treeRep_leafMap_none_of_notMem {M : PhysMerger} {f : Form} {t : TNode M}
    {rNode : ℕ} {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)}
    {headOpt : Option ℕ} {th : Rows 10}
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) {b : ℕ} (hnot : b ∉ t.addrs) :
    leafMap b = none := by
  induction hr with
  | leaf xs cells leafNode _ _ _ hMatch _ _ _ =>
    dsimp only
    suffices h : cells.find? (fun ce => ce.2.1 == b) = none by simp [h]
    rw [List.find?_eq_none]
    intro ce hce hbeq
    have hb : ce.2.1 = b := beq_iff_eq.mp hbeq
    have hmem : ce.2 ∈ xs := hMatch ▸ List.mem_map_of_mem hce
    exact hnot (hb ▸ mem_image_of_mem Prod.fst (List.mem_toFinset.mpr hmem))
  | fork _ _ _ l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    have hnl : b ∉ l.addrs := fun m => hnot (by rw [TNode.addrs_fork]; exact Finset.mem_union_left _ m)
    have hnr : b ∉ r.addrs := fun m => hnot (by rw [TNode.addrs_fork]; exact Finset.mem_union_right _ m)
    simp [hnl, ihR hnr]

theorem treeRep_topIn_none_of_notMem {M : PhysMerger} {f : Form} {t : TNode M}
    {rNode : ℕ} {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)}
    {headOpt : Option ℕ} {th : Rows 10}
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) {b : ℕ} (hnot : b ∉ t.addrs) :
    topIn b = none := by
  induction hr with
  | leaf => rfl
  | fork _ _ _ l r dir loc phiM ownM _ _ _ _ _ _ _ _ _ _ _ _ _ _ entries hEntries _ _ _ _
      _ _ _ _ _ _ _ _ ihL ihR =>
    have hnl : b ∉ l.addrs := fun m => hnot (by rw [TNode.addrs_fork]; exact Finset.mem_union_left _ m)
    have hnr : b ∉ r.addrs := fun m => hnot (by rw [TNode.addrs_fork]; exact Finset.mem_union_right _ m)
    have hfind : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b) = none := by
      rw [List.find?_eq_none]
      intro eq_ heq hbeq
      have hb : (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 = b := beq_iff_eq.mp hbeq
      have hqU : eq_.2 ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem heq
      have hm := TNode.handleOf_mem (t := TNode.fork l r dir loc phiM ownM)
        (by rw [TNode.pts_fork]; exact upperVertices_subset _ (mem_upperChain.mp hqU))
      exact hnot (hb ▸ mem_image_of_mem Prod.fst hm)
    dsimp only; rw [hfind]; simp [hnl, ihR hnr]

private theorem nodup_fst_eq {α β : Type} {l : List (α × β)} {x y : α × β}
    (hnd : (l.map Prod.fst).Nodup) (hx : x ∈ l) (hy : y ∈ l) (eq1 : x.1 = y.1) : x = y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hnot (eq1 ▸ List.mem_map_of_mem hy')).elim
    · exact (hnot (eq1.symm ▸ List.mem_map_of_mem hx')).elim
    · exact ih hnd' hx' hy'

private theorem nodup_snd_eq {α β : Type} {l : List (α × β)} {x y : α × β}
    (hnd : (l.map Prod.snd).Nodup) (hx : x ∈ l) (hy : y ∈ l) (eq2 : x.2 = y.2) : x = y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hnot (eq2 ▸ List.mem_map_of_mem hy')).elim
    · exact (hnot (eq2.symm ▸ List.mem_map_of_mem hx')).elim
    · exact ih hnd' hx' hy'

private theorem upperChain_erase_of_notMem {S : Finset Point} {p : Point} (hp : p ∈ S)
    (hnot : p ∉ UpperChain S) : UpperChain (S.erase p) = UpperChain S := by
  have hn : p ∉ upperVertices S := fun m => hnot (mem_upperChain.mpr m)
  have hcl := upperClosure_erase_of_not_vertex hp hn
  have hv : upperVertices (↑(S.erase p) : Set Point) = upperVertices (↑S : Set Point) :=
    congrArg (Set.extremePoints ℝ) hcl
  have heq : vertexFinset (S.erase p) = vertexFinset S := by
    ext q; simp only [mem_vertexFinset, hv]
  simp only [UpperChain, heq]

private theorem baseRow_upd23 (p : Point) (extB : Option ℕ) (live rootVis : Bool)
    (rc lp lc lt nb : Option ℕ) :
    Function.update (Function.update (baseRow p extB live rootVis rc lp lc lt nb) 2 .nil) 3 (.scalar 1) =
    baseRow p none false rootVis rc lp lc lt nb := by
  funext k; fin_cases k <;> simp [baseRow, mkRow, optPtr]

private theorem baseRow_upd45 (p : Point) (extB : Option ℕ) (live rootVis : Bool)
    (rc lp lc lt nb : Option ℕ) :
    Function.update (Function.update (baseRow p extB live rootVis rc lp lc lt nb) 4 .nil) 5 .nil =
    baseRow p extB live false none lp lc lt nb := by
  funext k; fin_cases k <;> simp [baseRow, mkRow, optPtr]

private theorem baseRow_set45 (p : Point) (extB : Option ℕ) (live rootVis : Bool)
    (rc lp lc lt nb : Option ℕ) (rcNew : ℕ) :
    Function.update (Function.update (baseRow p extB live rootVis rc lp lc lt nb) 4 (.scalar 1)) 5 (.ptr rcNew) =
    baseRow p extB live true (some rcNew) lp lc lt nb := by
  funext k; fin_cases k <;> simp [baseRow, mkRow, optPtr]

private theorem dll_map_snd {α β : Type} {f : α → β} {mkA : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {mkB : β → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hagree : ∀ ax ∈ xs, ∀ n p, mkA ax.2 n p = mkB (f ax.2) n p)
    (hd : DLL mkA h prevOpt headOpt xs) :
    DLL mkB h prevOpt headOpt (xs.map (fun ax => (ax.1, f ax.2))) := by
  induction xs generalizing h prevOpt headOpt with
  | nil => exact hd
  | cons ax rest ih =>
    obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hd
    refine ⟨rfl, restH, hnot, ?_, ?_⟩
    · have hhd : (rest.map (fun ax => (ax.1, f ax.2))).head?.map Prod.fst = rest.head?.map Prod.fst := by
        cases rest <;> rfl
      rw [hhd, hagree ax (.head _) _ _]
    · have hhd : (rest.map (fun ax => (ax.1, f ax.2))).head?.map Prod.fst = rest.head?.map Prod.fst := by
        cases rest <;> rfl
      rw [hhd]
      exact ih (fun y hy => hagree y (.tail _ hy)) hrest

private theorem find_unique_of_nodup {α : Type} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l) (hpx : p x = true) (huniq : ∀ y ∈ l, p y = true → y = x) :
    l.find? p = some x := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    by_cases hpa : p a = true
    · have ha : a = x := huniq a (.head _) hpa
      subst ha; simp [List.find?, hpa]
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      have hne : x ≠ a := fun eq => hpa (eq ▸ hpx)
      have hx' : x ∈ rest := (List.mem_cons.mp hx).resolve_left hne
      simp only [List.find?, hpa']
      exact ih hx' (fun y hy => huniq y (.tail _ hy))

private theorem packet10_mono_rows {d : Directory} {h1 h2 : Rows 10} {w : Word}
    {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d h1 w ps as_) (hsub : ∀ a ∈ as_, h2.lookup a = h1.lookup a) :
    Packet10 d h2 w ps as_ := by
  induction ps generalizing w as_ with
  | nil =>
    cases as_ with
    | nil => exact hp
    | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, r0, tail⟩ := hp
      exact ⟨rfl, row, (hsub a (.head _)).trans lk, r0,
        ih tail (fun b hb => hsub b (.tail _ hb))⟩

private theorem packet10_to_outSp {d : Directory} {h : Rows 10} {w : Word}
    {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d h w ps as_) :
    as_.length = ps.length ∧
    ∀ i (hi : i < as_.length), ∃ row, h.lookup as_[i] = some row ∧
      row 0 = .ptr (d.base (ps[i]'(by have := packet10_length hp; omega))) ∧
      row 1 = optPtr as_[i + 1]? := by
  refine ⟨(packet10_length hp).symm, ?_⟩
  induction ps generalizing w as_ with
  | nil =>
    cases as_ with
    | nil => intro i hi; simp at hi
    | cons _ _ => exact hp.elim
  | cons q qs ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, r0, tail⟩ := hp
      intro i hi
      cases i with
      | zero =>
        refine ⟨row, lk, r0, ?_⟩
        have hhd := packet10_head_eq tail
        cases rest with
        | nil => simpa [optPtr] using hhd
        | cons b bs => simpa [optPtr] using hhd
      | succ j =>
        exact ih tail j (Nat.lt_of_succ_lt_succ hi)

private theorem block_liveElems_mark {M : PhysMerger} {d root handle H S weight phi owned}
    (st : BlockState M d root handle H S weight phi owned) {p : Point} (hp : p ∈ S) :
    let b := handle p
    let live' := TNode.markAddr st.live b
    st.tree.liveElems live' = (st.tree.liveElems st.live).erase (b, p) ∧
    st.tree.livePts live' = S.erase p ∧
    (∀ e ∈ st.bs, live' e.1 = true ↔ e ∈ st.tree.liveElems live') ∧
    (∀ q ∈ S.erase p, (handle q, q) ∈ st.tree.liveElems live') ∧
    (∀ e1 ∈ st.tree.liveElems live', ∀ e2 ∈ st.tree.liveElems live', e1.2 = e2.2 → e1 = e2) := by
  intro b live'
  have hbpLive : (b, p) ∈ st.tree.liveElems st.live := st.hHandleSpec p hp
  have hbpElem : (b, p) ∈ st.tree.elems := (mem_filter.mp hbpLive).1
  have hle : st.tree.liveElems live' = (st.tree.liveElems st.live).erase (b, p) := by
    ext e
    simp only [TNode.liveElems, mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨he, hlv⟩
      have hne : e.1 ≠ b := fun eq => by simp [live', TNode.markAddr, eq] at hlv
      have hlv0 : st.live e.1 = true := by simpa [live', TNode.markAddr, hne] using hlv
      exact ⟨fun eq => hne (congrArg Prod.fst eq), he, hlv0⟩
    · rintro ⟨hne, he, hlv0⟩
      have hne1 : e.1 ≠ b := fun eq => hne (st.hValid.addr_unique he hbpElem eq)
      exact ⟨he, by simpa [live', TNode.markAddr, hne1] using hlv0⟩
  have hlp : st.tree.livePts live' = S.erase p := by
    ext q
    rw [TNode.livePts, hle, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨hne, heL⟩ := Finset.mem_erase.mp he
      have hneQ : e.2 ≠ p := fun eq => hne (st.hLiveInjPt e heL (b, p) hbpLive eq)
      exact ⟨hneQ, st.hLivePts ▸ mem_image_of_mem Prod.snd heL⟩
    · rintro ⟨hneQ, hqS⟩
      have hqL : (handle q, q) ∈ st.tree.liveElems st.live := st.hHandleSpec q hqS
      exact ⟨(handle q, q), Finset.mem_erase.mpr ⟨fun eq => hneQ (congrArg Prod.snd eq), hqL⟩, rfl⟩
  refine ⟨hle, hlp, ?_, ?_, ?_⟩
  · intro e he
    by_cases h1 : e.1 = b
    · have hfalse : live' e.1 = false := by simp [live', TNode.markAddr, h1]
      rw [hfalse, hle]; simp only [Bool.false_eq_true, false_iff, Finset.mem_erase, not_and]
      intro hne heL
      exact hne (st.hValid.addr_unique (mem_filter.mp heL).1 hbpElem h1)
    · have hsame : live' e.1 = st.live e.1 := by simp [live', TNode.markAddr, h1]
      rw [hsame, st.hBsLiveMatch e he, hle, Finset.mem_erase]
      exact ⟨fun h => ⟨fun eq => h1 (congrArg Prod.fst eq), h⟩, fun h => h.2⟩
  · intro q hq
    obtain ⟨hneQ, hqS⟩ := Finset.mem_erase.mp hq
    rw [hle, Finset.mem_erase]
    exact ⟨fun eq => hneQ (congrArg Prod.snd eq), st.hHandleSpec q hqS⟩
  · intro e1 h1 e2 h2 eq
    rw [hle] at h1 h2
    exact st.hLiveInjPt e1 (Finset.mem_of_mem_erase h1) e2 (Finset.mem_of_mem_erase h2) eq

private theorem block_tree_elems_le_weight {M : PhysMerger} {d root handle H S weight phi owned}
    (st : BlockState M d root handle H S weight phi owned) :
    st.tree.elems.card ≤ weight := by
  have h3 : st.tree.elems.card ≤ st.bs.toFinset.card :=
    card_le_card (fun e he => List.mem_toFinset.mpr (st.hTreeSubBs e he))
  have h4 : st.bs.toFinset.card ≤ st.bs.length := List.toFinset_card_le _
  have h5 := st.hBsLen
  omega

private theorem block_rc_card_le_weight {M : PhysMerger} {d root handle H S weight phi owned}
    (st : BlockState M d root handle H S weight phi owned) :
    st.rcRows.keys.card ≤ weight := by
  rw [st.hRcDll.card_eq]
  have hlen : st.rcCells.length = (UpperChain S).length := by
    simpa using congrArg List.length st.hRcMatch
  rw [hlen, chain_length]
  have hsub : vertexFinset S ⊆ S := fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)
  have hS : S.card ≤ weight := by
    have := BlockRep.hist_le_weight ⟨st⟩; rwa [st.hH] at this
  exact (card_le_card hsub).trans hS

/-! ### Top-Level `delete_runs` Theorem -/


private theorem baseRow_eq_of_fields {row : Fin 10 → Word} {p : Point}
    {extB rc lp lc lt nb : Option ℕ} {live rootVis : Bool}
    (h0 : row 0 = .scalar p.1) (h1 : row 1 = .scalar p.2)
    (h2 : row 2 = optPtr extB) (h3 : row 3 = if live then .nil else .scalar 1)
    (h4 : row 4 = if rootVis then .scalar 1 else .nil) (h5 : row 5 = optPtr rc)
    (h6 : row 6 = optPtr lp) (h7 : row 7 = optPtr lc)
    (h8 : row 8 = optPtr lt) (h9 : row 9 = optPtr nb) :
    row = baseRow p extB live rootVis rc lp lc lt nb := by
  funext k; fin_cases k <;> assumption

/-- Helper: reconstruct `BaseTable` after `delAt_generated` and `spliceRootReport_runs`. -/
private theorem deleteVisible_baseTable {M : PhysMerger} {d : Directory} {root : ℕ} {handle : Point → ℕ}
    {H S : Finset Point} {weight phi : ℕ} {owned : Rows 10}
    (st : BlockState M d root handle H S weight phi owned) {p : Point}
    {t' : TNode M} {topIn' : ℕ → Option ℕ} {leafMap' : ℕ → Option (ℕ × ℕ)} {headOpt' : Option ℕ}
    {th' baseRows2 baseRows3 baseRows4 : Rows 10}
    {oldRc : ℕ} {A B rcCells' : List (ℕ × Point)} {segList : List (ℕ × Elem)}
    (hp : p ∈ S) (hpVis : p ∈ UpperChain S)
    (hbpElem : (handle p, p) ∈ st.tree.elems)
    (hbpBs : (handle p, p) ∈ st.bs)
    (hChainS : UpperChain st.tree.pts = UpperChain S)
    (hbEq : handle p = st.tree.handleOf p)
    (hrcSplit : st.rcCells = A ++ (oldRc, p) :: B)
    (hvt' : t'.Valid M)
    (hrem' : TNode.TRemoval (TNode.markAddr st.live (handle p)) st.tree t' p)
    (htr' : TreeRep M st.form t' st.treeRoot (fun _ => none) topIn' leafMap' headOpt' th')
    (hsb' : SubBase (TNode.markAddr st.live (handle p)) t' (fun _ => none) topIn' leafMap' baseRows3)
    (hdelta' : BaseDelta st.tree t' (fun _ => none) baseRows2 baseRows3)
    (hChain' : UpperChain t'.pts = UpperChain (S.erase p))
    (hbRows2Def : baseRows2 = st.baseRows.insert (handle p)
      (baseRow p none false false none
        ((st.leafMap (handle p)).map Prod.fst) ((st.leafMap (handle p)).map Prod.snd)
        (st.topIn (handle p)) (nextInList st.bs (handle p))))
    (hbRows2Keys : baseRows2.keys = st.baseRows.keys)
    (hsegMap : segList.map Prod.snd = (newlyVisible st.tree.pts t'.pts).map (fun q => (t'.handleOf q, q)))
    (hb4Keys : baseRows4.keys = baseRows3.keys)
    (hb4Out : ∀ x, x ∉ ((newlyVisible st.tree.pts t'.pts).map (fun q => (t'.handleOf q, q))).map Prod.fst →
      baseRows4.lookup x = baseRows3.lookup x)
    (hb4In : ∀ rc e, (rc, e) ∈ segList → ∀ row, baseRows3.lookup e.1 = some row →
      baseRows4.lookup e.1 = some (Function.update (Function.update row 4 (.scalar 1)) 5 (.ptr rc)))
    (hrcCellsDef : rcCells' =
      (A.map (fun cp => (cp.1, (st.tree.handleOf cp.2, cp.2))) ++ segList ++
        B.map (fun cp => (cp.1, (st.tree.handleOf cp.2, cp.2)))).map (fun x => (x.1, x.2.2)))
    (hrcMatch' : rcCells'.map Prod.snd = UpperChain (S.erase p)) :
    BaseTable d (TNode.markAddr st.live (handle p))
      (fun x => decide (∃ q ∈ UpperChain (S.erase p), t'.handleOf q = x))
      (fun x => (rcCells'.find? (fun cp => t'.handleOf cp.2 == x)).map Prod.fst)
      leafMap' topIn' st.bs baseRows4 := by
  set live' := TNode.markAddr st.live (handle p)
  set b := handle p
  set rootVis := fun x => decide (∃ q ∈ UpperChain S, st.tree.handleOf q = x)
  set rcMap := fun x => (st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == x)).map Prod.fst
  set R := newlyVisible st.tree.pts t'.pts
  set repElems : List Elem := R.map (fun q => (t'.handleOf q, q))
  set bRow4 := baseRow p none false false none
    ((st.leafMap b).map Prod.fst) ((st.leafMap b).map Prod.snd) (st.topIn b) (nextInList st.bs b)
  have hkeys4 : baseRows4.keys = (st.bs.map Prod.fst).toFinset := by
    rw [hb4Keys, hdelta'.keys_eq, hbRows2Keys, st.hBaseTable.2.1]
  refine ⟨st.hBaseTable.1, hkeys4, fun e he => ?_⟩
  have heInB : e.1 ∈ st.baseRows :=
    Finmap.mem_keys.mp (st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he))
  have heInB2 : e.1 ∈ baseRows2 := Finmap.mem_keys.mp (hbRows2Keys ▸ Finmap.mem_keys.mpr heInB)
  have heInB3 : e.1 ∈ baseRows3 := Finmap.mem_keys.mp (hdelta'.keys_eq ▸ Finmap.mem_keys.mpr heInB2)
  obtain ⟨r2, hlk2⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heInB2)
  obtain ⟨r3, hlk3⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heInB3)
  have hr2Eq : r2 = baseRow e.2 (if live' e.1 then some (d.base e.2) else none) (live' e.1)
      (if e.1 = b then false else rootVis e.1) (if e.1 = b then none else rcMap e.1)
      ((st.leafMap e.1).map Prod.fst) ((st.leafMap e.1).map Prod.snd) (st.topIn e.1) (nextInList st.bs e.1) := by
    by_cases heb : e.1 = b
    · have heEq : e = (b, p) := nodup_fst_eq st.hBaseTable.1 he hbpBs heb
      subst heEq
      rw [hbRows2Def, Finmap.lookup_insert] at hlk2; obtain rfl := Option.some.inj hlk2
      simp [bRow4, live', TNode.markAddr, b]
    · rw [hbRows2Def, Finmap.lookup_insert_of_ne _ heb, st.hBaseTable.2.2 e he] at hlk2
      obtain rfl := Option.some.inj hlk2
      have hlvEq : live' e.1 = st.live e.1 := by simp [live', TNode.markAddr, b, heb]
      simp [heb, hlvEq, rootVis, rcMap]
  have hk3 := hdelta'.fields_keep e.1 r2 r3 hlk2 hlk3
  have h678 : r3 6 = optPtr ((leafMap' e.1).map Prod.fst) ∧
      r3 7 = optPtr ((leafMap' e.1).map Prod.snd) ∧
      r3 8 = optPtr (topIn' e.1) := by
    by_cases hmemT' : e.1 ∈ t'.addrs
    · obtain ⟨e', he', hfst⟩ := mem_image.mp hmemT'
      have heEq : e' = e := nodup_fst_eq st.hBaseTable.1 (st.hTreeSubBs e' (hrem'.subset he')) he hfst
      subst heEq
      obtain ⟨rs, hlks, _, _, _, r6, r7, r8⟩ := hsb' e' he'
      obtain rfl := Option.some.inj (hlk3.symm.trans hlks)
      exact ⟨r6, r7, r8 rfl⟩
    · have hlNone : leafMap' e.1 = none := treeRep_leafMap_none_of_notMem htr' hmemT'
      have htNone : topIn' e.1 = none := treeRep_topIn_none_of_notMem htr' hmemT'
      rw [hlNone, htNone]; simp only [Option.map_none, optPtr]
      by_cases hmemT : e.1 ∈ st.tree.addrs
      · obtain ⟨r3', hlk3', h6, h7, h8⟩ := hdelta'.removed_nil e.1 hmemT hmemT'
        obtain rfl := Option.some.inj (hlk3.symm.trans hlk3')
        exact ⟨h6, h7, h8⟩
      · have hsame := hdelta'.outside e.1 hmemT
        rw [hlk2] at hsame
        obtain rfl := Option.some.inj (hlk3.symm.trans hsame)
        have hl0 : st.leafMap e.1 = none := treeRep_leafMap_none_of_notMem st.hTreeRep hmemT
        have ht0 : st.topIn e.1 = none := treeRep_topIn_none_of_notMem st.hTreeRep hmemT
        rw [hr2Eq, hl0, ht0]; simp [baseRow, mkRow, optPtr]
  have hr3Eq : r3 = baseRow e.2 (if live' e.1 then some (d.base e.2) else none) (live' e.1)
      (if e.1 = b then false else rootVis e.1) (if e.1 = b then none else rcMap e.1)
      ((leafMap' e.1).map Prod.fst) ((leafMap' e.1).map Prod.snd) (topIn' e.1) (nextInList st.bs e.1) :=
    baseRow_eq_of_fields
      (hk3.1.trans (by rw [hr2Eq]; rfl))
      (hk3.2.1.trans (by rw [hr2Eq]; rfl))
      (hk3.2.2.1.trans (by rw [hr2Eq]; rfl))
      (hk3.2.2.2.1.trans (by rw [hr2Eq]; rfl))
      (hk3.2.2.2.2.1.trans (by rw [hr2Eq]; rfl))
      (hk3.2.2.2.2.2.1.trans (by rw [hr2Eq]; rfl))
      h678.1 h678.2.1 h678.2.2
      (hk3.2.2.2.2.2.2.1.trans (by rw [hr2Eq]; rfl))
  by_cases hInRep : e.1 ∈ repElems.map Prod.fst
  · obtain ⟨eR, heR, hfstR⟩ := List.mem_map.mp hInRep
    obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp heR
    dsimp only at hfstR
    have hqU' : q ∈ UpperChain t'.pts := (List.mem_filter.mp hqR).1
    have hqElem : (t'.handleOf q, q) ∈ st.tree.elems :=
      hrem'.subset (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU')))
    have heEq : e = (t'.handleOf q, q) := nodup_fst_eq st.hBaseTable.1 he (st.hTreeSubBs _ hqElem) hfstR.symm
    subst heEq
    have hmemSeg : (t'.handleOf q, q) ∈ segList.map Prod.snd := hsegMap.symm ▸ heR
    obtain ⟨⟨rcNew, eSeg⟩, hsegIn, heSegEq⟩ := List.mem_map.mp hmemSeg
    dsimp only at heSegEq; rcases heSegEq with rfl
    have hlk4 := hb4In rcNew (t'.handleOf q, q) hsegIn r3 hlk3
    rw [hlk4, hr3Eq, baseRow_set45]
    have hvis' : decide (∃ q' ∈ UpperChain (S.erase p), t'.handleOf q' = t'.handleOf q) = true :=
      decide_eq_true ⟨q, hChain' ▸ hqU', rfl⟩
    have hfind' : rcCells'.find? (fun cp => t'.handleOf cp.2 == t'.handleOf q) = some (rcNew, q) := by
      have hmemRc' : (rcNew, q) ∈ rcCells' :=
        hrcCellsDef ▸ List.mem_map.mpr ⟨(rcNew, (t'.handleOf q, q)),
          List.mem_append_left _ (List.mem_append_right _ hsegIn), rfl⟩
      refine find_unique_of_nodup hmemRc' (by simp) ?_
      intro cp hcp hbeq
      have hcpH : t'.handleOf cp.2 = t'.handleOf q := beq_iff_eq.mp hbeq
      have hcpU' : cp.2 ∈ UpperChain t'.pts := hChain'.symm ▸ (hrcMatch' ▸ List.mem_map_of_mem hcp)
      have hptEq : cp.2 = q := congrArg Prod.snd (hvt'.addr_unique
        (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hcpU')))
        (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU'))) hcpH)
      exact nodup_snd_eq (hrcMatch' ▸ upperChain_nodup' _) hcp hmemRc' hptEq
    simp only [hvis', hfind', Option.map_some]
  · rw [hb4Out e.1 hInRep, hlk3, hr3Eq]
    have hvisEq : decide (∃ q ∈ UpperChain (S.erase p), t'.handleOf q = e.1) =
        (if e.1 = b then false else rootVis e.1) := by
      by_cases heb : e.1 = b
      · simp only [heb, ↓reduceIte, decide_eq_false_iff_not]
        rintro ⟨q, hqU', hqh⟩
        have hqP : q ∈ t'.pts := upperVertices_subset _ (mem_upperChain.mp (hChain'.symm ▸ hqU'))
        have hm := TNode.handleOf_mem hqP
        rw [hqh] at hm
        have hqp : q = p := congrArg Prod.snd (st.hValid.addr_unique (hrem'.subset hm) hbpElem rfl)
        exact hrem'.absent (hqp ▸ hqP)
      · simp only [heb, ↓reduceIte, rootVis]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨q, hqU', hqh⟩
          have hqU't : q ∈ UpperChain t'.pts := hChain'.symm ▸ hqU'
          by_cases hqOld : q ∈ UpperChain st.tree.pts
          · have hneP : q ≠ p := fun eq => hrem'.absent (eq ▸ upperVertices_subset _ (mem_upperChain.mp hqU't))
            have hEq := (TRemoval.handleOf_eq st.hValid hrem' (mem_vertexFinset.mpr (mem_upperChain.mp hqOld)) hneP).2
            exact ⟨q, hChainS ▸ hqOld, hEq.symm.trans hqh⟩
          · have hqR : q ∈ R := List.mem_filter.mpr ⟨hqU't, by simp [hqOld]⟩
            exact (hInRep (hqh ▸ List.mem_map.mpr ⟨(t'.handleOf q, q), List.mem_map_of_mem hqR, rfl⟩)).elim
        · rintro ⟨q, hqU, hqh⟩
          have hqUt : q ∈ UpperChain st.tree.pts := hChainS.symm ▸ hqU
          have hneP : q ≠ p := fun eq => heb (hqh.symm.trans (eq ▸ hbEq.symm))
          have hqV : q ∈ vertexFinset st.tree.pts := mem_vertexFinset.mpr (mem_upperChain.mp hqUt)
          have hEq := (TRemoval.handleOf_eq st.hValid hrem' hqV hneP).2
          have hqU't : q ∈ UpperChain t'.pts := by
            have hsp0 : UpperChain st.tree.pts = A.map Prod.snd ++ p :: B.map Prod.snd := by
              rw [hChainS, ← st.hRcMatch, hrcSplit, List.map_append, List.map_cons]
            have hsp1 := hrem'.splice hsp0
            rw [hsp0] at hqUt; rw [hsp1]
            simp only [List.mem_append, List.mem_cons] at hqUt ⊢
            rcases hqUt with hA | rfl | hB
            · exact .inl (.inl hA)
            · exact (hneP rfl).elim
            · exact .inr hB
          exact ⟨q, hChain' ▸ hqU't, hEq.trans hqh⟩
    have hrcEq : (rcCells'.find? (fun cp => t'.handleOf cp.2 == e.1)).map Prod.fst =
        (if e.1 = b then none else rcMap e.1) := by
      by_cases heb : e.1 = b
      · simp only [heb, ↓reduceIte]
        suffices h : rcCells'.find? (fun cp => t'.handleOf cp.2 == b) = none by simp [h]
        rw [List.find?_eq_none]
        intro cp hcp hbeq
        have hcpH : t'.handleOf cp.2 = b := beq_iff_eq.mp hbeq
        have hcpP : cp.2 ∈ t'.pts := upperVertices_subset _ (mem_upperChain.mp (hChain'.symm ▸ (hrcMatch' ▸ List.mem_map_of_mem hcp)))
        have hm := TNode.handleOf_mem hcpP; rw [hcpH] at hm
        have hqp : cp.2 = p := congrArg Prod.snd (st.hValid.addr_unique (hrem'.subset hm) hbpElem rfl)
        exact hrem'.absent (hqp ▸ hcpP)
      · simp only [heb, ↓reduceIte, rcMap]
        cases hfind0 : st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == e.1) with
        | none =>
          suffices h : rcCells'.find? (fun cp => t'.handleOf cp.2 == e.1) = none by simp [h]
          rw [List.find?_eq_none]
          intro cp hcp hbeq
          have hcpH : t'.handleOf cp.2 = e.1 := beq_iff_eq.mp hbeq
          have hcpU' : cp.2 ∈ UpperChain t'.pts := hChain'.symm ▸ (hrcMatch' ▸ List.mem_map_of_mem hcp)
          by_cases hOld : cp.2 ∈ UpperChain st.tree.pts
          · have hneP : cp.2 ≠ p := fun eq => hrem'.absent (eq ▸ upperVertices_subset _ (mem_upperChain.mp hcpU'))
            have hEq := (TRemoval.handleOf_eq st.hValid hrem' (mem_vertexFinset.mpr (mem_upperChain.mp hOld)) hneP).2
            have hmemOld : cp.2 ∈ st.rcCells.map Prod.snd := st.hRcMatch.symm ▸ (hChainS ▸ hOld)
            obtain ⟨cp0, hcp0, hpt0⟩ := List.mem_map.mp hmemOld
            have hnone := List.find?_eq_none.mp hfind0 cp0 hcp0
            simp [hpt0, ← hEq, hcpH] at hnone
          · have hqR : cp.2 ∈ R := List.mem_filter.mpr ⟨hcpU', by simp [hOld]⟩
            exact hInRep (hcpH ▸ List.mem_map.mpr ⟨(t'.handleOf cp.2, cp.2), List.mem_map_of_mem hqR, rfl⟩)
        | some cp0 =>
          have hmem0 := List.mem_of_find?_eq_some hfind0
          have hbeq0 : st.tree.handleOf cp0.2 = e.1 := beq_iff_eq.mp (by simpa using List.find?_some hfind0)
          have hneP : cp0.2 ≠ p := fun eq => heb (hbeq0.symm.trans (eq ▸ hbEq.symm))
          have hcp0U : cp0.2 ∈ UpperChain st.tree.pts := hChainS.symm ▸ (st.hRcMatch ▸ List.mem_map_of_mem hmem0)
          have hEq := (TRemoval.handleOf_eq st.hValid hrem' (mem_vertexFinset.mpr (mem_upperChain.mp hcp0U)) hneP).2
          have hmemAB : cp0 ∈ A ∨ cp0 ∈ B := by
            rw [hrcSplit, List.mem_append, List.mem_cons] at hmem0
            rcases hmem0 with hA | rfl | hB
            · exact .inl hA
            · exact (hneP rfl).elim
            · exact .inr hB
          have hmemRc' : cp0 ∈ rcCells' := by
            rw [hrcCellsDef]
            rcases hmemAB with hA | hB
            · exact List.mem_map.mpr ⟨(cp0.1, (st.tree.handleOf cp0.2, cp0.2)),
                List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hA)), rfl⟩
            · exact List.mem_map.mpr ⟨(cp0.1, (st.tree.handleOf cp0.2, cp0.2)),
                List.mem_append_right _ (List.mem_map_of_mem hB), rfl⟩
          have hfind' : rcCells'.find? (fun cp => t'.handleOf cp.2 == e.1) = some cp0 := by
            refine find_unique_of_nodup hmemRc' (by simp [hEq, hbeq0]) ?_
            intro cp hcp hbeq
            have hcpH : t'.handleOf cp.2 = e.1 := beq_iff_eq.mp hbeq
            have hcpU' : cp.2 ∈ UpperChain t'.pts := hChain'.symm ▸ (hrcMatch' ▸ List.mem_map_of_mem hcp)
            have hm1 : (t'.handleOf cp.2, cp.2) ∈ t'.elems :=
              TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hcpU'))
            have hm2 : (t'.handleOf cp0.2, cp0.2) ∈ t'.elems :=
              TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp (hChain'.symm ▸ (hrcMatch' ▸ List.mem_map_of_mem hmemRc'))))
            have hElemEq := hvt'.addr_unique hm1 hm2 (hcpH.trans (hEq.trans hbeq0).symm)
            have hptEq : cp.2 = cp0.2 := (Prod.mk.inj hElemEq).2
            exact nodup_snd_eq (hrcMatch' ▸ upperChain_nodup' _) hcp hmemRc' hptEq
          simp [hfind']
    dsimp only; rw [hvisEq, hrcEq]

/-- Visible-branch execution of `deleteCode M` starting from the post-preamble store `s7`. -/
private theorem deleteVisible_runs (M : PhysMerger) {d : Directory} {root : ℕ} {handle : Point → ℕ}
    {H S : Finset Point} {weight phi : ℕ} {owned frame : Rows 10} {p : Point}
    (st : BlockState M d root handle H S weight phi owned)
    (hp : p ∈ S) (hpVis : p ∈ UpperChain S)
    (hdisOF : owned.Disjoint frame) (hdir : DirStored10 d frame H)
    {s7 : Store (TopRegs M) 10}
    (hs7Heap : s7.heap = ((st.rcRows.insert root (headerRow st.rcHead st.treeRoot st.blHead st.blTail)) ∪
      (st.baseRows.insert (handle p) (baseRow p none false
        (decide (∃ q ∈ UpperChain S, st.tree.handleOf q = handle p))
        ((st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == handle p)).map Prod.fst)
        ((st.leafMap (handle p)).map Prod.fst) ((st.leafMap (handle p)).map Prod.snd)
        (st.topIn (handle p)) (nextInList st.bs (handle p)))) ∪ st.treeHeap) ∪ frame)
    (hs7Root : s7.reg (sRoot M) = .ptr root)
    (hs7Base : s7.reg (sBase M) = .ptr (handle p))
    (hs7Nil : s7.reg (sNil M) = .nil)
    (hs7Sz : s7.size ≤ jdConst M * (1 + weight) + frame.keys.card) :
    let report := JoinDelete.newlyVisible S (S.erase p)
    ∃ t owned' outRows phi' work outAddrs,
      (deleteVisibleCode M).Runs s7 t work (jdConst M * (1 + weight) + frame.keys.card) ∧
      t.heap = owned' ∪ outRows ∪ frame ∧
      owned'.Disjoint frame ∧ outRows.Disjoint frame ∧ owned'.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg ⟨9, by have := ten_le_topRegs M; omega⟩ = .ptr root ∧
      BlockRep M d root handle (S.erase p) (S.erase p) weight phi' owned' ∧
      t.reg ⟨1, by have := ten_le_topRegs M; omega⟩ = .scalar 1 ∧
      Packet10 d t.heap (t.reg ⟨0, by have := ten_le_topRegs M; omega⟩) report outAddrs ∧
      work + 15 + phi' ≤ phi + jdConst M * (1 + report.length) := by
  set b := handle p
  set live' := TNode.markAddr st.live b
  set hdrRow := headerRow st.rcHead st.treeRoot st.blHead st.blTail
  set rootVis := fun x => decide (∃ q ∈ UpperChain S, st.tree.handleOf q = x)
  set rcMap := fun x => (st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == x)).map Prod.fst
  set P_cap := jdConst M * (1 + weight) + frame.keys.card
  set bRow2 := baseRow p none false (rootVis b) (rcMap b)
    ((st.leafMap b).map Prod.fst) ((st.leafMap b).map Prod.snd) (st.topIn b) (nextInList st.bs b)
  set baseRows1 := st.baseRows.insert b bRow2
  have hbpLive : (b, p) ∈ st.tree.liveElems st.live := st.hHandleSpec p hp
  have hbpElem : (b, p) ∈ st.tree.elems := (mem_filter.mp hbpLive).1
  have hbpBs : (b, p) ∈ st.bs := st.hTreeSubBs _ hbpElem
  have hbInB : b ∈ st.baseRows :=
    Finmap.mem_keys.mp (st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hbpBs))
  have hbNotT : b ∉ st.treeHeap := fun m => st.hDisTB b m hbInB
  have hbRows1Keys : baseRows1.keys = st.baseRows.keys := by
    rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
  have hownedDecomp : owned = (st.rcRows.insert root hdrRow) ∪ st.baseRows ∪ st.treeHeap := by
    conv_lhs => rw [st.hOwnedEq]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = root
    · subst hk; simp [hdrRow]
    · simp only [Finmap.lookup_insert_of_ne _ hk]
      by_cases h1 : k ∈ st.rcRows
      · simp [Finmap.lookup_union_left, h1, hk]
      · by_cases h2 : k ∈ st.baseRows
        · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, hk]
        · simp [Finmap.lookup_union_right, h1, h2, hk]
  have hrootNotR : root ∉ st.rcRows := fun m => st.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl m))))
  have hrootNotB : root ∉ st.baseRows := fun m => st.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr m))))
  have hrootNotT : root ∉ st.treeHeap := fun m => st.hRootNotIn (Finmap.mem_union.mpr (.inr m))
  have hdisRT' : (st.rcRows.insert root hdrRow).Disjoint st.treeHeap := fun k h1 h2 => by
    rcases Finmap.mem_insert.mp h1 with rfl | h1'
    · exact hrootNotT h2
    · exact st.hDisTR k h2 h1'
  have hdisRB' : (st.rcRows.insert root hdrRow).Disjoint st.baseRows := fun k h1 h2 => by
    rcases Finmap.mem_insert.mp h1 with rfl | h1'
    · exact hrootNotB h2
    · exact st.hDisBR k h2 h1'
  have hdisRF' : (st.rcRows.insert root hdrRow).Disjoint frame := fun k h1 h2 =>
    hdisOF k (by rw [hownedDecomp]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisBF : st.baseRows.Disjoint frame := fun k h1 h2 =>
    hdisOF k (by rw [hownedDecomp]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2
  have hdisTF : st.treeHeap.Disjoint frame := fun k h1 h2 =>
    hdisOF k (by rw [hownedDecomp]; exact Finmap.mem_union.mpr (.inr h1)) h2
  have hdisTB1 : st.treeHeap.Disjoint baseRows1 := fun k h1 h2 =>
    st.hDisTB k h1 (Finmap.mem_keys.mp (hbRows1Keys ▸ Finmap.mem_keys.mpr h2))
  have hlkB_s7 : s7.heap.lookup b = some bRow2 := by
    have hnbR : b ∉ st.rcRows.insert root hdrRow := fun m => hdisRB' b m hbInB
    rw [hs7Heap,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_right hnbR, Finmap.lookup_insert]
  obtain ⟨hle', hlp', hbsMatch', hhSpec', hlinj'⟩ := block_liveElems_mark st hp
  have hChainS : UpperChain st.tree.pts = UpperChain S := by
    rw [st.hRootLive.chain_eq_livePts, st.hLivePts]
  have hpV : p ∈ vertexFinset st.tree.pts := mem_vertexFinset.mpr (mem_upperChain.mp (hChainS.symm ▸ hpVis))
  have hbEq : b = st.tree.handleOf p := st.hValid.handleOf_eq hpV hbpElem
  -- Locate `(oldRc, p)` in `st.rcCells`
  have hpMemRc : p ∈ st.rcCells.map Prod.snd := st.hRcMatch.symm ▸ hpVis
  obtain ⟨⟨oldRc, p'⟩, hmemRc0, hp'Eq⟩ := List.mem_map.mp hpMemRc
  have hmemRc : (oldRc, p) ∈ st.rcCells := (show p' = p from hp'Eq) ▸ hmemRc0
  obtain ⟨A, B, hrcSplit⟩ := List.append_of_mem hmemRc
  have hrcFind : st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == b) = some (oldRc, p) := by
    refine find_unique_of_nodup hmemRc (by simp [hbEq]) ?_
    intro cp hcp hbeq
    have hcpU : cp.2 ∈ UpperChain S := st.hRcMatch ▸ List.mem_map_of_mem hcp
    have hcpV : cp.2 ∈ vertexFinset st.tree.pts := mem_vertexFinset.mpr (mem_upperChain.mp (hChainS.symm ▸ hcpU))
    have hcpH : st.tree.handleOf cp.2 = b := beq_iff_eq.mp hbeq
    have hcpE : (b, cp.2) ∈ st.tree.elems := hcpH ▸ TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hcpV))
    have hptEq : cp.2 = p := congrArg Prod.snd (st.hValid.addr_unique hcpE hbpElem rfl)
    exact nodup_snd_eq (st.hRcMatch ▸ upperChain_nodup' S) hcp hmemRc hptEq
  have hrcMapB : rcMap b = some oldRc := by simp [rcMap, hrcFind]
  -- 10 setup instructions before `(engine M).bank 4`
  have v1 := (rWrite_runs s7 (sBase M) 4 (sNil M) (hs7Base) hlkB_s7).mono le_rfl hs7Sz
  let bRow3 := Function.update bRow2 4 .nil
  let s8 : Store (TopRegs M) 10 := ⟨s7.reg, s7.heap.insert b bRow3⟩
  have hs8 : (⟨s7.reg, s7.heap.insert b (Function.update bRow2 4 (s7.reg (sNil M)))⟩ : Store (TopRegs M) 10) = s8 := by
    simp [s8, bRow3, hs7Nil]
  rw [hs8] at v1
  have hs8Sz : s8.size ≤ P_cap := by
    have hEq : s8.size = s7.size := by
      change (s7.heap.insert b bRow3).keys.card = s7.heap.keys.card
      have hbIn7 : b ∈ s7.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkB_s7)
      rw [keys_insert_eq, Finset.insert_eq_of_mem hbIn7]
    omega
  have v2 := (rRead_runs s8 (sBase M) 5 (sOldRc M) (hs7Base) (Finmap.lookup_insert _)).mono le_rfl hs8Sz
  let s9 := s8.put (sOldRc M) (.ptr oldRc)
  have hs9 : s8.put (sOldRc M) (bRow3 5) = s9 := by
    simp [s9, bRow3, bRow2, baseRow, mkRow, hrcMapB, optPtr]
  rw [hs9] at v2
  have hs9Sz : s9.size ≤ P_cap := hs8Sz
  have v3 := (rWrite_runs s9 (sBase M) 5 (sNil M) (by simp [s9, s8, Store.put, hs7Base]) (Finmap.lookup_insert _)).mono le_rfl hs9Sz
  let bRow4 := baseRow p none false false none
    ((st.leafMap b).map Prod.fst) ((st.leafMap b).map Prod.snd) (st.topIn b) (nextInList st.bs b)
  let baseRows2 := st.baseRows.insert b bRow4
  have hbRow4Eq : Function.update bRow3 5 (s9.reg (sNil M)) = bRow4 := by
    have hr : s9.reg (sNil M) = .nil := by simp [s9, s8, Store.put, hs7Nil]
    rw [hr]; dsimp only [bRow3, bRow2, bRow4]; exact baseRow_upd45 ..
  have hs9HeapIns : s9.heap.insert b (Function.update bRow3 5 (s9.reg (sNil M))) =
      st.treeHeap ∪ baseRows2 ∪ ((st.rcRows.insert root hdrRow) ∪ frame) := by
    rw [hbRow4Eq]
    have h9eq : s9.heap = s7.heap.insert b bRow3 := rfl
    rw [h9eq, rows_insert_insert]
    rw [hs7Heap]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = b
    · subst hk
      rw [Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_right hbNotT, Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hk]
      by_cases hT : k ∈ st.treeHeap
      · have hnR : k ∉ st.rcRows.insert root hdrRow := fun m => hdisRT' k m hT
        have hnB : k ∉ baseRows1 := fun m => hdisTB1 k hT m
        simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hT, hnR, hnB]
      · by_cases hB : k ∈ st.baseRows
        · have hB1 : k ∈ baseRows1 := Finmap.mem_insert.mpr (.inr hB)
          have hB2 : k ∈ baseRows2 := Finmap.mem_insert.mpr (.inr hB)
          have hnR : k ∉ st.rcRows.insert root hdrRow := fun m => hdisRB' k m hB
          simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hT, hB1, hB2, hnR,
            baseRows1, baseRows2, Finmap.lookup_insert_of_ne _ hk]
        · have hB1 : k ∉ baseRows1 := fun m => (Finmap.mem_insert.mp m).elim hk hB
          have hB2 : k ∉ baseRows2 := fun m => (Finmap.mem_insert.mp m).elim hk hB
          by_cases hR : k ∈ st.rcRows.insert root hdrRow
          · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hT, hB1, hB2, hR]
          · simp [Finmap.lookup_union_right, hT, hB1, hB2, hR]
  let bigFrame := (st.rcRows.insert root hdrRow) ∪ frame
  let s10 : Store (TopRegs M) 10 := ⟨s9.reg, st.treeHeap ∪ baseRows2 ∪ bigFrame⟩
  have hs10 : (⟨s9.reg, s9.heap.insert b (Function.update bRow3 5 (s9.reg (sNil M)))⟩ : Store (TopRegs M) 10) = s10 := by
    simp [s10, bigFrame, hs9HeapIns, s9]
  rw [hs10] at v3
  have hbRows2Keys : baseRows2.keys = st.baseRows.keys := by
    rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
  have hs10Sz : s10.size ≤ P_cap := by
    have hEq : s10.size = s7.size := by
      change (st.treeHeap ∪ baseRows2 ∪ bigFrame).keys.card = s7.heap.keys.card
      rw [← hs9HeapIns]
      have h9eq : s9.heap = s7.heap.insert b bRow3 := rfl
      have hbIn7 : b ∈ s7.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkB_s7)
      rw [h9eq, rows_insert_insert, keys_insert_eq, Finset.insert_eq_of_mem hbIn7]
    omega
  have hdisTB2 : st.treeHeap.Disjoint baseRows2 := fun k h1 h2 =>
    st.hDisTB k h1 (Finmap.mem_keys.mp (hbRows2Keys ▸ Finmap.mem_keys.mpr h2))
  have hdisTFbig : st.treeHeap.Disjoint bigFrame :=
    rows_disjoint_union_right.mpr ⟨hdisRT'.symm, hdisTF⟩
  have hdisB2Fbig : baseRows2.Disjoint bigFrame :=
    rows_disjoint_union_right.mpr ⟨(fun k h1 h2 => hdisRB' k h2 (Finmap.mem_keys.mp (hbRows2Keys ▸ Finmap.mem_keys.mpr h1))),
      fun k h1 h2 => hdisBF k (Finmap.mem_keys.mp (hbRows2Keys ▸ Finmap.mem_keys.mpr h1)) h2⟩
  have hlkRoot_s10 : s10.heap.lookup root = some hdrRow := by
    have hnTB : root ∉ st.treeHeap ∪ baseRows2 := fun m =>
      (Finmap.mem_union.mp m).elim hrootNotT (fun h => hrootNotB (Finmap.mem_keys.mp (hbRows2Keys ▸ Finmap.mem_keys.mpr h)))
    dsimp only [s10, bigFrame]
    rw [Finmap.lookup_union_right hnTB, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)),
      Finmap.lookup_insert]
  have hlkB_s10 : s10.heap.lookup b = some bRow4 := by
    dsimp only [s10]
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_right hbNotT, Finmap.lookup_insert]
  have v4 := (rRead_runs s10 (sRoot M) 1 (tNode M) (by simp [s10, s9, s8, Store.put, hs7Root]) hlkRoot_s10).mono le_rfl hs10Sz
  let s11 := s10.put (tNode M) (.ptr st.treeRoot)
  have hs11 : s10.put (tNode M) (hdrRow 1) = s11 := by simp [s11, hdrRow, headerRow, mkRow]
  rw [hs11] at v4
  have v5 := (rCopy_runs s11 (sBase M) (tBase M)).mono le_rfl hs10Sz
  let s12 := s11.put (tBase M) (.ptr b)
  have hs12 : s11.put (tBase M) (s11.reg (sBase M)) = s12 := by
    simp [s12, s11, s10, s9, s8, Store.put, hs7Base]
  rw [hs12] at v5
  have v6 := (rRead_runs s12 (sBase M) 8 (tLoc M) (by simp [s12, s11, s10, s9, s8, Store.put, hs7Base]) hlkB_s10).mono le_rfl hs10Sz
  let s13 := s12.put (tLoc M) (optPtr (st.topIn b))
  have hs13 : s12.put (tLoc M) (bRow4 8) = s13 := by simp [s13, bRow4, baseRow, mkRow]
  rw [hs13] at v6
  have v7 := (rConst_runs s13 0 (tMode M)).mono le_rfl hs10Sz
  let s14 := s13.put (tMode M) (.scalar 0)
  have v8 := (rClear_runs s14 (tStk M)).mono le_rfl hs10Sz
  let s15 := s14.put (tStk M) .nil
  have v9 := (rClear_runs s15 (tNil M)).mono le_rfl hs10Sz
  let s16 := s15.put (tNil M) .nil
  have v10 := (rConst_runs s16 5 (tDone M)).mono le_rfl hs10Sz
  let s17 := s16.put (tDone M) (.scalar 5)
  -- Prepare `SubBase` and `LiveInj` for `delAt_generated`
  have hsb2 : SubBase live' st.tree (fun _ => none) st.topIn st.leafMap baseRows2 := by
    intro e he
    by_cases heb : e.1 = b
    · have hpe : e.2 = p := congrArg Prod.snd (st.hValid.addr_unique he hbpElem heb)
      refine ⟨bRow4, by rw [heb]; exact Finmap.lookup_insert _, ?_, ?_, ?_, ?_, ?_, fun _ => by rw [heb]; rfl⟩
      · rw [hpe]; rfl
      · rw [hpe]; rfl
      · simp [live', TNode.markAddr, heb, bRow4, baseRow, mkRow]
      · rw [heb]; rfl
      · rw [heb]; rfl
    · have hlk := st.hBaseTable.2.2 e (st.hTreeSubBs e he)
      have hlvEq : live' e.1 = st.live e.1 := by simp [live', TNode.markAddr, heb]
      refine ⟨_, (Finmap.lookup_insert_of_ne _ heb).trans hlk, rfl, rfl, ?_, rfl, rfl, fun _ => rfl⟩
      simp [baseRow, mkRow, hlvEq]
  have hlinjTree : LiveInj live' st.tree := hlinj'
  -- Run `(engine M).bank 4` via `delAt_generated` + `returnDone_step` + `whileNeq_finish`!
  obtain ⟨tb1, t', th', retRows, baseRows3, topIn', leafMap', headOpt', retAddrs, w1,
      hloop1, hphi1, hheapE1, hdisT'R, hdisT'B3, hdisT'Fbig, hdisRB3, hdisRFbig, hdisB3Fbig,
      hretKeys, hretNd, hretPkt, hvt', hfits', hclean', hrem', _, hRlive', htr', hsb', hdelta',
      _, hmodeE1, hstkE1, hretE1, hnilE1, hdoneE1⟩ :=
    delAt_generated M st.hGen live' st.hValid st.hFits (st.hClean.mark b) hlinjTree
      st.hTreeRep hsb2 (hChainS.symm ▸ hpVis) hbEq rfl
      hdisTB2 hdisTFbig hdisB2Fbig (show s17.base.heap = st.treeHeap ∪ baseRows2 ∪ bigFrame from rfl)
      (by simp [s17, s16, s15, s14, Store.put, tMode, tStk, tNil, tDone])
      (by simp [s17, s16, s15, s14, s13, s12, s11, Store.put, tMode, tStk, tNil, tDone, tNode, tBase, tLoc])
      (by simp [s17, s16, s15, s14, s13, s12, Store.put, tMode, tStk, tNil, tDone, tBase, tLoc])
      (by simp [s17, s16, s15, s14, s13, Store.put, tMode, tStk, tNil, tDone, tLoc])
      (by simp [s17, s16, Store.put, tNil, tDone])
      (by simp [s17, Store.put, tDone])
  have hstkNil : tb1.reg (rStk M) = .nil := by
    rw [hstkE1]; simp [s17, s16, s15, Store.put, tStk, tNil, tDone]
  obtain ⟨tb2, hloop2, hheapE2, hmodeE2, hretE2, hnilE2, hdoneE2⟩ :=
    returnDone_step M hmodeE1 hstkNil hnilE1 hdoneE1
  -- Algebraic consequences of `delAt_generated`
  have hliveElemsEq : t'.liveElems live' = st.tree.liveElems live' := by
    ext e
    simp only [TNode.liveElems, mem_filter]
    constructor
    · exact fun ⟨he, hlv⟩ => ⟨hrem'.subset he, hlv⟩
    · rintro ⟨he, hlv⟩
      have hneP : e.2 ≠ p := by
        intro eq
        have hneB : e.1 ≠ b := fun h => by simp [live', TNode.markAddr, h] at hlv
        have hlv0 : st.live e.1 = true := by simpa [live', TNode.markAddr, hneB] using hlv
        exact hneB (congrArg Prod.fst (st.hLiveInjPt e (mem_filter.mpr ⟨he, hlv0⟩) (b, p) hbpLive eq))
      exact ⟨hrem'.preserve e he hneP (.inl hlv), hlv⟩
  have hlivePtsEq : t'.livePts live' = S.erase p := by
    rw [TNode.livePts, hliveElemsEq]; exact hlp'
  have hrootLive' : t'.RootLive live' := by
    intro q hqV'
    have hqU : q ∈ UpperChain t'.pts := mem_upperChain.mpr (mem_vertexFinset.mp hqV')
    by_cases hqOld : q ∈ UpperChain st.tree.pts
    · have hneP : q ≠ p := fun eq => hrem'.absent (eq ▸ upperVertices_subset _ (mem_upperChain.mp hqU))
      have hqV : q ∈ vertexFinset st.tree.pts := mem_vertexFinset.mpr (mem_upperChain.mp hqOld)
      obtain ⟨_, hEqH⟩ := TRemoval.handleOf_eq st.hValid hrem' hqV hneP
      have hneB : st.tree.handleOf q ≠ b := fun eq => by
        have hm := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV))
        rw [eq] at hm
        exact hneP (congrArg Prod.snd (st.hValid.addr_unique hm hbpElem rfl))
      have hlv0 : st.tree.liveAt st.live q = true := st.hRootLive q hqV
      simp only [TNode.liveAt] at hlv0 ⊢
      rw [hEqH]; simpa [live', TNode.markAddr, hneB] using hlv0
    · exact hRlive' q (List.mem_filter.mpr ⟨hqU, by simp [hqOld]⟩)
  have hChain' : UpperChain t'.pts = UpperChain (S.erase p) := by
    rw [hrootLive'.chain_eq_livePts, hlivePtsEq]
  have hREq : newlyVisible st.tree.pts t'.pts = newlyVisible S (S.erase p) := by
    unfold newlyVisible; rw [hChainS, hChain']
  -- Peak bounds for engine & spliceRootReport
  set R := newlyVisible st.tree.pts t'.pts
  let repElems : List Elem := R.map (fun q => (t'.handleOf q, q))
  have hRlenLe : R.length ≤ weight := by
    have h1 : R.length ≤ (UpperChain t'.pts).length := List.length_filter_le ..
    rw [hChain', chain_length] at h1
    have hsub : vertexFinset (S.erase p) ⊆ S :=
      Finset.Subset.trans (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)) (Finset.erase_subset p S)
    have hS : S.card ≤ weight := by have := BlockRep.hist_le_weight ⟨st⟩; rwa [st.hH] at this
    exact h1.trans ((card_le_card hsub).trans hS)
  have hPeakMid : ownPeak M weight st.tree + baseRows2.keys.card + bigFrame.keys.card ≤ P_cap ∧
      tb1.size + repElems.length ≤ P_cap := by
    have htreeE := block_tree_elems_le_weight st
    have hrcC := block_rc_card_le_weight st
    have hbsC : baseRows2.keys.card = weight := by rw [hbRows2Keys, st.hBaseTable.card_eq, st.hBsLen]
    have hbigF : bigFrame.keys.card = 1 + st.rcRows.keys.card + frame.keys.card := by
      dsimp only [bigFrame]
      rw [rows_union_card hdisRF', keys_insert_card_of_notMem _ (fun m => hrootNotR (Finmap.mem_keys.mp m))]
      omega
    have hownP : ownPeak M weight st.tree ≤ (pkK M + pkL M) * weight := by
      unfold ownPeak
      have hm := Nat.mul_le_mul_left (pkL M) htreeE
      have : (pkK M + pkL M) * weight = pkK M * weight + pkL M * weight := by ring
      omega
    have htb1 : tb1.size = th'.keys.card + retRows.keys.card + baseRows3.keys.card + bigFrame.keys.card := by
      change tb1.heap.keys.card = _
      have d1 : (th' ∪ retRows ∪ baseRows3).Disjoint bigFrame :=
        rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT'Fbig, hdisRFbig⟩, hdisB3Fbig⟩
      have d2 : (th' ∪ retRows).Disjoint baseRows3 :=
        rows_disjoint_union_left.mpr ⟨hdisT'B3, hdisRB3⟩
      rw [hheapE1, rows_union_card d1, rows_union_card d2, rows_union_card hdisT'R]
    have hth'C : th'.keys.card ≤ 11 * (M.C + 1) * weight := by
      rw [htr'.card_eq]
      obtain ⟨hn, he⟩ := TNode.generated_entries st.hGen t' hvt' hfits'
      have hc := TNode.cache_space hvt'
      have he' : t'.elems.card ≤ weight := (card_le_card hrem'.subset).trans htreeE
      have hne : t'.nodes + t'.entries ≤ 11 * weight := by omega
      have hm1 := Nat.mul_le_mul_left M.C hne
      have hm2 : 11 * (M.C + 1) * weight = M.C * (11 * weight) + 11 * weight := by ring
      omega
    have hretC : retRows.keys.card = R.length := by
      rw [hretKeys, List.toFinset_card_of_nodup hretNd, ← packet10_length hretPkt]
    have hrepLen : repElems.length = R.length := List.length_map ..
    have hb3C : baseRows3.keys.card = weight := by rw [hdelta'.keys_eq, hbsC]
    have hpkKL : pkK M + pkL M ≤ 47 * M.C + 152 := by
      unfold pkK pkL pkAlpha pkBeta pkC0 pkC1 pkC3; omega
    have hmulKL := Nat.mul_le_mul_right weight hpkKL
    have hjdC : 47 * M.C + 160 ≤ jdConst M := by unfold jdConst unitWeight; omega
    have hjdC2 : 11 * (M.C + 1) + 4 ≤ jdConst M := by unfold jdConst unitWeight; omega
    have hjd100 : 100 ≤ jdConst M := by unfold jdConst unitWeight; omega
    have hmulJd1 := Nat.mul_le_mul_right weight hjdC
    have hmulJd2 := Nat.mul_le_mul_right weight hjdC2
    have hjdExp : jdConst M * (1 + weight) = jdConst M + jdConst M * weight := by ring
    have hlin1 : (47 * M.C + 160) * weight = (47 * M.C + 152) * weight + 8 * weight := by ring
    have hlin2 : (11 * (M.C + 1) + 4) * weight = 11 * (M.C + 1) * weight + 4 * weight := by ring
    exact ⟨by omega, by omega⟩
  have htb2Sz : tb2.size = tb1.size := by change tb2.heap.keys.card = tb1.heap.keys.card; rw [hheapE2]
  have hengRuns : (engine M).Runs s17.base tb2 (w1 + 20 + 1) P_cap :=
    (whileNeq_finish (hloop1.trans hloop2) (hmodeE2.trans hdoneE2.symm)).mono le_rfl (by dsimp only; omega)
  have v11 := bank4_runs hengRuns
  let s18 := tb2.extend s17.extra
  have hs18Sz : s18.size ≤ P_cap := by change tb2.size ≤ P_cap; omega
  have hs17Root : s17.reg (sRoot M) = .ptr root := by
    have h1 : s17.reg (sRoot M) = s10.reg (sRoot M) := by simp [s17, s16, s15, s14, s13, s12, s11, Store.put]
    have h2 : s10.reg (sRoot M) = .ptr root := by simp [s10, s9, s8, Store.put, hs7Root]
    exact h1.trans h2
  have hs17OldRc : s17.reg (sOldRc M) = .ptr oldRc := by
    have h1 : s17.reg (sOldRc M) = s10.reg (sOldRc M) := by simp [s17, s16, s15, s14, s13, s12, s11, Store.put]
    have h2 : s10.reg (sOldRc M) = .ptr oldRc := by simp [s10, s9, Store.put]
    exact h1.trans h2
  -- Prepare `spliceRootReportCode M`
  have v12 := (rCopy_runs s18 (sRoot M) (tA0 M)).mono le_rfl hs18Sz
  let s19 := s18.put (tA0 M) (.ptr root)
  have hs19 : s18.put (tA0 M) (s18.reg (sRoot M)) = s19 := by
    have hr : s18.reg (sRoot M) = .ptr root := by simpa [s18, sRoot] using hs17Root
    simp [s19, hr]
  rw [hs19] at v12
  have v13 := (rCopy_runs s19 (sOldRc M) (tA1 M)).mono le_rfl hs18Sz
  let s20 := s19.put (tA1 M) (.ptr oldRc)
  have hs20 : s19.put (tA1 M) (s19.reg (sOldRc M)) = s20 := by
    have hr : s19.reg (sOldRc M) = .ptr oldRc := by
      have : s19.reg (sOldRc M) = s18.reg (sOldRc M) := by simp [s19, Store.put]
      rw [this]; simpa [s18, sOldRc] using hs17OldRc
    simp [s20, hr]
  rw [hs20] at v13
  have v14 := (rCopy_runs s20 (tRet M) (tA2 M)).mono le_rfl hs18Sz
  let s21 := s20.put (tA2 M) (optPtr retAddrs.head?)
  have hs21 : s20.put (tA2 M) (s20.reg (tRet M)) = s21 := by
    simp [s21, s20, s19, s18, Store.put, hretE2, hretE1, tRet, tA0, tA1]
  rw [hs21] at v14
  -- Build inputs for `spliceRootReport_runs`
  let Ae : List (ℕ × Elem) := A.map (fun cp => (cp.1, (st.tree.handleOf cp.2, cp.2)))
  let Be : List (ℕ × Elem) := B.map (fun cp => (cp.1, (st.tree.handleOf cp.2, cp.2)))
  have hrcDllE : DLL (fun e n p => rootCellRow (d.base e.2) n p e.1) st.rcRows none st.rcHead
      (Ae ++ (oldRc, (b, p)) :: Be) := by
    have h1 := dll_map_snd (f := fun q => (st.tree.handleOf q, q))
      (mkB := fun e n p => rootCellRow (d.base e.2) n p e.1)
      (fun _ _ _ _ => rfl) st.hRcDll
    rw [hrcSplit, List.map_append, List.map_cons, ← hbEq] at h1
    exact h1
  obtain ⟨houtLen0, houtSp0⟩ := packet10_to_outSp (hretE1 ▸ hretPkt)
  have houtLen : retAddrs.length = repElems.length := by simpa [repElems] using houtLen0
  have houtSp : ∀ i (hi : i < retAddrs.length), ∃ row, retRows.lookup retAddrs[i] = some row ∧
      row 0 = .ptr (repElems[i]'(houtLen ▸ hi)).1 ∧ row 1 = optPtr retAddrs[i + 1]? := by
    intro i hi
    obtain ⟨row, lk, r0, r1⟩ := houtSp0 i hi
    refine ⟨row, lk, ?_, r1⟩
    simpa [repElems, nodeDir] using r0
  have hRnodup : R.Nodup := (upperChain_nodup' t'.pts).filter _
  have hrepNdB : (repElems.map Prod.fst).Nodup := by
    rw [List.map_map]
    refine hRnodup.map_on ?_
    intro q1 h1 q2 h2 eq
    dsimp only [Function.comp_apply] at eq
    have m1 := TNode.handleOf_mem (t := t') (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp h1).1))
    have m2 := TNode.handleOf_mem (t := t') (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp h2).1))
    exact congrArg Prod.snd (hvt'.addr_unique m1 m2 eq)
  have hrepBase : ∀ e ∈ repElems, ∃ row, baseRows3.lookup e.1 = some row ∧ row 2 = .ptr (d.base e.2) := by
    intro e he
    obtain ⟨q, hqR, rfl⟩ := List.mem_map.mp he
    have hqU' : q ∈ UpperChain t'.pts := (List.mem_filter.mp hqR).1
    have hqLive : live' (t'.handleOf q) = true := hRlive' q hqR
    have hqNeB : t'.handleOf q ≠ b := fun h => by simp [live', TNode.markAddr, h] at hqLive
    have hqElem : (t'.handleOf q, q) ∈ st.tree.elems :=
      hrem'.subset (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU')))
    have hqLv0 : st.live (t'.handleOf q) = true := by simpa [live', TNode.markAddr, hqNeB] using hqLive
    have hlk2 : baseRows2.lookup (t'.handleOf q) =
        st.baseRows.lookup (t'.handleOf q) := Finmap.lookup_insert_of_ne _ hqNeB
    have hlk0 := st.hBaseTable.2.2 (t'.handleOf q, q) (st.hTreeSubBs _ hqElem)
    rw [hlk0] at hlk2
    have hmem3 : t'.handleOf q ∈ baseRows3 :=
      Finmap.mem_keys.mp (hdelta'.keys_eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk2))
    obtain ⟨row3, hlk3⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hmem3)
    have hkeep := hdelta'.fields_keep (t'.handleOf q) _ row3 hlk2 hlk3
    refine ⟨row3, hlk3, ?_⟩
    rw [hkeep.2.2.1]; simp [baseRow, mkRow, hqLv0, optPtr]
  have hdisRTH : (st.rcRows.insert root hdrRow).Disjoint th' := fun k h1 h2 =>
    hdisT'Fbig k h2 (Finmap.mem_union.mpr (.inl h1))
  have hdisRB3' : (st.rcRows.insert root hdrRow).Disjoint baseRows3 := fun k h1 h2 =>
    hdisB3Fbig k h2 (Finmap.mem_union.mpr (.inl h1))
  have hdisRRet' : (st.rcRows.insert root hdrRow).Disjoint retRows := fun k h1 h2 =>
    hdisRFbig k h2 (Finmap.mem_union.mpr (.inl h1))
  have hdisT'F : th'.Disjoint frame := fun k h1 h2 =>
    hdisT'Fbig k h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisB3F : baseRows3.Disjoint frame := fun k h1 h2 =>
    hdisB3Fbig k h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisRetF : retRows.Disjoint frame := fun k h1 h2 =>
    hdisRFbig k h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisR_TF : (st.rcRows.insert root hdrRow).Disjoint (th' ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨hdisRTH, hdisRF'⟩
  have hdisB3_TF : baseRows3.Disjoint (th' ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨hdisT'B3.symm, hdisB3F⟩
  have hdisRet_TF : retRows.Disjoint (th' ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨hdisT'R.symm, hdisRetF⟩
  have hheapS21 : s21.base.heap = (st.rcRows.insert root hdrRow) ∪ baseRows3 ∪ retRows ∪ (th' ∪ frame) := by
    change tb2.heap = _
    rw [hheapE2, hheapE1]; apply Finmap.ext_lookup; intro k
    by_cases h1 : k ∈ st.rcRows.insert root hdrRow
    · have hnT : k ∉ th' := fun m => hdisRTH k h1 m
      have hnRet : k ∉ retRows := fun m => hdisRRet' k h1 m
      have hnB : k ∉ baseRows3 := fun m => hdisRB3' k h1 m
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, bigFrame, h1, hnT, hnRet, hnB]
    · by_cases h2 : k ∈ baseRows3
      · have hnT : k ∉ th' := fun m => hdisT'B3 k m h2
        have hnRet : k ∉ retRows := fun m => hdisRB3 k m h2
        simp [Finmap.lookup_union_left, Finmap.lookup_union_right, h1, h2, hnT, hnRet]
      · by_cases h3 : k ∈ retRows
        · have hnT : k ∉ th' := fun m => hdisT'R k m h3
          simp [Finmap.lookup_union_left, Finmap.lookup_union_right, h1, h2, h3, hnT]
        · by_cases h4 : k ∈ th'
          · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, h1, h2, h3, h4]
          · simp [Finmap.lookup_union_right, bigFrame, h1, h2, h3, h4]
  obtain ⟨tb3, rcRows', baseRows4, outRows', segList, hrunSp, hheapSp, hrootNotR',
      hdisR'B4, hdisR'O', hdisR'TF, hdisB4O', hdisB4TF, hdisO'TF,
      hsegMap, hrcDll', hb4Keys, hb4Out, hb4In, houtKeys', houtPkt, hA2Sp, _⟩ :=
    spliceRootReport_runs M hrcDllE hrootNotR (by simp [hdrRow, headerRow, mkRow])
      houtLen hretNd houtSp hrepNdB hrepBase
      hdisRB3' hdisRRet' hdisR_TF hdisRB3.symm hdisB3_TF hdisRet_TF
      hheapS21
      (by simp [s21, s20, s19, Store.put, tA0, tA1, tA2])
      (by simp [s21, s20, Store.put, tA1, tA2])
      (by simp [s21, Store.put, tA2])
      (by simp [s21, s20, s19, s18, Store.put, hnilE2, tA0, tA1, tA2])
  have hs21Cap : s21.base.size + repElems.length ≤ P_cap := by
    have h1 : s21.base.size = tb1.size := htb2Sz
    omega
  have v15 := (bank4_runs hrunSp).mono le_rfl hs21Cap
  let s22 := tb3.extend s21.extra
  have hs22Sz : s22.size ≤ P_cap := by
    have h1 : tb3.size ≤ s21.base.size + repElems.length := by
      obtain ⟨_, _, tr⟩ := hrunSp
      have hEnd : ∀ {M' : PointerMachine} {a b : M'.State} {k p_ : ℕ},
          Trace M' a b k p_ → b.heap.keys.card ≤ p_ := by
        intro M' a b k p_ tr
        induction tr with
        | refl _ => exact le_rfl
        | step _ _ ih => exact ih.trans (le_max_right ..)
        | weaken _ _ hp ih => exact ih.trans hp
      exact hEnd tr
    change tb3.size ≤ P_cap; omega
  -- 3 epilogue instructions: set `topPub 0`, `topPub 1`, `topPub 9`
  have v16 := (rCopy_runs s22 (tA2 M) (topPub M 0)).mono le_rfl hs22Sz
  let s23 := s22.put (topPub M 0) (optPtr retAddrs.head?)
  have hs23 : s22.put (topPub M 0) (s22.reg (tA2 M)) = s23 := by
    simp [s23, s22, Store.put, hA2Sp, tA2]
  rw [hs23] at v16
  have v17 := (rConst_runs s23 1 (topPub M 1)).mono le_rfl hs22Sz
  let s24 := s23.put (topPub M 1) (.scalar 1)
  have v18 := (rCopy_runs s24 (sRoot M) (topPub M 9)).mono le_rfl hs22Sz
  let s25 := s24.put (topPub M 9) (.ptr root)
  have hs25 : s24.put (topPub M 9) (s24.reg (sRoot M)) = s25 := by
    have hr : s24.reg (sRoot M) = .ptr root := by
      have h1 : s24.reg (sRoot M) = s22.reg (sRoot M) := by simp [s24, s23, Store.put]
      have h2 : s22.reg (sRoot M) = s21.reg (sRoot M) := by simp [s22, sRoot]
      have h3 : s21.reg (sRoot M) = s18.reg (sRoot M) := by simp [s21, s20, s19, Store.put]
      have h4 : s18.reg (sRoot M) = s17.reg (sRoot M) := by simp [s18, sRoot]
      exact h1.trans (h2.trans (h3.trans (h4.trans hs17Root)))
    simp [s25, hr]
  rw [hs25] at v18
  -- Build new `BlockState`!
  let rcHead' := (Ae ++ segList ++ Be).head?.map Prod.fst
  let hdrRow' := headerRow rcHead' st.treeRoot st.blHead st.blTail
  have hhdrUpd : Function.update hdrRow 0 (optPtr rcHead') = hdrRow' := by
    funext k; fin_cases k <;> simp [hdrRow, hdrRow', headerRow, mkRow]
  let rcCells' : List (ℕ × Point) := (Ae ++ segList ++ Be).map (fun x => (x.1, x.2.2))
  have hrcMatch' : rcCells'.map Prod.snd = UpperChain (S.erase p) := by
    have hsp0 : UpperChain st.tree.pts = A.map Prod.snd ++ p :: B.map Prod.snd := by
      rw [hChainS, ← st.hRcMatch, hrcSplit, List.map_append, List.map_cons]
    have hsp1 := hrem'.splice hsp0
    rw [← hChain', hsp1]
    simp only [rcCells', List.map_map, List.map_append, Ae, Be, Function.comp_def, List.append_assoc]
    have hseg : segList.map (fun x => x.2.2) = R := by
      have h1 : segList.map (fun x => x.2.2) = (segList.map Prod.snd).map Prod.snd := by
        rw [List.map_map]; rfl
      rw [h1, hsegMap]; simp [repElems, List.map_map, Function.comp_def]
    rw [hseg]
  have hrcDllFinal : DLL (fun q n p => rootCellRow (d.base q) n p (t'.handleOf q))
      rcRows' none rcHead' rcCells' := by
    have h1 := dll_map_snd (f := Prod.snd)
      (mkB := fun q n p => rootCellRow (d.base q) n p (t'.handleOf q)) ?_ hrcDll'
    · exact h1
    · intro ax hax n pr
      simp only [List.mem_append] at hax
      rcases hax with (hA | hSeg) | hB
      · obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hA
        have hcpU : cp.2 ∈ UpperChain st.tree.pts := by
          rw [hChainS, ← st.hRcMatch, hrcSplit, List.map_append, List.map_cons]
          exact List.mem_append_left _ (List.mem_map_of_mem hcp)
        have hneP : cp.2 ≠ p := by
          have hnd : (UpperChain st.tree.pts).Nodup := upperChain_nodup' _
          rw [hChainS, ← st.hRcMatch, hrcSplit, List.map_append, List.map_cons] at hnd
          intro eq; subst eq
          exact (List.nodup_append.mp hnd).2.2 cp.2 (List.mem_map_of_mem hcp) cp.2 (.head _) rfl
        have hEq := (TRemoval.handleOf_eq st.hValid hrem' (mem_vertexFinset.mpr (mem_upperChain.mp hcpU)) hneP).2
        simp [hEq]
      · have hmem : ax.2 ∈ repElems := hsegMap ▸ List.mem_map_of_mem hSeg
        obtain ⟨q, _, hqEq⟩ := List.mem_map.mp hmem
        rw [← hqEq]
      · obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hB
        have hcpU : cp.2 ∈ UpperChain st.tree.pts := by
          rw [hChainS, ← st.hRcMatch, hrcSplit, List.map_append, List.map_cons]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hcp))
        have hneP : cp.2 ≠ p := by
          have hnd : (UpperChain st.tree.pts).Nodup := upperChain_nodup' _
          rw [hChainS, ← st.hRcMatch, hrcSplit, List.map_append, List.map_cons] at hnd
          intro eq
          have hm : p ∈ B.map Prod.snd := eq ▸ List.mem_map_of_mem hcp
          exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hm
        have hEq := (TRemoval.handleOf_eq st.hValid hrem' (mem_vertexFinset.mpr (mem_upperChain.mp hcpU)) hneP).2
        simp [hEq]
  have hdisT'R' : th'.Disjoint rcRows' := fun k h1 h2 =>
    hdisR'TF k (Finmap.mem_insert.mpr (.inr h2)) (Finmap.mem_union.mpr (.inl h1))
  have hdisT'B4 : th'.Disjoint baseRows4 := fun k h1 h2 =>
    hdisB4TF k h2 (Finmap.mem_union.mpr (.inl h1))
  have hdisB4R' : baseRows4.Disjoint rcRows' := fun k h1 h2 =>
    hdisR'B4 k (Finmap.mem_insert.mpr (.inr h2)) h1
  have hrootNotOwn' : root ∉ (rcRows' ∪ baseRows4 ∪ th') := fun m => by
    rcases Finmap.mem_union.mp m with m1 | mT
    · rcases Finmap.mem_union.mp m1 with mR | mB
      · exact hrootNotR' mR
      · exact hdisR'B4 root (Finmap.mem_insert.mpr (.inl rfl)) mB
    · exact hdisR'TF root (Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_union.mpr (.inl mT))
  let owned' := (rcRows' ∪ baseRows4 ∪ th').insert root hdrRow'
  have hdisOwn'F : owned'.Disjoint frame := fun k h1 h2 => by
    rcases Finmap.mem_insert.mp h1 with hk | h1'
    · exact hdisR'TF k (hk ▸ Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_union.mpr (.inr h2))
    · rcases Finmap.mem_union.mp h1' with m1 | mT
      · rcases Finmap.mem_union.mp m1 with mR | mB
        · exact hdisR'TF k (Finmap.mem_insert.mpr (.inr mR)) (Finmap.mem_union.mpr (.inr h2))
        · exact hdisB4TF k mB (Finmap.mem_union.mpr (.inr h2))
      · exact hdisT'F k mT h2
  have hdisO'F : outRows'.Disjoint frame := fun k h1 h2 =>
    hdisO'TF k h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisOwn'O' : owned'.Disjoint outRows' := fun k h1 h2 => by
    rcases Finmap.mem_insert.mp h1 with hk | h1'
    · exact hdisR'O' k (hk ▸ Finmap.mem_insert.mpr (.inl rfl)) h2
    · rcases Finmap.mem_union.mp h1' with m1 | mT
      · rcases Finmap.mem_union.mp m1 with mR | mB
        · exact hdisR'O' k (Finmap.mem_insert.mpr (.inr mR)) h2
        · exact hdisB4O' k mB h2
      · exact hdisO'TF k h2 (Finmap.mem_union.mpr (.inl mT))
  have hheapFinal : s25.heap = owned' ∪ outRows' ∪ frame := by
    change tb3.heap = _
    rw [hheapSp, hhdrUpd]; apply Finmap.ext_lookup; intro k
    by_cases hk : k = root
    · subst hk
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · by_cases hR : k ∈ rcRows'
      · have hR1 : k ∈ rcRows'.insert root hdrRow' := Finmap.mem_insert.mpr (.inr hR)
        have hO1 : k ∈ owned' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hR)))))
        simp [owned', Finmap.lookup_union_left, Finmap.lookup_insert_of_ne _ hk, hR, hR1, hO1]
      · have hnR1 : k ∉ rcRows'.insert root hdrRow' := fun m => (Finmap.mem_insert.mp m).elim hk hR
        by_cases hB : k ∈ baseRows4
        · have hO1 : k ∈ owned' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hB)))))
          simp [owned', Finmap.lookup_union_left, Finmap.lookup_union_right, Finmap.lookup_insert_of_ne _ hk, hR, hnR1, hB, hO1]
        · by_cases hT : k ∈ th'
          · have hnO : k ∉ outRows' := fun m => hdisO'TF k m (Finmap.mem_union.mpr (.inl hT))
            have hO1 : k ∈ owned' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hT)))
            simp [owned', Finmap.lookup_union_left, Finmap.lookup_union_right, Finmap.lookup_insert_of_ne _ hk, hR, hnR1, hB, hT, hnO, hO1]
          · have hnOwn : k ∉ owned' := fun m =>
              (Finmap.mem_insert.mp m).elim hk fun m1 =>
                (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hR hB) hT
            by_cases hO : k ∈ outRows'
            · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hnR1, hB, hO, hnOwn]
            · simp [Finmap.lookup_union_right, hnR1, hB, hT, hO, hnOwn]
  have hBaseTable' := deleteVisible_baseTable st hp hpVis hbpElem hbpBs hChainS hbEq hrcSplit
    hvt' hrem' htr' hsb' hdelta' hChain' rfl hbRows2Keys hsegMap hb4Keys hb4Out hb4In rfl hrcMatch'
  have hBaseDisj' : ∀ q ∈ S.erase p, d.base q ∉ owned'.keys := fun q hq hm => by
    have hqH : q ∈ H := st.hH.symm ▸ Finset.erase_subset p S hq
    obtain ⟨_, lk, _, _⟩ := hdir.1 q hqH
    exact hdisOwn'F (d.base q) (Finmap.mem_keys.mp hm) (Finmap.mem_of_lookup_eq_some lk)
  let phi' := t'.mergerPhi + unitWeight M * (t'.totalCredit live').toNat
  have hst' : BlockRep M d root handle (S.erase p) (S.erase p) weight phi' owned' := ⟨{
    form := st.form, tree := t', live := live', treeRoot := st.treeRoot,
    headOpt := headOpt', topIn := topIn', leafMap := leafMap', treeHeap := th',
    bs := st.bs, blHead := st.blHead, blTail := st.blTail, baseRows := baseRows4,
    rcHead := rcHead', rcCells := rcCells', rcRows := rcRows',
    hH := rfl, hGen := st.hGen, hValid := hvt', hClean := hclean', hFits := hfits',
    hRootLive := hrootLive', hLivePts := hlivePtsEq,
    hBsLen := st.hBsLen, hBsNe := st.hBsNe, hBlHead := st.hBlHead, hBlTail := st.hBlTail,
    hTreeSubBs := fun e he => st.hTreeSubBs e (hrem'.subset he),
    hBsLiveMatch := fun e he => by rw [hliveElemsEq]; exact hbsMatch' e he,
    hHandleSpec := fun q hq => by rw [hliveElemsEq]; exact hhSpec' q hq,
    hLiveInjPt := fun e1 h1 e2 h2 eq => by rw [hliveElemsEq] at h1 h2; exact hlinj' e1 h1 e2 h2 eq,
    hBaseDisj := hBaseDisj',
    hBaseInj := st.hBaseInj.mono (Finset.coe_subset.mpr (Finset.erase_subset p S)),
    hTreeRep := htr', hRcMatch := hrcMatch', hRcDll := hrcDllFinal,
    hBaseTable := hBaseTable',
    hDisTB := hdisT'B4, hDisTR := hdisT'R', hDisBR := hdisB4R',
    hRootNotIn := hrootNotOwn', hOwnedEq := rfl, hPhi := rfl
  }⟩
  -- Compose the visible-branch execution with uniform peak `P_cap`!
  have hVisBody : (deleteVisibleCode M).Runs s7 s25 (w1 + 30 * repElems.length + 100) P_cap :=
    (seqList_cons_le (sNil M) v1 (seqList_cons_le (sNil M) v2 (seqList_cons_le (sNil M) v3
    (seqList_cons_le (sNil M) v4 (seqList_cons_le (sNil M) v5 (seqList_cons_le (sNil M) v6
    (seqList_cons_le (sNil M) v7 (seqList_cons_le (sNil M) v8 (seqList_cons_le (sNil M) v9
    (seqList_cons_le (sNil M) v10 (seqList_cons_le (sNil M) v11 (seqList_cons_le (sNil M) v12
    (seqList_cons_le (sNil M) v13 (seqList_cons_le (sNil M) v14 (seqList_cons_le (sNil M) v15
    (seqList_cons_le (sNil M) v16 (seqList_pair_le (sNil M) v17 v18))))))))))))))))).mono (by omega) le_rfl
  have hWorkPhi : (w1 + 30 * repElems.length + 100) + 15 + phi' ≤
      phi + jdConst M * (1 + (JoinDelete.newlyVisible S (S.erase p)).length) := by
    have hrepLen : repElems.length = (JoinDelete.newlyVisible S (S.erase p)).length := by
      rw [List.length_map, hREq]
    have hmark : st.tree.totalCredit live' ≤ st.tree.totalCredit st.live + 4 :=
      TNode.mark_totalCredit_bound st.live st.hValid (mem_filter.mp hbpLive).2
    have hnn0 := TNode.totalCredit_nonneg st.live st.tree
    have hnn1 := TNode.totalCredit_nonneg live' st.tree
    have htoNat : (st.tree.totalCredit live').toNat ≤ (st.tree.totalCredit st.live).toNat + 4 := by omega
    have hphiMark : treePhi M live' st.tree ≤ phi + 4 * unitWeight M := by
      conv_rhs => rw [st.hPhi]
      unfold treePhi
      have hm := Nat.mul_le_mul_left (unitWeight M) htoNat
      have : unitWeight M * ((st.tree.totalCredit st.live).toNat + 4) =
          unitWeight M * (st.tree.totalCredit st.live).toNat + 4 * unitWeight M := by ring
      omega
    have hphi1' : w1 + phi' ≤ treePhi M live' st.tree := by
      change w1 + treePhi M live' t' ≤ _
      exact le_trans (Nat.le_add_right _ _) hphi1
    have hjd : 4 * unitWeight M + 150 + 30 * (JoinDelete.newlyVisible S (S.erase p)).length ≤
        jdConst M * (1 + (JoinDelete.newlyVisible S (S.erase p)).length) := by
      have h1 : 4 * unitWeight M + 150 ≤ jdConst M := by unfold jdConst unitWeight; omega
      have h2 : 30 ≤ jdConst M := by unfold jdConst unitWeight; omega
      have hm := Nat.mul_le_mul_right (JoinDelete.newlyVisible S (S.erase p)).length h2
      have hmul : jdConst M * (1 + (JoinDelete.newlyVisible S (S.erase p)).length) =
          jdConst M + jdConst M * (JoinDelete.newlyVisible S (S.erase p)).length := by ring
      omega
    rw [hrepLen]
    exact Nat.le_trans (show w1 + 30 * (JoinDelete.newlyVisible S (S.erase p)).length + 100 + 15 + phi' ≤
        (w1 + phi') + 150 + 30 * (JoinDelete.newlyVisible S (S.erase p)).length by omega)
      (by omega)
  have houtPktHeap : Packet10 d s25.heap (s25.reg ⟨0, by have := ten_le_topRegs M; omega⟩)
      (JoinDelete.newlyVisible S (S.erase p)) retAddrs := by
    have hr0Out : s25.reg ⟨0, by have := ten_le_topRegs M; omega⟩ = optPtr retAddrs.head? := by
      change s25.reg (topPub M 0) = _; simp [s25, s24, s23, Store.put]
    have hmapSnd : repElems.map Prod.snd = JoinDelete.newlyVisible S (S.erase p) := by
      rw [← hREq]; simp [repElems, List.map_map, Function.comp_def]
    rw [hr0Out, ← hmapSnd]
    refine packet10_mono_rows houtPkt fun a ha => ?_
    have haO : a ∈ outRows' := Finmap.mem_keys.mp (houtKeys' ▸ hretKeys ▸ List.mem_toFinset.mpr ha)
    have hnOwn : a ∉ owned' := fun m => hdisOwn'O' a m haO
    rw [hheapFinal, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haO)),
      Finmap.lookup_union_right hnOwn]
  exact ⟨s25, owned', outRows', phi', _, retAddrs,
    hVisBody, hheapFinal,
    hdisOwn'F, hdisO'F, hdisOwn'O',
    houtKeys'.trans hretKeys, hretNd,
    by change s25.reg (topPub M 9) = _; simp [s25, Store.put],
    hst',
    by change s25.reg (topPub M 1) = _; simp [s25, s24, Store.put],
    houtPktHeap, hWorkPhi⟩


/-- Full specification of `deleteCode M`, matching `PhysJoinDelete.delete_runs` verbatim. -/
theorem delete_runs (M : PhysMerger) (d : Directory) (root : ℕ) (handle : Point → ℕ)
    (H S : Finset Point) (weight phi : ℕ)
    (p : Point) (s : Store (TopRegs M) 10) (owned frame : Rows 10)
    (hrep : BlockRep M d root handle H S weight phi owned)
    (hp : p ∈ S)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hdir : DirStored10 d frame H)
    (hr9 : s.reg ⟨9, by have := ten_le_topRegs M; omega⟩ = .ptr root)
    (hr0 : s.reg ⟨0, by have := ten_le_topRegs M; omega⟩ = .ptr (handle p)) :
    let report := JoinDelete.newlyVisible S (S.erase p)
    ∃ t owned' outRows H' phi' work outAddrs,
      (deleteCode M).Runs s t work (jdConst M * (1 + weight) + frame.keys.card) ∧
      t.heap = owned' ∪ outRows ∪ frame ∧
      owned'.Disjoint frame ∧ outRows.Disjoint frame ∧ owned'.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg ⟨9, by have := ten_le_topRegs M; omega⟩ = .ptr root ∧
      H' ⊆ H ∧
      BlockRep M d root handle H' (S.erase p) weight phi' owned' ∧
      (p ∉ UpperChain S → t.reg ⟨1, by have := ten_le_topRegs M; omega⟩ = .scalar 0 ∧
        outAddrs = [] ∧ t.reg ⟨0, by have := ten_le_topRegs M; omega⟩ = .nil) ∧
      (p ∈ UpperChain S → t.reg ⟨1, by have := ten_le_topRegs M; omega⟩ = .scalar 1 ∧
        Packet10 d t.heap (t.reg ⟨0, by have := ten_le_topRegs M; omega⟩) report outAddrs) ∧
      work + phi' ≤ phi + jdConst M * (1 + report.length) := by
  obtain ⟨st⟩ := hrep
  set b := handle p
  set live' := TNode.markAddr st.live b
  set hdrRow := headerRow st.rcHead st.treeRoot st.blHead st.blTail
  set rootVis := fun x => decide (∃ q ∈ UpperChain S, st.tree.handleOf q = x)
  set rcMap := fun x => (st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == x)).map Prod.fst
  set P_cap := jdConst M * (1 + weight) + frame.keys.card
  have hr9' : s.reg (topPub M 9) = .ptr root := by simpa [topPub_eq_fin] using hr9
  have hr0' : s.reg (topPub M 0) = .ptr b := by simpa [topPub_eq_fin] using hr0
  have hbpLive : (b, p) ∈ st.tree.liveElems st.live := st.hHandleSpec p hp
  have hbpElem : (b, p) ∈ st.tree.elems := (mem_filter.mp hbpLive).1
  have hbpBs : (b, p) ∈ st.bs := st.hTreeSubBs _ hbpElem
  have hliveB : st.live b = true := (mem_filter.mp hbpLive).2
  set bRow0 := baseRow p (some (d.base p)) true (rootVis b) (rcMap b)
    ((st.leafMap b).map Prod.fst) ((st.leafMap b).map Prod.snd) (st.topIn b) (nextInList st.bs b)
  have hbRow0Lk : st.baseRows.lookup b = some bRow0 := by
    have h := st.hBaseTable.2.2 (b, p) hbpBs
    simpa [hliveB, rootVis, rcMap, bRow0] using h
  have hbInB : b ∈ st.baseRows := Finmap.mem_of_lookup_eq_some hbRow0Lk
  have hbNotT : b ∉ st.treeHeap := fun m => st.hDisTB b m hbInB
  have hownedDecomp : owned = (st.rcRows.insert root hdrRow) ∪ st.baseRows ∪ st.treeHeap := by
    conv_lhs => rw [st.hOwnedEq]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = root
    · subst hk; simp [hdrRow]
    · simp only [Finmap.lookup_insert_of_ne _ hk]
      by_cases h1 : k ∈ st.rcRows
      · simp [Finmap.lookup_union_left, h1, hk]
      · by_cases h2 : k ∈ st.baseRows
        · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, hk]
        · simp [Finmap.lookup_union_right, h1, h2, hk]
  have hrootNotR : root ∉ st.rcRows := fun m => st.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl m))))
  have hrootNotB : root ∉ st.baseRows := fun m => st.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr m))))
  have hrootNotT : root ∉ st.treeHeap := fun m => st.hRootNotIn (Finmap.mem_union.mpr (.inr m))
  have hdisRT' : (st.rcRows.insert root hdrRow).Disjoint st.treeHeap := fun k h1 h2 => by
    rcases Finmap.mem_insert.mp h1 with rfl | h1'
    · exact hrootNotT h2
    · exact st.hDisTR k h2 h1'
  have hdisRB' : (st.rcRows.insert root hdrRow).Disjoint st.baseRows := fun k h1 h2 => by
    rcases Finmap.mem_insert.mp h1 with rfl | h1'
    · exact hrootNotB h2
    · exact st.hDisBR k h2 h1'
  have hdisRF' : (st.rcRows.insert root hdrRow).Disjoint frame := fun k h1 h2 =>
    hdisOF k (by rw [hownedDecomp]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisBF : st.baseRows.Disjoint frame := fun k h1 h2 =>
    hdisOF k (by rw [hownedDecomp]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2
  have hdisTF : st.treeHeap.Disjoint frame := fun k h1 h2 =>
    hdisOF k (by rw [hownedDecomp]; exact Finmap.mem_union.mpr (.inr h1)) h2
  have hsSizeLe : s.size ≤ P_cap := by
    have hlive := BlockRep.live_space ⟨st⟩
    change s.heap.keys.card ≤ _
    rw [hheap, rows_union_card hdisOF]; omega
  -- Common 7-step preamble: mark `baseRows[b]` dead & read `rootVisFlag` into `tA4`
  have p1 := (rClear_runs s (sNil M)).mono le_rfl hsSizeLe
  let s1 := s.put (sNil M) .nil
  have hs1Sz : s1.size ≤ P_cap := hsSizeLe
  have p2 := (rCopy_runs s1 (topPub M 9) (sRoot M)).mono le_rfl hs1Sz
  let s2 := s1.put (sRoot M) (.ptr root)
  have hs2 : s1.put (sRoot M) (s1.reg (topPub M 9)) = s2 := by
    simp [s2, s1, Store.put, hr9']
  rw [hs2] at p2
  have hs2Sz : s2.size ≤ P_cap := hsSizeLe
  have p3 := (rCopy_runs s2 (topPub M 0) (sBase M)).mono le_rfl hs2Sz
  let s3 := s2.put (sBase M) (.ptr b)
  have hs3 : s2.put (sBase M) (s2.reg (topPub M 0)) = s3 := by
    simp [s3, s2, s1, Store.put, hr0']
  rw [hs3] at p3
  have hs3Sz : s3.size ≤ P_cap := hsSizeLe
  have p4 := (rConst_runs s3 1 (tA9 M)).mono le_rfl hs3Sz
  let s4 := s3.put (tA9 M) (.scalar 1)
  have hs4Sz : s4.size ≤ P_cap := hsSizeLe
  have hlkB_s : s.heap.lookup b = some bRow0 := by
    rw [hheap, Finmap.lookup_union_left (by rw [hownedDecomp]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hbInB)))),
      hownedDecomp, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)),
      Finmap.lookup_union_right (fun m => hdisRB' b m hbInB)]
    exact hbRow0Lk
  have p5 := (rWrite_runs s4 (sBase M) 2 (sNil M) (by simp [s4, s3, Store.put]) hlkB_s).mono le_rfl hs4Sz
  let bRow1 := Function.update bRow0 2 .nil
  let s5 : Store (TopRegs M) 10 := ⟨s4.reg, s.heap.insert b bRow1⟩
  have hs5 : (⟨s4.reg, s4.heap.insert b (Function.update bRow0 2 (s4.reg (sNil M)))⟩ : Store (TopRegs M) 10) = s5 := by
    simp [s5, bRow1, s4, s3, s2, s1, Store.put]
  rw [hs5] at p5
  have hs5Sz : s5.size ≤ P_cap := by
    have hEq : s5.size = s.size := by
      change (s.heap.insert b bRow1).keys.card = s.heap.keys.card
      rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkB_s))]
    omega
  have p6 := (rWrite_runs s5 (sBase M) 3 (tA9 M) (by simp [s5, s4, s3, Store.put]) (Finmap.lookup_insert _)).mono le_rfl hs5Sz
  let bRow2 := baseRow p none false (rootVis b) (rcMap b)
    ((st.leafMap b).map Prod.fst) ((st.leafMap b).map Prod.snd) (st.topIn b) (nextInList st.bs b)
  let baseRows1 := st.baseRows.insert b bRow2
  have hbRow2Eq : Function.update bRow1 3 (s5.reg (tA9 M)) = bRow2 := by
    have hr : s5.reg (tA9 M) = .scalar 1 := by simp [s5, s4, Store.put]
    rw [hr]; exact baseRow_upd23 ..
  have hs5HeapIns : s5.heap.insert b (Function.update bRow1 3 (s5.reg (tA9 M))) =
      ((st.rcRows.insert root hdrRow) ∪ baseRows1 ∪ st.treeHeap) ∪ frame := by
    rw [hbRow2Eq]; dsimp only [s5]; rw [rows_insert_insert, hheap]
    conv_lhs => rw [hownedDecomp]
    apply Finmap.ext_lookup; intro k
    by_cases hk : k = b
    · subst hk
      have hnbR : b ∉ st.rcRows.insert root hdrRow := fun m => hdisRB' b m hbInB
      rw [Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_right hnbR, Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hk]
      by_cases h1 : k ∈ st.rcRows.insert root hdrRow
      · simp [Finmap.lookup_union_left, h1]
      · by_cases h2 : k ∈ st.baseRows
        · have h2' : k ∈ baseRows1 := Finmap.mem_insert.mpr (.inr h2)
          simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, h2',
            baseRows1, Finmap.lookup_insert_of_ne _ hk]
        · have h2' : k ∉ baseRows1 := fun m => (Finmap.mem_insert.mp m).elim hk h2
          have h12 : k ∉ (st.rcRows.insert root hdrRow) ∪ st.baseRows := fun m => (Finmap.mem_union.mp m).elim h1 h2
          have h12' : k ∉ (st.rcRows.insert root hdrRow) ∪ baseRows1 := fun m => (Finmap.mem_union.mp m).elim h1 h2'
          by_cases h3 : k ∈ st.treeHeap
          · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, h12, h12', h3]
          · simp [Finmap.lookup_union_right, h12, h12', h3]
  let s6 : Store (TopRegs M) 10 := ⟨s4.reg, ((st.rcRows.insert root hdrRow) ∪ baseRows1 ∪ st.treeHeap) ∪ frame⟩
  have hs6 : (⟨s5.reg, s5.heap.insert b (Function.update bRow1 3 (s5.reg (tA9 M)))⟩ : Store (TopRegs M) 10) = s6 := by
    simp [s6, hs5HeapIns, s5]
  rw [hs6] at p6
  have hbRows1Keys : baseRows1.keys = st.baseRows.keys := by
    rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
  have hs6Sz : s6.size ≤ P_cap := by
    have hEq : s6.size = s.size := by
      change (((st.rcRows.insert root hdrRow) ∪ baseRows1 ∪ st.treeHeap) ∪ frame).keys.card = s.heap.keys.card
      rw [← hs5HeapIns]; dsimp only [s5]; rw [rows_insert_insert, keys_insert_eq,
        Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkB_s))]
    omega
  have hlkB_s6 : s6.heap.lookup b = some bRow2 := by
    have hnbR : b ∉ st.rcRows.insert root hdrRow := fun m => hdisRB' b m hbInB
    dsimp only [s6]
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_right hnbR, Finmap.lookup_insert]
  have p7 := (rRead_runs s6 (sBase M) 4 (tA4 M) (by simp [s6, s4, s3, Store.put]) hlkB_s6).mono le_rfl hs6Sz
  let s7 := s6.put (tA4 M) (if rootVis b then .scalar 1 else .nil)
  have hs7 : s6.put (tA4 M) (bRow2 4) = s7 := by simp [s7, bRow2, baseRow, mkRow]
  rw [hs7] at p7
  have hs7Sz : s7.size ≤ P_cap := hs6Sz
  -- Live-element & base-table facts for `live'`
  obtain ⟨hle', hlp', hbsMatch', hhSpec', hlinj'⟩ := block_liveElems_mark st hp
  have hChainS : UpperChain st.tree.pts = UpperChain S := by
    rw [st.hRootLive.chain_eq_livePts, st.hLivePts]
  have hrootVisIff : rootVis b = true ↔ p ∈ UpperChain S := by
    simp only [rootVis, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hqU, hqh⟩
      have hqPts : q ∈ st.tree.pts := upperVertices_subset _ (mem_upperChain.mp (hChainS.symm ▸ hqU))
      have hm := TNode.handleOf_mem hqPts
      rw [hqh] at hm
      have hqp : q = p := congrArg Prod.snd (st.hValid.addr_unique hm hbpElem rfl)
      exact hqp ▸ hqU
    · intro hpU
      have hpV : p ∈ vertexFinset st.tree.pts := mem_vertexFinset.mpr (mem_upperChain.mp (hChainS.symm ▸ hpU))
      exact ⟨p, hpU, (st.hValid.handleOf_eq hpV hbpElem).symm⟩
  -- Disjointness helpers for `baseRows1`
  have hdisTB1 : st.treeHeap.Disjoint baseRows1 := fun k h1 h2 =>
    st.hDisTB k h1 (Finmap.mem_keys.mp (hbRows1Keys ▸ Finmap.mem_keys.mpr h2))
  have hdisB1R : baseRows1.Disjoint st.rcRows := fun k h1 h2 =>
    st.hDisBR k (Finmap.mem_keys.mp (hbRows1Keys ▸ Finmap.mem_keys.mpr h1)) h2
  -- Split on whether `p ∈ UpperChain S`
  by_cases hpVis : p ∈ UpperChain S
  · -- ==================== VISIBLE BRANCH (`p ∈ UpperChain S`) ====================
    have hrvT : rootVis b = true := hrootVisIff.mpr hpVis
    have hne4 : s7.reg (tA4 M) ≠ s7.reg (sNil M) := by
      simp [s7, s6, s4, s3, s2, s1, Store.put, hrvT]
    obtain ⟨t, owned', outRows', phi', wVis, outAddrs, hVisBody, hheapFinal,
        hdisOwn'F, hdisO'F, hdisOwn'O', houtKeys, houtNd, hr9Out, hst', hr1Out, houtPkt, hWorkPhi⟩ :=
      deleteVisible_runs M st hp hpVis hdisOF hdir
        (s7 := s7) rfl
        (by simp [s7, s6, s4, s3, s2, Store.put])
        (by simp [s7, s6, s4, s3, Store.put, b])
        (by simp [s7, s6, s4, s3, s2, s1, Store.put])
        hs7Sz
    have hIfRuns := (ifEq_false (P := seqList (sNil M) [rClear (topPub M 0), rConst 0 (topPub M 1)]) hne4 hVisBody).mono le_rfl (max_le hs7Sz le_rfl)
    have hFull :=
      seqList_cons_le (sNil M) p1 (seqList_cons_le (sNil M) p2 (seqList_cons_le (sNil M) p3
      (seqList_cons_le (sNil M) p4 (seqList_cons_le (sNil M) p5 (seqList_cons_le (sNil M) p6
      (seqList_pair_le (sNil M) p7 hIfRuns))))))
    exact ⟨t, owned', outRows', S.erase p, phi', _, outAddrs,
      hFull, hheapFinal, hdisOwn'F, hdisO'F, hdisOwn'O', houtKeys, houtNd,
      hr9Out, st.hH ▸ Finset.erase_subset p S, hst',
      fun hnot => (hnot hpVis).elim, fun _ => ⟨hr1Out, houtPkt⟩,
      by omega⟩
  · -- ==================== HIDDEN BRANCH (`p ∉ UpperChain S`) ====================
    have hrvF : rootVis b = false := Bool.eq_false_iff.mpr (fun h => hpVis (hrootVisIff.mp h))
    have heq4 : s7.reg (tA4 M) = s7.reg (sNil M) := by
      simp [s7, s6, s4, s3, s2, s1, Store.put, hrvF]
    have h1 := (rClear_runs s7 (topPub M 0)).mono le_rfl hs7Sz
    let s8 := s7.put (topPub M 0) .nil
    have h2 := (rConst_runs s8 0 (topPub M 1)).mono le_rfl hs7Sz
    let s9 := s8.put (topPub M 1) (.scalar 0)
    have hIfRuns := (ifEq_true (Q := deleteVisibleCode M) heq4 (seqList_pair_le (sNil M) h1 h2)).mono le_rfl (max_le hs7Sz le_rfl)
    have hFull :=
      seqList_cons_le (sNil M) p1 (seqList_cons_le (sNil M) p2 (seqList_cons_le (sNil M) p3
      (seqList_cons_le (sNil M) p4 (seqList_cons_le (sNil M) p5 (seqList_cons_le (sNil M) p6
      (seqList_pair_le (sNil M) p7 hIfRuns))))))
    have hChainErase : UpperChain (S.erase p) = UpperChain S := upperChain_erase_of_notMem hp hpVis
    have hrootLive' : st.tree.RootLive live' := by
      intro q hqV
      have hqU : q ∈ UpperChain st.tree.pts := mem_upperChain.mpr (mem_vertexFinset.mp hqV)
      have hqUS : q ∈ UpperChain S := hChainS ▸ hqU
      have hneP : q ≠ p := fun eq => hpVis (eq ▸ hqUS)
      have hneB : st.tree.handleOf q ≠ b := fun eq => by
        have hm := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV))
        rw [eq] at hm
        exact hneP (congrArg Prod.snd (st.hValid.addr_unique hm hbpElem rfl))
      have hlv0 := st.hRootLive q hqV
      simp only [TNode.liveAt] at hlv0 ⊢
      simpa [live', TNode.markAddr, hneB] using hlv0
    have hBaseTable' : BaseTable d live'
        (fun x => decide (∃ q ∈ UpperChain (S.erase p), st.tree.handleOf q = x))
        (fun x => (st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == x)).map Prod.fst)
        st.leafMap st.topIn st.bs baseRows1 := by
      rw [hChainErase]
      refine ⟨st.hBaseTable.1, hbRows1Keys.trans st.hBaseTable.2.1, fun e he => ?_⟩
      by_cases heb : e.1 = b
      · have heEq : e = (b, p) := nodup_fst_eq st.hBaseTable.1 he hbpBs heb
        subst heEq
        simp only [baseRows1, Finmap.lookup_insert, live', TNode.markAddr,
          ↓reduceIte, Bool.false_eq_true]
        rfl
      · have hlvEq : live' e.1 = st.live e.1 := by simp [live', TNode.markAddr, heb]
        rw [Finmap.lookup_insert_of_ne _ heb, st.hBaseTable.2.2 e he]
        simp [hlvEq]
    let owned' := (st.rcRows ∪ baseRows1 ∪ st.treeHeap).insert root hdrRow
    have hown'Keys : owned'.keys = owned.keys := by
      conv_rhs => rw [st.hOwnedEq]
      rw [keys_insert_eq, keys_insert_eq, Finmap.keys_union, Finmap.keys_union,
        Finmap.keys_union, Finmap.keys_union, hbRows1Keys]
    have hdisOwn'F : owned'.Disjoint frame := fun k h1 h2 =>
      hdisOF k (Finmap.mem_keys.mp (hown'Keys ▸ Finmap.mem_keys.mpr h1)) h2
    have hrootNotOwn' : root ∉ (st.rcRows ∪ baseRows1 ∪ st.treeHeap) := fun m =>
      st.hRootNotIn (by
        rcases Finmap.mem_union.mp m with m1 | mT
        · rcases Finmap.mem_union.mp m1 with mR | mB
          · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl mR)))
          · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr
              (Finmap.mem_keys.mp (hbRows1Keys ▸ Finmap.mem_keys.mpr mB)))))
        · exact Finmap.mem_union.mpr (.inr mT))
    have hheapFinal : s9.heap = owned' ∪ ∅ ∪ frame := by
      change ((st.rcRows.insert root hdrRow) ∪ baseRows1 ∪ st.treeHeap) ∪ frame = _
      rw [Finmap.union_empty]; congr 1
      apply Finmap.ext_lookup; intro k
      by_cases hk : k = root
      · subst hk; simp [owned']
      · simp only [owned', Finmap.lookup_insert_of_ne _ hk]
        by_cases h1 : k ∈ st.rcRows
        · simp [Finmap.lookup_union_left, h1, hk]
        · by_cases h2 : k ∈ baseRows1
          · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, hk]
          · simp [Finmap.lookup_union_right, h1, h2, hk]
    let phi' := st.tree.mergerPhi + unitWeight M * (st.tree.totalCredit live').toNat
    have hst' : BlockRep M d root handle (S.erase p) (S.erase p) weight phi' owned' := ⟨{
      form := st.form, tree := st.tree, live := live', treeRoot := st.treeRoot,
      headOpt := st.headOpt, topIn := st.topIn, leafMap := st.leafMap, treeHeap := st.treeHeap,
      bs := st.bs, blHead := st.blHead, blTail := st.blTail, baseRows := baseRows1,
      rcHead := st.rcHead, rcCells := st.rcCells, rcRows := st.rcRows,
      hH := rfl, hGen := st.hGen, hValid := st.hValid, hClean := st.hClean.mark b, hFits := st.hFits,
      hRootLive := hrootLive', hLivePts := hlp',
      hBsLen := st.hBsLen, hBsNe := st.hBsNe, hBlHead := st.hBlHead, hBlTail := st.hBlTail,
      hTreeSubBs := st.hTreeSubBs, hBsLiveMatch := hbsMatch', hHandleSpec := hhSpec',
      hLiveInjPt := hlinj',
      hBaseDisj := fun q hq => by rw [hown'Keys]; exact st.hBaseDisj q (Finset.erase_subset p S hq),
      hBaseInj := st.hBaseInj.mono (Finset.coe_subset.mpr (Finset.erase_subset p S)),
      hTreeRep := st.hTreeRep, hRcMatch := hChainErase.symm ▸ st.hRcMatch, hRcDll := st.hRcDll,
      hBaseTable := hBaseTable',
      hDisTB := hdisTB1, hDisTR := st.hDisTR, hDisBR := hdisB1R,
      hRootNotIn := hrootNotOwn', hOwnedEq := rfl, hPhi := rfl
    }⟩
    have hWorkPhi : 18 + phi' ≤
        phi + jdConst M * (1 + (JoinDelete.newlyVisible S (S.erase p)).length) := by
      have hmark : st.tree.totalCredit live' ≤ st.tree.totalCredit st.live + 4 :=
        TNode.mark_totalCredit_bound st.live st.hValid hliveB
      have hnn0 := TNode.totalCredit_nonneg st.live st.tree
      have hnn1 := TNode.totalCredit_nonneg live' st.tree
      have htoNat : (st.tree.totalCredit live').toNat ≤ (st.tree.totalCredit st.live).toNat + 4 := by omega
      have hphiMark : phi' ≤ phi + 4 * unitWeight M := by
        dsimp only [phi']; conv_rhs => rw [st.hPhi]
        have hm := Nat.mul_le_mul_left (unitWeight M) htoNat
        have : unitWeight M * ((st.tree.totalCredit st.live).toNat + 4) =
            unitWeight M * (st.tree.totalCredit st.live).toNat + 4 * unitWeight M := by ring
        omega
      have hjd : 4 * unitWeight M + 30 ≤ jdConst M * (1 + (JoinDelete.newlyVisible S (S.erase p)).length) := by
        have h1 : 4 * unitWeight M + 30 ≤ jdConst M := by unfold jdConst unitWeight; omega
        have h2 : jdConst M ≤ jdConst M * (1 + (JoinDelete.newlyVisible S (S.erase p)).length) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
    refine ⟨s9, owned', ∅, S.erase p, phi', 18, [],
      hFull.mono (by omega) le_rfl, hheapFinal,
      hdisOwn'F, fun _ h => (Finmap.notMem_empty h).elim, fun _ _ h => (Finmap.notMem_empty h).elim,
      by simp, List.nodup_nil,
      by change s9.reg (topPub M 9) = _; simp [s9, s8, s7, s6, s4, s3, s2, s1, Store.put, hr9'],
      st.hH ▸ Finset.erase_subset p S, hst',
      fun _ => ⟨by change s9.reg (topPub M 1) = _; simp [s9, Store.put], rfl,
        by change s9.reg (topPub M 0) = _; simp [s9, s8, Store.put]⟩,
      fun h => (hpVis h).elim,
      hWorkPhi⟩

end DCH.Unified.JoinDelete
end
