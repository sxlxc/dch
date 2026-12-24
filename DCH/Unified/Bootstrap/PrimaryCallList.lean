module

public import DCH.Unified.Bootstrap.PrimaryTicket
public import DCH.Unified.Bootstrap.PolyNavSplit
import Mathlib.Tactic

/-! Part 2 of the polymorphic 12-field primary catalog: isolated call/report/arc/key
linked-list builders (`CallList12`, `buildEdgeKey12`, `buildArcStream12`,
`buildDescribe12`, `pushGonePtList12`, `appendEraseCall12`, `appendPublishCall12`)
and real hardware `.release` reclamation (`sweepChain12`, `freeCallList12`).

Every cell allocated in `callRows : Rows 12` is chained on field `10` so
`freeCallList12` hardware-`.release`s 100% of `callRows` with zero leaks.
Field `11` carries a runtime kind tag (`.nil` for `KeyOwned12`, `.scalar 1` for
arc cells, `.scalar 2` for report cells, `.scalar 3` for gone-ticket cells,
`.scalar 4` for call cells), ensuring pairwise disjointness across cell kinds
with zero effect on `Fin 10` pointer closure or `PolyNavSplit.ReportAt12` /
`PolyNavSplit.ArcListAt12`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryCallList
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops assign)
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.Physical
open IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine
open IntervalTree.BTree.Addressed.DirectoryMachine
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PrimaryTicket
open Perturb Perturb.Sparse.Physical.Template Perturb.Sparse.Physical.Template.Workspace FingerTree.Code.Flow
open scoped Classical

/-! ### 1. Polymorphic Hardware-`.release` Spine Sweeper (`sweepChain12`) -/

section Sweep

/-- Hardware `.release` loop sweeping a singly-linked spine on `field : Fin 12`
from `rHead` until `rHead = rNil`, using scratch register `rNext`. -/
def sweepChain12 {R : ℕ} (rHead rNext rNil : Fin R) (field : Fin 12) : Routine R 12 :=
  ⟨5, 0, ![.equal rHead rNil 4 1, .read rHead field rNext 2,
    .release rHead 3, .copy rNext rHead 0, .halt]⟩

theorem sweepChain12_runs {R : ℕ} {rHead rNext rNil : Fin R}
    (hHN : rHead ≠ rNext) (hHZ : rHead ≠ rNil) (hNZ : rNext ≠ rNil)
    (field : Fin 12) (s : PointerMachine.Store R 12) (xs : List ℕ)
    (hnd : xs.Nodup) (hsp : Arena.SpineAt field s.heap xs)
    (hfirst : s.reg rHead = Arena.front xs .nil) (hnil : s.reg rNil = .nil) :
    ∃ t, (sweepChain12 rHead rNext rNil field).Runs s t (4 * xs.length + 1) s.size ∧
      t.heap = Arena.clearedRows s.heap xs ∧
      t.reg rHead = .nil ∧ t.reg rNil = .nil ∧
      ∀ r : Fin R, r ≠ rHead → r ≠ rNext → t.reg r = s.reg r := by
  let P := sweepChain12 rHead rNext rNil field
  induction xs generalizing s with
  | nil =>
    have hstep : P.machine.step (P.state (0 : Fin 5) s) = some (P.state (4 : Fin 5) s) := by
      simp [P, sweepChain12, Routine.machine, Routine.state, PointerMachine.step, hfirst, hnil]
    exact ⟨s, ⟨(4 : Fin 5), rfl, (FingerTree.Code.Flow.Trace.step hstep (.refl _)).weaken le_rfl (by simp [Routine.state, Store.size])⟩,
      rfl, hfirst, hnil, fun _ _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨row, rd, hlink⟩, hrest⟩ := hsp
    let n := Arena.front xs .nil
    let v := Function.update s.reg rNext n
    let k := s.heap.erase a
    let s1 : PointerMachine.Store R 12 := ⟨Function.update v rHead n, k⟩
    have hptr : s.reg rHead = .ptr a := hfirst
    have hvp : v rHead = .ptr a := (Function.update_of_ne hHN ..).trans hptr
    have hvn : v rNext = n := Function.update_self ..
    have hnil1 : s1.reg rNil = .nil :=
      (Function.update_of_ne (Ne.symm hHZ) ..).trans ((Function.update_of_ne (Ne.symm hNZ) ..).trans hnil)
    have hcap : s1.size ≤ s.size := by
      change (s.heap.erase a).keys.card ≤ s.heap.keys.card
      rw [Finmap.keys_erase]; exact Finset.card_erase_le
    obtain ⟨out, ⟨j, hhalt, htrail⟩, heq, hhd, hz, hkeep⟩ :=
      ih s1 (List.nodup_cons.mp hnd).2 (hrest.erase (List.nodup_cons.mp hnd).1)
        (Function.update_self ..) hnil1
    have one : P.machine.step (P.state (0 : Fin 5) s) = some (P.state (1 : Fin 5) s) := by
      simp [P, sweepChain12, Routine.machine, Routine.state, PointerMachine.step, hptr, hnil]
    have two : P.machine.step (P.state (1 : Fin 5) s) = some (P.state (2 : Fin 5) ⟨v, s.heap⟩) := by
      simp [P, sweepChain12, Routine.machine, Routine.state, PointerMachine.step, hptr, rd, hlink, v, n]
    have three : P.machine.step (P.state (2 : Fin 5) ⟨v, s.heap⟩) = some (P.state (3 : Fin 5) ⟨v, k⟩) := by
      simp [P, sweepChain12, Routine.machine, Routine.state, PointerMachine.step, hvp,
        Finmap.mem_of_lookup_eq_some rd, k]
    have four : P.machine.step (P.state (3 : Fin 5) ⟨v, k⟩) = some (P.state (0 : Fin 5) s1) := by
      simp [P, sweepChain12, Routine.machine, Routine.state, PointerMachine.step, hvn, s1]
    have hrun := FingerTree.Code.Flow.Trace.step one (FingerTree.Code.Flow.Trace.step two (FingerTree.Code.Flow.Trace.step three (FingerTree.Code.Flow.Trace.step four htrail)))
    refine ⟨out, ⟨j, hhalt, hrun.weaken (by simp; omega) ?_⟩, heq, hhd, hz, fun r hr1 hr2 => ?_⟩
    · change max s.size (max s.size (max s.size (max s1.size s1.size))) ≤ s.size; omega
    · exact (hkeep r hr1 hr2).trans
        ((Function.update_of_ne hr1 ..).trans (Function.update_of_ne hr2 ..))

/-- Set `rFlag := if rCur = rRef then .scalar 1 else .nil`. -/
def setEqFlag12 {R : ℕ} (rCur rRef rFlag rTmp : Fin R) : Routine R 12 :=
  .branch (.equal rCur rRef)
    ((assign (.constant 1 rFlag) : Script R 12).code rTmp)
    ((assign (.clear rFlag) : Script R 12).code rTmp)

theorem setEqFlag12_runs {R : ℕ} (rCur rRef rFlag rTmp : Fin R)
    (s : PointerMachine.Store R 12) :
    let t := s.put rFlag (if s.reg rCur = s.reg rRef then .scalar 1 else .nil)
    (setEqFlag12 rCur rRef rFlag rTmp).Runs s t 3 s.size := by
  by_cases hc : s.reg rCur = s.reg rRef
  · have hbr : (Comparison.equal rCur rRef).target s = some true := by
      simp [Comparison.target, hc]
    have hev : (assign (.constant 1 rFlag) : Script R 12).exec s = some (s.put rFlag (.scalar 1)) := rfl
    have hrun := Routine.branch_runs
      (Q := (assign (.clear rFlag) : Script R 12).code rTmp) hbr
      ((assign (.constant 1 rFlag) : Script R 12).sound rTmp hev).1
    dsimp only; rw [ite_eq_left hc]
    exact hrun.mono (by simp [assign, Script.cost]) (max_self s.size).le
  · have hbr : (Comparison.equal rCur rRef).target s = some false := by
      simp [Comparison.target, hc]
    have hev : (assign (.clear rFlag) : Script R 12).exec s = some (s.put rFlag .nil) := rfl
    have hrun := Routine.branch_runs
      (P := (assign (.constant 1 rFlag) : Script R 12).code rTmp) hbr
      ((assign (.clear rFlag) : Script R 12).sound rTmp hev).1
    dsimp only; rw [ite_eq_right hc]
    exact hrun.mono (by simp [assign, Script.cost]) (max_self s.size).le

end Sweep

/-! ### 2. `CallPool12` Arena Invariant & `freeCallList12` -/

section CallPool

/-- All rows of `callRows` are chained on field `10` in nodup order `order`
headed by `arHead`, and every `Fin 10` pointer in `callRows` targets `callRows ∪ tickets`. -/
structure CallPool12 (tickets callRows : Rows 12) (arHead : Word) (order : List ℕ) : Prop where
  nodup : order.Nodup
  keys : order.toFinset = callRows.keys
  head : arHead = Arena.front order .nil
  spine : Arena.SpineAt 10 callRows order
  closed10 : Closed10 (callRows.keys ∪ tickets.keys) callRows

theorem CallPool12.empty (tickets : Rows 12) : CallPool12 tickets ∅ .nil [] :=
  ⟨List.nodup_nil, by simp, rfl, trivial, fun _ _ rd => by simp at rd⟩

theorem CallPool12.card_eq {tickets callRows : Rows 12} {arHead : Word} {order : List ℕ}
    (hp : CallPool12 tickets callRows arHead order) :
    callRows.keys.card = order.length := by
  rw [← hp.keys, List.toFinset_card_of_nodup hp.nodup]

theorem CallPool12.pushFresh {tickets callRows : Rows 12} {arHead : Word} {order : List ℕ}
    (hp : CallPool12 tickets callRows arHead order) {g : ℕ} {row : Fin 12 → Word}
    (hg : g ∉ callRows.keys) (h10 : row 10 = arHead)
    (hcl : ∀ f : Fin 10, ∀ a, row (Fin.castAdd 2 f) = .ptr a →
      a ∈ insert g callRows.keys ∪ tickets.keys) :
    CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) := by
  have hgOrd : g ∉ order := fun m => hg (hp.keys ▸ List.mem_toFinset.mpr m)
  have hkeys : (callRows.insert g row).keys = insert g callRows.keys := by
    ext x; simp [Finmap.mem_keys]
  refine ⟨List.nodup_cons.mpr ⟨hgOrd, hp.nodup⟩, ?_, rfl, ?_, ?_⟩
  · rw [List.toFinset_cons, hp.keys, hkeys]
  · refine ⟨⟨row, Finmap.lookup_insert _, h10.trans hp.head⟩, ?_⟩
    exact spineAt_mono hp.spine fun a ha =>
      Finmap.lookup_insert_of_ne _ (fun eq => hgOrd (eq ▸ ha))
  · intro i r rd f a hptr
    rw [hkeys]
    by_cases eq : i = g
    · subst eq
      rw [Finmap.lookup_insert] at rd
      obtain rfl := Option.some.inj rd
      exact hcl f a hptr
    · rw [Finmap.lookup_insert_of_ne _ eq] at rd
      have hm := hp.closed10 i r rd f a hptr
      rw [Finset.mem_union] at hm ⊢
      exact hm.elim (fun h => .inl (Finset.mem_insert_of_mem h)) .inr

theorem CallPool12.updateLink {tickets callRows : Rows 12} {arHead : Word} {order : List ℕ}
    (hp : CallPool12 tickets callRows arHead order) {u : ℕ} {row : Fin 12 → Word}
    (hrd : callRows.lookup u = some row) {f : Fin 10} {dst : ℕ} (hdst : dst ∈ callRows.keys) :
    CallPool12 tickets (callRows.insert u (Function.update row (Fin.castAdd 2 f) (.ptr dst)))
      arHead order := by
  have huMem : u ∈ callRows.keys := Finmap.mem_of_lookup_eq_some hrd
  have hkeys : (callRows.insert u (Function.update row (Fin.castAdd 2 f) (.ptr dst))).keys =
      callRows.keys := by
    ext x; simp [Finmap.mem_keys]; intro eq; subst eq; exact Finmap.mem_keys.mp huMem
  refine ⟨hp.nodup, hp.keys.trans hkeys.symm, hp.head, ?_, ?_⟩
  · have haux : ∀ xs, Arena.SpineAt 10 callRows xs →
        Arena.SpineAt 10 (callRows.insert u (Function.update row (Fin.castAdd 2 f) (.ptr dst))) xs := by
      intro xs hsp
      induction xs with
      | nil => trivial
      | cons a xs ih =>
        obtain ⟨⟨r, rd, h10⟩, rest⟩ := hsp
        refine ⟨?_, ih rest⟩
        by_cases eq : a = u
        · subst eq
          have : r = row := Option.some.inj (rd.symm.trans hrd)
          subst this
          have hne10 : (10 : Fin 12) ≠ Fin.castAdd 2 f := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          exact ⟨Function.update r (Fin.castAdd 2 f) (.ptr dst), Finmap.lookup_insert _,
            by rw [Function.update_of_ne hne10]; exact h10⟩
        · exact ⟨r, (Finmap.lookup_insert_of_ne _ eq).trans rd, h10⟩
    exact haux order hp.spine
  · intro i r rd f' a hptr
    rw [hkeys]
    by_cases eq : i = u
    · subst eq
      rw [Finmap.lookup_insert] at rd
      obtain rfl := Option.some.inj rd
      by_cases hf : Fin.castAdd 2 f' = Fin.castAdd 2 f
      · rw [hf, Function.update_self] at hptr
        obtain rfl := Word.ptr.inj hptr
        exact Finset.mem_union_left _ hdst
      · rw [Function.update_of_ne hf] at hptr
        exact hp.closed10 i row hrd f' a hptr
    · rw [Finmap.lookup_insert_of_ne _ eq] at rd
      exact hp.closed10 i r rd f' a hptr

/-- Hardware `.release` of ALL rows in `callRows` via field-10 spine sweep. -/
def freeCallList12 {R : ℕ} (rAr rNext rNil : Fin R) : Routine R 12 :=
  sweepChain12 rAr rNext rNil 10

theorem freeCallList12_runs {R : ℕ} {rAr rNext rNil : Fin R}
    (hAN : rAr ≠ rNext) (hAZ : rAr ≠ rNil) (hNZ : rNext ≠ rNil)
    (s : PointerMachine.Store R 12) {tickets callRows frame : Rows 12} {order : List ℕ}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (hp : CallPool12 tickets callRows (s.reg rAr) order) (hnil : s.reg rNil = .nil) :
    ∃ t, (freeCallList12 rAr rNext rNil).Runs s t (4 * callRows.keys.card + 1) s.size ∧
      t.heap = frame ∧ t.reg rAr = .nil ∧ t.reg rNil = .nil ∧
      ∀ r : Fin R, r ≠ rAr → r ≠ rNext → t.reg r = s.reg r := by
  have hsp : Arena.SpineAt 10 s.heap order := hheap ▸ spineAt_union_left hp.spine
  obtain ⟨t, hrun, hclr, har, hz, hkeep⟩ :=
    sweepChain12_runs hAN hAZ hNZ 10 s order hp.nodup hsp hp.head hnil
  refine ⟨t, ?_, ?_, har, hz, hkeep⟩
  · simpa [freeCallList12, hp.card_eq] using hrun
  · rw [hclr, hheap, clearedRows_union_disjoint hdis hp.keys]

end CallPool

/-! ### 3. Read-Only Input Lists (`PointList12`, `ChunkSlice12`) and Owned Call-List Predicates -/

section Predicates

/-- Read-only forward linked list of point-ref cells (`[0] = .ptr (tkAddr (tag p))`, `[1] = next`). -/
def PointList12 (tkAddr : ℕ → ℕ) (tag : Point → ℕ) (h : Rows 12) : Word → List Point → Prop
  | w, [] => w = .nil
  | w, p :: ps =>
    ∃ ptr row nextW, w = .ptr ptr ∧ h.lookup ptr = some row ∧
      row 0 = .ptr (tkAddr (tag p)) ∧ row 1 = nextW ∧
      PointList12 tkAddr tag h nextW ps

theorem PointList12.mono {tkAddr tag} {h k : Rows 12} {w ps}
    (hp : PointList12 tkAddr tag h w ps)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    PointList12 tkAddr tag k w ps := by
  induction ps generalizing w with
  | nil => exact hp
  | cons p ps ih =>
    obtain ⟨ptr, row, nextW, rfl, rd, r0, r1, rest⟩ := hp
    exact ⟨ptr, row, nextW, rfl, hsub ptr row rd, r0, r1, ih rest⟩

/-- Read-only slice of non-empty chunk records from `w` up to `stopW`.
Each chunk record stores `[1] = ptHead` (`PointList12`), `[2] = .ptr (tkAddr (tag first))`,
`[3] = .ptr (tkAddr (tag last))`, `[5] = nextChunk`. -/
def ChunkSlice12 (tkAddr : ℕ → ℕ) (tag : Point → ℕ) (h : Rows 12) (stopW : Word) :
    Word → List (List Point) → Prop
  | w, [] => w = stopW
  | w, pts :: rest =>
    ∃ ptr row ptHead nextW p ps,
      w = .ptr ptr ∧ w ≠ stopW ∧ h.lookup ptr = some row ∧
      pts = p :: ps ∧
      row 1 = ptHead ∧
      row 2 = .ptr (tkAddr (tag p)) ∧
      row 3 = .ptr (tkAddr (tag ((p :: ps).getLastD p))) ∧
      row 5 = nextW ∧
      PointList12 tkAddr tag h ptHead (p :: ps) ∧
      ChunkSlice12 tkAddr tag h stopW nextW rest

theorem ChunkSlice12.mono {tkAddr tag} {h k : Rows 12} {stopW w cs}
    (hc : ChunkSlice12 tkAddr tag h stopW w cs)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    ChunkSlice12 tkAddr tag k stopW w cs := by
  induction cs generalizing w with
  | nil => exact hc
  | cons pts rest ih =>
    obtain ⟨ptr, row, ptHead, nextW, p, ps, rfl, hne, rd, hpts, r1, r2, r3, r5, hpt, hrest⟩ := hc
    exact ⟨ptr, row, ptHead, nextW, p, ps, rfl, hne, hsub ptr row rd, hpts, r1, r2, r3, r5,
      hpt.mono hsub, ih hrest⟩

/-- Total number of points across a list of chunks. -/
def totalPts (cs : List (List Point)) : ℕ :=
  (cs.map List.length).sum

@[simp] theorem totalPts_nil : totalPts [] = 0 := rfl
@[simp] theorem totalPts_cons (c : List Point) (cs : List (List Point)) :
    totalPts (c :: cs) = c.length + totalPts cs := rfl

/-- Singly-linked list of ticket pointers in `callRows` (`[0] = .ptr (tkAddr i)`, `[1] = next`, `[11] = .scalar 3`). -/
def TkList12 (tkAddr : ℕ → ℕ) (callRows : Rows 12) : Word → List ℕ → Prop
  | w, [] => w = .nil
  | w, i :: is =>
    ∃ ptr row nextW, w = .ptr ptr ∧ callRows.lookup ptr = some row ∧
      row 0 = .ptr (tkAddr i) ∧ row 1 = nextW ∧ row 11 = .scalar 3 ∧
      TkList12 tkAddr callRows nextW is

/-- Tail-tracked `TkList12` chain with nodup cell addresses. -/
def TkChain12 (tkAddr : ℕ → ℕ) (callRows : Rows 12) : List ℕ → Word → Word → List ℕ → Prop
  | [], w, tailW, [] => w = .nil ∧ tailW = .nil
  | [p], w, tailW, [i] =>
    ∃ row, w = .ptr p ∧ tailW = .ptr p ∧ callRows.lookup p = some row ∧
      row 0 = .ptr (tkAddr i) ∧ row 1 = .nil ∧ row 11 = .scalar 3
  | p :: q :: ps, w, tailW, i :: j :: is =>
    ∃ row, p ∉ q :: ps ∧ w = .ptr p ∧ callRows.lookup p = some row ∧
      row 0 = .ptr (tkAddr i) ∧ row 1 = .ptr q ∧ row 11 = .scalar 3 ∧
      TkChain12 tkAddr callRows (q :: ps) (.ptr q) tailW (j :: is)
  | _, _, _, _ => False

theorem TkChain12.toList {tkAddr callRows addrs w tailW is}
    (hc : TkChain12 tkAddr callRows addrs w tailW is) :
    TkList12 tkAddr callRows w is := by
  induction addrs generalizing w is with
  | nil =>
    cases is with
    | nil => exact hc.1
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases is with
      | nil => exact False.elim hc
      | cons i rest =>
        cases rest with
        | nil =>
          obtain ⟨row, hw, _, rd, r0, r1, r11⟩ := hc
          exact ⟨p, row, .nil, hw, rd, r0, r1, r11, rfl⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases is with
      | nil => exact False.elim hc
      | cons i rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons j js =>
          obtain ⟨row, _, hw, rd, r0, r1, r11, htail⟩ := hc
          exact ⟨p, row, .ptr q, hw, rd, r0, r1, r11, ih htail⟩

theorem TkChain12.tail_info {tkAddr callRows addrs w tailW is}
    (hc : TkChain12 tkAddr callRows addrs w tailW is) :
    (addrs = [] ∧ is = [] ∧ w = .nil ∧ tailW = .nil) ∨
    (∃ tPtr row, tailW = .ptr tPtr ∧ tPtr ∈ addrs ∧ callRows.lookup tPtr = some row ∧
      row 1 = .nil ∧ row 11 = .scalar 3) := by
  induction addrs generalizing w is with
  | nil =>
    cases is with
    | nil => exact .inl ⟨rfl, rfl, hc.1, hc.2⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases is with
      | nil => exact False.elim hc
      | cons i rest =>
        cases rest with
        | nil =>
          obtain ⟨row, _, ht, rd, _, r1, r11⟩ := hc
          exact .inr ⟨p, row, ht, .head _, rd, r1, r11⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases is with
      | nil => exact False.elim hc
      | cons i rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons j js =>
          obtain ⟨_, _, _, _, _, _, _, htail⟩ := hc
          rcases ih htail with ⟨h, _⟩ | ⟨tPtr, row, ht, hmem, rd, r1, r11⟩
          · cases h
          · exact .inr ⟨tPtr, row, ht, .tail _ hmem, rd, r1, r11⟩

/-- Owned arc list living inside `callRows` (`[0] = .ptr (tkAddr a.line.ticket)`,
`[1] = .ptr uALo`, `[2] = .ptr uAHi`, `[3] = next`, `[11] = .scalar 1`). -/
def ArcListOwned12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets callRows : Rows 12) : Word → List RecordKeys.Arc → Prop
  | w, [] => w = .nil
  | w, a :: as =>
    ∃ ptr row uALo uAHi nextW,
      w = .ptr ptr ∧ callRows.lookup ptr = some row ∧
      row 0 = .ptr (tkAddr a.line.ticket) ∧
      row 1 = .ptr uALo ∧ row 2 = .ptr uAHi ∧ row 3 = nextW ∧ row 11 = .scalar 1 ∧
      a.line.ticket ∈ lineSet ∧
      KeyOwned12 tickets callRows uALo a.lo ∧ KeyOwned12 tickets callRows uAHi a.hi ∧
      (∀ r ∈ a.lo.origin, r.Valid tag) ∧ (∀ r ∈ a.hi.origin, r.Valid tag) ∧
      ArcListOwned12 tkAddr lineSet tag tickets callRows nextW as

theorem ArcListOwned12.toArcListAt12 {tkAddr lineSet tag} {tickets callRows frame : Rows 12}
    {w arcs} (ha : ArcListOwned12 tkAddr lineSet tag tickets callRows w arcs)
    (hcall : ∀ i r, callRows.lookup i = some r → frame.lookup i = some r)
    (htk : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r) :
    ArcListAt12 tkAddr lineSet tag frame w arcs := by
  induction arcs generalizing w with
  | nil => exact ha
  | cons a as ih =>
    obtain ⟨ptr, row, uALo, uAHi, nextW, rfl, rd, r0, r1, r2, r3, _, hin, klo, khi, vlo, vhi, rest⟩ := ha
    exact ⟨ptr, row, uALo, uAHi, nextW, rfl, hcall ptr row rd, r0, r1, r2, r3, hin,
      klo.toKeyAt12 hcall htk, khi.toKeyAt12 hcall htk, vlo, vhi, ih rest⟩

/-- Tail-tracked `ArcListOwned12` chain with nodup arc-cell addresses. -/
def ArcChain12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets callRows : Rows 12) : List ℕ → Word → Word → List RecordKeys.Arc → Prop
  | [], w, tailW, [] => w = .nil ∧ tailW = .nil
  | [p], w, tailW, [a] =>
    ∃ row uALo uAHi, w = .ptr p ∧ tailW = .ptr p ∧ callRows.lookup p = some row ∧
      row 0 = .ptr (tkAddr a.line.ticket) ∧
      row 1 = .ptr uALo ∧ row 2 = .ptr uAHi ∧ row 3 = .nil ∧ row 11 = .scalar 1 ∧
      a.line.ticket ∈ lineSet ∧
      KeyOwned12 tickets callRows uALo a.lo ∧ KeyOwned12 tickets callRows uAHi a.hi ∧
      (∀ r ∈ a.lo.origin, r.Valid tag) ∧ (∀ r ∈ a.hi.origin, r.Valid tag)
  | p :: q :: ps, w, tailW, a :: b :: as =>
    ∃ row uALo uAHi, p ∉ q :: ps ∧ w = .ptr p ∧ callRows.lookup p = some row ∧
      row 0 = .ptr (tkAddr a.line.ticket) ∧
      row 1 = .ptr uALo ∧ row 2 = .ptr uAHi ∧ row 3 = .ptr q ∧ row 11 = .scalar 1 ∧
      a.line.ticket ∈ lineSet ∧
      KeyOwned12 tickets callRows uALo a.lo ∧ KeyOwned12 tickets callRows uAHi a.hi ∧
      (∀ r ∈ a.lo.origin, r.Valid tag) ∧ (∀ r ∈ a.hi.origin, r.Valid tag) ∧
      ArcChain12 tkAddr lineSet tag tickets callRows (q :: ps) (.ptr q) tailW (b :: as)
  | _, _, _, _ => False

theorem ArcChain12.toList {tkAddr lineSet tag tickets callRows addrs w tailW arcs}
    (hc : ArcChain12 tkAddr lineSet tag tickets callRows addrs w tailW arcs) :
    ArcListOwned12 tkAddr lineSet tag tickets callRows w arcs := by
  induction addrs generalizing w arcs with
  | nil =>
    cases arcs with
    | nil => exact hc.1
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases arcs with
      | nil => exact False.elim hc
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨row, uLo, uHi, hw, _, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi⟩ := hc
          exact ⟨p, row, uLo, uHi, .nil, hw, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi, rfl⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases arcs with
      | nil => exact False.elim hc
      | cons a rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons b bs =>
          obtain ⟨row, uLo, uHi, _, hw, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi, htail⟩ := hc
          exact ⟨p, row, uLo, uHi, .ptr q, hw, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi, ih htail⟩

theorem ArcChain12.tail_info {tkAddr lineSet tag tickets callRows addrs w tailW arcs}
    (hc : ArcChain12 tkAddr lineSet tag tickets callRows addrs w tailW arcs) :
    (addrs = [] ∧ arcs = [] ∧ w = .nil ∧ tailW = .nil) ∨
    (∃ tPtr row, tailW = .ptr tPtr ∧ tPtr ∈ addrs ∧ callRows.lookup tPtr = some row ∧
      row 3 = .nil ∧ row 11 = .scalar 1) := by
  induction addrs generalizing w arcs with
  | nil =>
    cases arcs with
    | nil => exact .inl ⟨rfl, rfl, hc.1, hc.2⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases arcs with
      | nil => exact False.elim hc
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨row, _, _, _, ht, rd, _, _, _, r3, r11, _⟩ := hc
          exact .inr ⟨p, row, ht, .head _, rd, r3, r11⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases arcs with
      | nil => exact False.elim hc
      | cons a rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons b bs =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := hc
          rcases ih htail with ⟨h, _⟩ | ⟨tPtr, row, ht, hmem, rd, r3, r11⟩
          · cases h
          · exact .inr ⟨tPtr, row, ht, .tail _ hmem, rd, r3, r11⟩

/-- Owned report list living inside `callRows` (`[0] = .ptr uRLo`, `[1] = .ptr uRHi`,
`[2] = arcsW`, `[3] = nextReport`, `[11] = .scalar 2`). -/
def ReportListOwned12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets callRows : Rows 12) : Word → List RecordKeys.Report → Prop
  | w, [] => w = .nil
  | w, r :: rs =>
    ∃ ptr row uRLo uRHi arcsW nextW,
      w = .ptr ptr ∧ callRows.lookup ptr = some row ∧
      row 0 = .ptr uRLo ∧ row 1 = .ptr uRHi ∧ row 2 = arcsW ∧ row 3 = nextW ∧ row 11 = .scalar 2 ∧
      KeyOwned12 tickets callRows uRLo r.lo ∧ KeyOwned12 tickets callRows uRHi r.hi ∧
      (∀ q ∈ r.lo.origin, q.Valid tag) ∧ (∀ q ∈ r.hi.origin, q.Valid tag) ∧
      ArcListOwned12 tkAddr lineSet tag tickets callRows arcsW r.arcs ∧
      ReportListOwned12 tkAddr lineSet tag tickets callRows nextW rs

theorem keyOwned12_mono_sub {tickets pg pg' : Rows 12} {addr : ℕ} {k : RecordKeys.Key}
    (hk : KeyOwned12 tickets pg addr k)
    (hsub : ∀ i r, pg.lookup i = some r → pg'.lookup i = some r) :
    KeyOwned12 tickets pg' addr k := by
  obtain ⟨row, rd, hrest⟩ := hk
  exact ⟨row, hsub addr row rd, hrest⟩

theorem ReportListOwned12.head_reportAt12 {tkAddr lineSet tag} {tickets callRows frame : Rows 12}
    {ptr r rs}
    (hr : ReportListOwned12 tkAddr lineSet tag tickets callRows (.ptr ptr) (r :: rs))
    (hcall : ∀ i row, callRows.lookup i = some row → frame.lookup i = some row)
    (htk : ∀ i row, tickets.lookup i = some row → frame.lookup i = some row) :
    ReportAt12 tkAddr lineSet tag tickets frame ptr r := by
  obtain ⟨p, row, uRLo, uRHi, arcsW, nextW, hp, rd, r0, r1, r2, _, _, klo, khi, vlo, vhi, harcs, _⟩ := hr
  obtain rfl := Word.ptr.inj hp
  exact ⟨row, uRLo, uRHi, arcsW, hcall ptr row rd, r0, r1, r2,
    keyOwned12_mono_sub klo hcall, keyOwned12_mono_sub khi hcall, vlo, vhi, harcs.toArcListAt12 hcall htk⟩

/-- Tail-tracked `ReportListOwned12` chain with nodup report-cell addresses. -/
def ReportChain12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets callRows : Rows 12) : List ℕ → Word → Word → List RecordKeys.Report → Prop
  | [], w, tailW, [] => w = .nil ∧ tailW = .nil
  | [p], w, tailW, [r] =>
    ∃ row uRLo uRHi arcsW, w = .ptr p ∧ tailW = .ptr p ∧ callRows.lookup p = some row ∧
      row 0 = .ptr uRLo ∧ row 1 = .ptr uRHi ∧ row 2 = arcsW ∧ row 3 = .nil ∧ row 11 = .scalar 2 ∧
      KeyOwned12 tickets callRows uRLo r.lo ∧ KeyOwned12 tickets callRows uRHi r.hi ∧
      (∀ q ∈ r.lo.origin, q.Valid tag) ∧ (∀ q ∈ r.hi.origin, q.Valid tag) ∧
      ArcListOwned12 tkAddr lineSet tag tickets callRows arcsW r.arcs
  | p :: q :: ps, w, tailW, r :: r' :: rs =>
    ∃ row uRLo uRHi arcsW, p ∉ q :: ps ∧ w = .ptr p ∧ callRows.lookup p = some row ∧
      row 0 = .ptr uRLo ∧ row 1 = .ptr uRHi ∧ row 2 = arcsW ∧ row 3 = .ptr q ∧ row 11 = .scalar 2 ∧
      KeyOwned12 tickets callRows uRLo r.lo ∧ KeyOwned12 tickets callRows uRHi r.hi ∧
      (∀ q ∈ r.lo.origin, q.Valid tag) ∧ (∀ q ∈ r.hi.origin, q.Valid tag) ∧
      ArcListOwned12 tkAddr lineSet tag tickets callRows arcsW r.arcs ∧
      ReportChain12 tkAddr lineSet tag tickets callRows (q :: ps) (.ptr q) tailW (r' :: rs)
  | _, _, _, _ => False

theorem ReportChain12.toList {tkAddr lineSet tag tickets callRows addrs w tailW rs}
    (hc : ReportChain12 tkAddr lineSet tag tickets callRows addrs w tailW rs) :
    ReportListOwned12 tkAddr lineSet tag tickets callRows w rs := by
  induction addrs generalizing w rs with
  | nil =>
    cases rs with
    | nil => exact hc.1
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases rs with
      | nil => exact False.elim hc
      | cons r rest =>
        cases rest with
        | nil =>
          obtain ⟨row, uLo, uHi, arcsW, hw, _, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs⟩ := hc
          exact ⟨p, row, uLo, uHi, arcsW, .nil, hw, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs, rfl⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases rs with
      | nil => exact False.elim hc
      | cons r rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons r' rs' =>
          obtain ⟨row, uLo, uHi, arcsW, _, hw, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs, htail⟩ := hc
          exact ⟨p, row, uLo, uHi, arcsW, .ptr q, hw, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs, ih htail⟩

theorem ReportChain12.tail_info {tkAddr lineSet tag tickets callRows addrs w tailW rs}
    (hc : ReportChain12 tkAddr lineSet tag tickets callRows addrs w tailW rs) :
    (addrs = [] ∧ rs = [] ∧ w = .nil ∧ tailW = .nil) ∨
    (∃ tPtr row, tailW = .ptr tPtr ∧ tPtr ∈ addrs ∧ callRows.lookup tPtr = some row ∧
      row 3 = .nil ∧ row 11 = .scalar 2) := by
  induction addrs generalizing w rs with
  | nil =>
    cases rs with
    | nil => exact .inl ⟨rfl, rfl, hc.1, hc.2⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases rs with
      | nil => exact False.elim hc
      | cons r rest =>
        cases rest with
        | nil =>
          obtain ⟨row, _, _, _, _, ht, rd, _, _, _, r3, r11, _⟩ := hc
          exact .inr ⟨p, row, ht, .head _, rd, r3, r11⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases rs with
      | nil => exact False.elim hc
      | cons r rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons r' rs' =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := hc
          rcases ih htail with ⟨h, _⟩ | ⟨tPtr, row, ht, hmem, rd, r3, r11⟩
          · cases h
          · exact .inr ⟨tPtr, row, ht, .tail _ hmem, rd, r3, r11⟩

/-- Single `RecordKeys.Call` payload inside a call cell `row` (`row 11 = .scalar 4`). -/
def CallCell12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets callRows : Rows 12) (row : Fin 12 → Word) : RecordKeys.Call → Prop
  | .erase i =>
    row 0 = .scalar 0 ∧ row 1 = .ptr (tkAddr i) ∧ i ∈ lineSet ∧ row 11 = .scalar 4
  | .publish gone rs =>
    ∃ goneW repsW,
      row 0 = .scalar 1 ∧ row 1 = goneW ∧ row 2 = repsW ∧ row 11 = .scalar 4 ∧
      (∀ i ∈ gone, i ∈ lineSet) ∧
      TkList12 tkAddr callRows goneW gone ∧
      ReportListOwned12 tkAddr lineSet tag tickets callRows repsW rs

/-- Linked list of `RecordKeys.Call` cells in isolated `callRows : Rows 12`.
- `.erase i`: `[0] = .scalar 0`, `[1] = .ptr (tkAddr i)`, `[3] = nextCall`.
- `.publish gone rs`: `[0] = .scalar 1`, `[1] = goneHead`, `[2] = reportsHead`, `[3] = nextCall`. -/
def CallList12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets callRows : Rows 12) : Word → List RecordKeys.Call → Prop
  | w, [] => w = .nil
  | w, c :: cs =>
    ∃ ptr row nextW, w = .ptr ptr ∧ callRows.lookup ptr = some row ∧
      row 3 = nextW ∧ CallCell12 tkAddr lineSet tag tickets callRows row c ∧
      CallList12 tkAddr lineSet tag tickets callRows nextW cs

/-- Tail-tracked `CallList12` chain with nodup call-cell addresses. -/
def CallChain12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets callRows : Rows 12) : List ℕ → Word → Word → List RecordKeys.Call → Prop
  | [], w, tailW, [] => w = .nil ∧ tailW = .nil
  | [p], w, tailW, [c] =>
    ∃ row, w = .ptr p ∧ tailW = .ptr p ∧ callRows.lookup p = some row ∧
      row 3 = .nil ∧ CallCell12 tkAddr lineSet tag tickets callRows row c
  | p :: q :: ps, w, tailW, c :: c' :: cs =>
    ∃ row, p ∉ q :: ps ∧ w = .ptr p ∧ callRows.lookup p = some row ∧
      row 3 = .ptr q ∧ CallCell12 tkAddr lineSet tag tickets callRows row c ∧
      CallChain12 tkAddr lineSet tag tickets callRows (q :: ps) (.ptr q) tailW (c' :: cs)
  | _, _, _, _ => False

theorem CallChain12.toList {tkAddr lineSet tag tickets callRows addrs w tailW cs}
    (hc : CallChain12 tkAddr lineSet tag tickets callRows addrs w tailW cs) :
    CallList12 tkAddr lineSet tag tickets callRows w cs := by
  induction addrs generalizing w cs with
  | nil =>
    cases cs with
    | nil => exact hc.1
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases cs with
      | nil => exact False.elim hc
      | cons c rest =>
        cases rest with
        | nil =>
          obtain ⟨row, hw, _, rd, r3, hcell⟩ := hc
          exact ⟨p, row, .nil, hw, rd, r3, hcell, rfl⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases cs with
      | nil => exact False.elim hc
      | cons c rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons c' cs' =>
          obtain ⟨row, _, hw, rd, r3, hcell, htail⟩ := hc
          exact ⟨p, row, .ptr q, hw, rd, r3, hcell, ih htail⟩

theorem CallChain12.tail_info {tkAddr lineSet tag tickets callRows addrs w tailW cs}
    (hc : CallChain12 tkAddr lineSet tag tickets callRows addrs w tailW cs) :
    (addrs = [] ∧ cs = [] ∧ w = .nil ∧ tailW = .nil) ∨
    (∃ tPtr row, tailW = .ptr tPtr ∧ tPtr ∈ addrs ∧ callRows.lookup tPtr = some row ∧
      row 3 = .nil ∧ row 11 = .scalar 4) := by
  induction addrs generalizing w cs with
  | nil =>
    cases cs with
    | nil => exact .inl ⟨rfl, rfl, hc.1, hc.2⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases cs with
      | nil => exact False.elim hc
      | cons c rest =>
        cases rest with
        | nil =>
          obtain ⟨row, _, ht, rd, r3, hcell⟩ := hc
          have h11 : row 11 = .scalar 4 := by
            cases c with
            | erase _ => exact hcell.2.2.2
            | publish _ _ => obtain ⟨_, _, _, _, _, h11, _⟩ := hcell; exact h11
          exact .inr ⟨p, row, ht, .head _, rd, r3, h11⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases cs with
      | nil => exact False.elim hc
      | cons c rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons c' cs' =>
          obtain ⟨_, _, _, _, _, _, htail⟩ := hc
          rcases ih htail with ⟨h, _⟩ | ⟨tPtr, row, ht, hmem, rd, r3, r11⟩
          · cases h
          · exact .inr ⟨tPtr, row, ht, .tail _ hmem, rd, r3, r11⟩

/-! #### Monotonicity & Tail-Update Preservation Lemmas -/

theorem KeyOwned12.preserve_update {tickets pg : Rows 12} {addr : ℕ} {k : RecordKeys.Key}
    {u : ℕ} {row row' : Fin 12 → Word}
    (hk : KeyOwned12 tickets pg addr k) (hrd : pg.lookup u = some row) (h11 : row 11 ≠ .nil) :
    KeyOwned12 tickets (pg.insert u row') addr k := by
  obtain ⟨r, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11k, hrest⟩ := hk
  have hne : addr ≠ u := by
    intro eq; subst eq
    have : r = row := Option.some.inj (rd.symm.trans hrd)
    subst this; exact h11 h11k
  exact ⟨r, (Finmap.lookup_insert_of_ne _ hne).trans rd, h0, h3, h4, h5, h6, h7, h8, h9, h11k, hrest⟩

theorem KeyOwned12.preserve_fresh {tickets pg : Rows 12} {addr : ℕ} {k : RecordKeys.Key}
    {g : ℕ} {row : Fin 12 → Word}
    (hk : KeyOwned12 tickets pg addr k) (hg : g ∉ pg.keys) :
    KeyOwned12 tickets (pg.insert g row) addr k := by
  refine keyOwned12_mono_sub hk fun i r rd => ?_
  have hne : i ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  exact (Finmap.lookup_insert_of_ne _ hne).trans rd

theorem TkList12.mono {tkAddr} {h k : Rows 12} {w is}
    (hl : TkList12 tkAddr h w is) (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    TkList12 tkAddr k w is := by
  induction is generalizing w with
  | nil => exact hl
  | cons i is ih =>
    obtain ⟨ptr, row, nextW, rfl, rd, r0, r1, r11, rest⟩ := hl
    exact ⟨ptr, row, nextW, rfl, hsub ptr row rd, r0, r1, r11, ih rest⟩

theorem TkList12.preserve_fresh {tkAddr} {h : Rows 12} {w : Word} {is : List ℕ} {g : ℕ}
    {row : Fin 12 → Word} (hl : TkList12 tkAddr h w is) (hg : g ∉ h.keys) :
    TkList12 tkAddr (h.insert g row) w is :=
  hl.mono fun i _ rd =>
    (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd

theorem TkList12.preserve_update {tkAddr} {h : Rows 12} {w : Word} {is : List ℕ} {u : ℕ}
    {row row' : Fin 12 → Word} (hl : TkList12 tkAddr h w is) (hrd : h.lookup u = some row)
    (h11 : row 11 ≠ .scalar 3) :
    TkList12 tkAddr (h.insert u row') w is := by
  induction is generalizing w with
  | nil => exact hl
  | cons i is ih =>
    obtain ⟨ptr, r, nextW, rfl, rd, r0, r1, r11, rest⟩ := hl
    have hne : ptr ≠ u := by
      intro eq; subst eq; obtain rfl := Option.some.inj (rd.symm.trans hrd); exact h11 r11
    exact ⟨ptr, r, nextW, rfl, (Finmap.lookup_insert_of_ne _ hne).trans rd, r0, r1, r11, ih rest⟩

theorem ArcListOwned12.mono {tkAddr lineSet tag tickets} {h k : Rows 12} {w arcs}
    (hl : ArcListOwned12 tkAddr lineSet tag tickets h w arcs)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    ArcListOwned12 tkAddr lineSet tag tickets k w arcs := by
  induction arcs generalizing w with
  | nil => exact hl
  | cons a as ih =>
    obtain ⟨ptr, row, uLo, uHi, nextW, rfl, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi, rest⟩ := hl
    exact ⟨ptr, row, uLo, uHi, nextW, rfl, hsub ptr row rd, r0, r1, r2, r3, r11, hin,
      keyOwned12_mono_sub klo hsub, keyOwned12_mono_sub khi hsub, vlo, vhi, ih rest⟩

theorem ArcListOwned12.preserve_fresh {tkAddr lineSet tag tickets} {h : Rows 12}
    {w : Word} {arcs : List RecordKeys.Arc} {g : ℕ} {row : Fin 12 → Word}
    (hl : ArcListOwned12 tkAddr lineSet tag tickets h w arcs) (hg : g ∉ h.keys) :
    ArcListOwned12 tkAddr lineSet tag tickets (h.insert g row) w arcs :=
  hl.mono fun i _ rd =>
    (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd

theorem ArcListOwned12.preserve_update {tkAddr lineSet tag tickets} {h : Rows 12}
    {w : Word} {arcs : List RecordKeys.Arc} {u : ℕ} {row row' : Fin 12 → Word}
    (hl : ArcListOwned12 tkAddr lineSet tag tickets h w arcs)
    (hrd : h.lookup u = some row) (h11k : row 11 ≠ .nil) (h11a : row 11 ≠ .scalar 1) :
    ArcListOwned12 tkAddr lineSet tag tickets (h.insert u row') w arcs := by
  induction arcs generalizing w with
  | nil => exact hl
  | cons a as ih =>
    obtain ⟨ptr, r, uLo, uHi, nextW, rfl, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi, rest⟩ := hl
    have hne : ptr ≠ u := by
      intro eq; subst eq; obtain rfl := Option.some.inj (rd.symm.trans hrd); exact h11a r11
    exact ⟨ptr, r, uLo, uHi, nextW, rfl, (Finmap.lookup_insert_of_ne _ hne).trans rd, r0, r1, r2, r3, r11,
      hin, KeyOwned12.preserve_update klo hrd h11k, KeyOwned12.preserve_update khi hrd h11k, vlo, vhi, ih rest⟩

theorem ReportListOwned12.mono {tkAddr lineSet tag tickets} {h k : Rows 12} {w rs}
    (hl : ReportListOwned12 tkAddr lineSet tag tickets h w rs)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    ReportListOwned12 tkAddr lineSet tag tickets k w rs := by
  induction rs generalizing w with
  | nil => exact hl
  | cons r rs ih =>
    obtain ⟨ptr, row, uLo, uHi, arcsW, nextW, rfl, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs, rest⟩ := hl
    exact ⟨ptr, row, uLo, uHi, arcsW, nextW, rfl, hsub ptr row rd, r0, r1, r2, r3, r11,
      keyOwned12_mono_sub klo hsub, keyOwned12_mono_sub khi hsub, vlo, vhi, harcs.mono hsub, ih rest⟩

theorem ReportListOwned12.preserve_fresh {tkAddr lineSet tag tickets} {h : Rows 12}
    {w : Word} {rs : List RecordKeys.Report} {g : ℕ} {row : Fin 12 → Word}
    (hl : ReportListOwned12 tkAddr lineSet tag tickets h w rs) (hg : g ∉ h.keys) :
    ReportListOwned12 tkAddr lineSet tag tickets (h.insert g row) w rs :=
  hl.mono fun i _ rd =>
    (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd

theorem ReportListOwned12.preserve_update {tkAddr lineSet tag tickets} {h : Rows 12}
    {w : Word} {rs : List RecordKeys.Report} {u : ℕ} {row row' : Fin 12 → Word}
    (hl : ReportListOwned12 tkAddr lineSet tag tickets h w rs)
    (hrd : h.lookup u = some row)
    (h11k : row 11 ≠ .nil) (h11a : row 11 ≠ .scalar 1) (h11r : row 11 ≠ .scalar 2) :
    ReportListOwned12 tkAddr lineSet tag tickets (h.insert u row') w rs := by
  induction rs generalizing w with
  | nil => exact hl
  | cons r rs ih =>
    obtain ⟨ptr, rr, uLo, uHi, arcsW, nextW, rfl, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs, rest⟩ := hl
    have hne : ptr ≠ u := by
      intro eq; subst eq; obtain rfl := Option.some.inj (rd.symm.trans hrd); exact h11r r11
    exact ⟨ptr, rr, uLo, uHi, arcsW, nextW, rfl, (Finmap.lookup_insert_of_ne _ hne).trans rd,
      r0, r1, r2, r3, r11, KeyOwned12.preserve_update klo hrd h11k, KeyOwned12.preserve_update khi hrd h11k,
      vlo, vhi, harcs.preserve_update hrd h11k h11a, ih rest⟩

theorem CallCell12.mono {tkAddr lineSet tag tickets} {h k : Rows 12} {row c}
    (hc : CallCell12 tkAddr lineSet tag tickets h row c)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    CallCell12 tkAddr lineSet tag tickets k row c := by
  cases c with
  | erase i => exact hc
  | publish gone rs =>
    obtain ⟨gW, rW, r0, r1, r2, r11, hin, htk, hrep⟩ := hc
    exact ⟨gW, rW, r0, r1, r2, r11, hin, htk.mono hsub, hrep.mono hsub⟩

theorem CallCell12.preserve_update {tkAddr lineSet tag tickets} {h : Rows 12}
    {row : Fin 12 → Word} {c : RecordKeys.Call} {u : ℕ}
    {uRow uRow' : Fin 12 → Word} (hc : CallCell12 tkAddr lineSet tag tickets h row c)
    (hrd : h.lookup u = some uRow)
    (h11k : uRow 11 ≠ .nil) (h11a : uRow 11 ≠ .scalar 1)
    (h11r : uRow 11 ≠ .scalar 2) (h11g : uRow 11 ≠ .scalar 3) :
    CallCell12 tkAddr lineSet tag tickets (h.insert u uRow') row c := by
  cases c with
  | erase i => exact hc
  | publish gone rs =>
    obtain ⟨gW, rW, r0, r1, r2, r11, hin, htk, hrep⟩ := hc
    exact ⟨gW, rW, r0, r1, r2, r11, hin, htk.preserve_update hrd h11g,
      hrep.preserve_update hrd h11k h11a h11r⟩

theorem TkChain12.mono {tkAddr} {h k : Rows 12} {addrs w tailW is}
    (hc : TkChain12 tkAddr h addrs w tailW is)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    TkChain12 tkAddr k addrs w tailW is := by
  induction addrs generalizing w is with
  | nil => cases is <;> exact hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases is with
      | nil => exact hc
      | cons i rest =>
        cases rest with
        | nil =>
          obtain ⟨row, hw, ht, rd, r0, r1, r11⟩ := hc
          exact ⟨row, hw, ht, hsub p row rd, r0, r1, r11⟩
        | cons _ _ => exact hc
    | cons q qs =>
      cases is with
      | nil => exact hc
      | cons i rest =>
        cases rest with
        | nil => exact hc
        | cons j js =>
          obtain ⟨row, hnm, hw, rd, r0, r1, r11, htail⟩ := hc
          exact ⟨row, hnm, hw, hsub p row rd, r0, r1, r11, ih htail⟩

theorem TkChain12.preserve_fresh {tkAddr} {h : Rows 12} {addrs : List ℕ} {w tailW : Word}
    {is : List ℕ} {g : ℕ} {row : Fin 12 → Word}
    (hc : TkChain12 tkAddr h addrs w tailW is) (hg : g ∉ h.keys) :
    TkChain12 tkAddr (h.insert g row) addrs w tailW is :=
  hc.mono fun i _ rd =>
    (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd

theorem TkChain12.snoc {tkAddr} {h : Rows 12} {addrs : List ℕ} {w tailW : Word} {is : List ℕ}
    {g : ℕ} {row : Fin 12 → Word} {i : ℕ}
    (hc : TkChain12 tkAddr h addrs w tailW is)
    (hg : g ∉ h.keys) (hr0 : row 0 = .ptr (tkAddr i)) (hr1 : row 1 = .nil) (hr11 : row 11 = .scalar 3) :
    let h1 := h.insert g row
    match tailW with
    | .ptr tPtr =>
      ∃ tRow, h1.lookup tPtr = some tRow ∧
        TkChain12 tkAddr (h1.insert tPtr (Function.update tRow 1 (.ptr g)))
          (addrs ++ [g]) w (.ptr g) (is ++ [i])
    | _ =>
      addrs = [] ∧ is = [] ∧ w = .nil ∧ tailW = .nil ∧
        TkChain12 tkAddr h1 [g] (.ptr g) (.ptr g) [i] := by
  dsimp only
  induction addrs generalizing w is with
  | nil =>
    cases is with
    | nil =>
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, rfl, rfl, rfl, row, rfl, rfl, Finmap.lookup_insert _, hr0, hr1, hr11⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases is with
      | nil => exact False.elim hc
      | cons i0 rest =>
        cases rest with
        | nil =>
          obtain ⟨r0, hw, rfl, rd, f0, f1, f11⟩ := hc
          have hne : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_of_lookup_eq_some rd)
          refine ⟨r0, (Finmap.lookup_insert_of_ne _ hne).trans rd, ?_⟩
          refine ⟨Function.update r0 1 (.ptr g), by simp [hne], hw, Finmap.lookup_insert _,
            by simp [f0], by simp, by simp [f11], ?_⟩
          exact ⟨row, rfl, rfl, (Finmap.lookup_insert_of_ne _ hne.symm).trans (Finmap.lookup_insert _),
            hr0, hr1, hr11⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases is with
      | nil => exact False.elim hc
      | cons i0 rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons j js =>
          obtain ⟨r0, hnm, hw, rd, f0, f1, f11, htail⟩ := hc
          have hneG : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_of_lookup_eq_some rd)
          rcases htail.tail_info with ⟨habs, _⟩ | ⟨tPtr, _, htw, hmemT, _, _, _⟩
          · cases habs
          · subst htw
            have hneT : p ≠ tPtr := fun eq => hnm (eq ▸ hmemT)
            obtain ⟨tRow, rdT, hrec⟩ := ih htail
            refine ⟨tRow, rdT, ?_⟩
            refine ⟨r0, ?_, hw,
              (Finmap.lookup_insert_of_ne _ hneT).trans ((Finmap.lookup_insert_of_ne _ hneG).trans rd),
              f0, f1, f11, hrec⟩
            intro hm; rcases List.mem_cons.mp hm with rfl | hrest
            · exact hnm (.head _)
            · rcases List.mem_append.mp hrest with h1 | h2
              · exact hnm (.tail _ h1)
              · exact hneG (List.mem_singleton.mp h2)

theorem ArcChain12.mono {tkAddr lineSet tag tickets} {h k : Rows 12} {addrs w tailW arcs}
    (hc : ArcChain12 tkAddr lineSet tag tickets h addrs w tailW arcs)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    ArcChain12 tkAddr lineSet tag tickets k addrs w tailW arcs := by
  induction addrs generalizing w arcs with
  | nil => cases arcs <;> exact hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases arcs with
      | nil => exact hc
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨row, uLo, uHi, hw, ht, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi⟩ := hc
          exact ⟨row, uLo, uHi, hw, ht, hsub p row rd, r0, r1, r2, r3, r11, hin,
            keyOwned12_mono_sub klo hsub, keyOwned12_mono_sub khi hsub, vlo, vhi⟩
        | cons _ _ => exact hc
    | cons q qs =>
      cases arcs with
      | nil => exact hc
      | cons a rest =>
        cases rest with
        | nil => exact hc
        | cons b bs =>
          obtain ⟨row, uLo, uHi, hnm, hw, rd, r0, r1, r2, r3, r11, hin, klo, khi, vlo, vhi, htail⟩ := hc
          exact ⟨row, uLo, uHi, hnm, hw, hsub p row rd, r0, r1, r2, r3, r11, hin,
            keyOwned12_mono_sub klo hsub, keyOwned12_mono_sub khi hsub, vlo, vhi, ih htail⟩

theorem ArcChain12.preserve_fresh {tkAddr lineSet tag tickets} {h : Rows 12}
    {addrs : List ℕ} {w tailW : Word} {arcs : List RecordKeys.Arc} {g : ℕ}
    {row : Fin 12 → Word} (hc : ArcChain12 tkAddr lineSet tag tickets h addrs w tailW arcs)
    (hg : g ∉ h.keys) :
    ArcChain12 tkAddr lineSet tag tickets (h.insert g row) addrs w tailW arcs :=
  hc.mono fun i _ rd =>
    (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd

theorem ArcChain12.snoc {tkAddr lineSet tag tickets} {h : Rows 12} {addrs : List ℕ} {w tailW : Word}
    {arcs : List RecordKeys.Arc} {g uLo uHi : ℕ} {row : Fin 12 → Word} {a : RecordKeys.Arc}
    (hc : ArcChain12 tkAddr lineSet tag tickets h addrs w tailW arcs)
    (hg : g ∉ h.keys)
    (hr0 : row 0 = .ptr (tkAddr a.line.ticket))
    (hr1 : row 1 = .ptr uLo) (hr2 : row 2 = .ptr uHi) (hr3 : row 3 = .nil) (hr11 : row 11 = .scalar 1)
    (hin : a.line.ticket ∈ lineSet)
    (klo : KeyOwned12 tickets h uLo a.lo) (khi : KeyOwned12 tickets h uHi a.hi)
    (vlo : ∀ r ∈ a.lo.origin, r.Valid tag) (vhi : ∀ r ∈ a.hi.origin, r.Valid tag) :
    let h1 := h.insert g row
    match tailW with
    | .ptr tPtr =>
      ∃ tRow, h1.lookup tPtr = some tRow ∧
        ArcChain12 tkAddr lineSet tag tickets (h1.insert tPtr (Function.update tRow 3 (.ptr g)))
          (addrs ++ [g]) w (.ptr g) (arcs ++ [a])
    | _ =>
      addrs = [] ∧ arcs = [] ∧ w = .nil ∧ tailW = .nil ∧
        ArcChain12 tkAddr lineSet tag tickets h1 [g] (.ptr g) (.ptr g) [a] := by
  dsimp only
  have klo1 : KeyOwned12 tickets (h.insert g row) uLo a.lo := KeyOwned12.preserve_fresh klo hg
  have khi1 : KeyOwned12 tickets (h.insert g row) uHi a.hi := KeyOwned12.preserve_fresh khi hg
  induction addrs generalizing w arcs with
  | nil =>
    cases arcs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, rfl, rfl, rfl, row, uLo, uHi, rfl, rfl, Finmap.lookup_insert _,
        hr0, hr1, hr2, hr3, hr11, hin, klo1, khi1, vlo, vhi⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases arcs with
      | nil => exact False.elim hc
      | cons a0 rest =>
        cases rest with
        | nil =>
          obtain ⟨r0, u0Lo, u0Hi, hw, rfl, rd, f0, f1, f2, f3, f11, hin0, k0Lo, k0Hi, v0Lo, v0Hi⟩ := hc
          have hne : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
          have hrd1 : (h.insert g row).lookup p = some r0 := (Finmap.lookup_insert_of_ne _ hne).trans rd
          have h11ne : r0 11 ≠ .nil := by simp [f11]
          refine ⟨r0, hrd1, ?_⟩
          refine ⟨Function.update r0 3 (.ptr g), u0Lo, u0Hi, by simp [hne], hw, Finmap.lookup_insert _,
            by simp [f0], by simp [f1], by simp [f2], by simp, by simp [f11], hin0,
            KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Lo hg) hrd1 h11ne,
            KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Hi hg) hrd1 h11ne, v0Lo, v0Hi, ?_⟩
          exact ⟨row, uLo, uHi, rfl, rfl, (Finmap.lookup_insert_of_ne _ hne.symm).trans (Finmap.lookup_insert _),
            hr0, hr1, hr2, hr3, hr11, hin,
            KeyOwned12.preserve_update klo1 hrd1 h11ne, KeyOwned12.preserve_update khi1 hrd1 h11ne, vlo, vhi⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases arcs with
      | nil => exact False.elim hc
      | cons a0 rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons b bs =>
          obtain ⟨r0, u0Lo, u0Hi, hnm, hw, rd, f0, f1, f2, f3, f11, hin0, k0Lo, k0Hi, v0Lo, v0Hi, htail⟩ := hc
          have hneG : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
          rcases htail.tail_info with ⟨habs, _⟩ | ⟨tPtr, tR0, htw, hmemT, rdT0, _, f11T⟩
          · cases habs
          · subst htw
            have hneT : p ≠ tPtr := fun eq => hnm (eq ▸ hmemT)
            obtain ⟨tRow, rdT, hrec⟩ := ih htail
            have h11ne : tRow 11 ≠ .nil := by
              have hneTG : tPtr ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdT0))
              have : tRow = tR0 := Option.some.inj (rdT.symm.trans ((Finmap.lookup_insert_of_ne _ hneTG).trans rdT0))
              simp [this, f11T]
            refine ⟨tRow, rdT, ?_⟩
            refine ⟨r0, u0Lo, u0Hi, ?_, hw,
              (Finmap.lookup_insert_of_ne _ hneT).trans ((Finmap.lookup_insert_of_ne _ hneG).trans rd),
              f0, f1, f2, f3, f11, hin0,
              KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Lo hg) rdT h11ne,
              KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Hi hg) rdT h11ne, v0Lo, v0Hi, hrec⟩
            intro hm; rcases List.mem_cons.mp hm with rfl | hrest
            · exact hnm (.head _)
            · rcases List.mem_append.mp hrest with h1 | h2
              · exact hnm (.tail _ h1)
              · exact hneG (List.mem_singleton.mp h2)

theorem ReportChain12.mono {tkAddr lineSet tag tickets} {h k : Rows 12} {addrs w tailW rs}
    (hc : ReportChain12 tkAddr lineSet tag tickets h addrs w tailW rs)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    ReportChain12 tkAddr lineSet tag tickets k addrs w tailW rs := by
  induction addrs generalizing w rs with
  | nil => cases rs <;> exact hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases rs with
      | nil => exact hc
      | cons r rest =>
        cases rest with
        | nil =>
          obtain ⟨row, uLo, uHi, arcsW, hw, ht, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs⟩ := hc
          exact ⟨row, uLo, uHi, arcsW, hw, ht, hsub p row rd, r0, r1, r2, r3, r11,
            keyOwned12_mono_sub klo hsub, keyOwned12_mono_sub khi hsub, vlo, vhi, harcs.mono hsub⟩
        | cons _ _ => exact hc
    | cons q qs =>
      cases rs with
      | nil => exact hc
      | cons r rest =>
        cases rest with
        | nil => exact hc
        | cons r' rs' =>
          obtain ⟨row, uLo, uHi, arcsW, hnm, hw, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs, htail⟩ := hc
          exact ⟨row, uLo, uHi, arcsW, hnm, hw, hsub p row rd, r0, r1, r2, r3, r11,
            keyOwned12_mono_sub klo hsub, keyOwned12_mono_sub khi hsub, vlo, vhi, harcs.mono hsub, ih htail⟩

theorem ReportChain12.preserve_update {tkAddr lineSet tag tickets} {h : Rows 12}
    {addrs : List ℕ} {w tailW : Word} {rs : List RecordKeys.Report} {u : ℕ}
    {row row' : Fin 12 → Word} (hc : ReportChain12 tkAddr lineSet tag tickets h addrs w tailW rs)
    (hrd : h.lookup u = some row)
    (h11k : row 11 ≠ .nil) (h11a : row 11 ≠ .scalar 1) (h11r : row 11 ≠ .scalar 2) :
    ReportChain12 tkAddr lineSet tag tickets (h.insert u row') addrs w tailW rs := by
  induction addrs generalizing w rs with
  | nil => cases rs <;> exact hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases rs with
      | nil => exact hc
      | cons r rest =>
        cases rest with
        | nil =>
          obtain ⟨rr, uLo, uHi, arcsW, hw, ht, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs⟩ := hc
          have hne : p ≠ u := by
            intro eq; subst eq; obtain rfl := Option.some.inj (rd.symm.trans hrd); exact h11r r11
          exact ⟨rr, uLo, uHi, arcsW, hw, ht, (Finmap.lookup_insert_of_ne _ hne).trans rd,
            r0, r1, r2, r3, r11, KeyOwned12.preserve_update klo hrd h11k, KeyOwned12.preserve_update khi hrd h11k,
            vlo, vhi, harcs.preserve_update hrd h11k h11a⟩
        | cons _ _ => exact hc
    | cons q qs =>
      cases rs with
      | nil => exact hc
      | cons r rest =>
        cases rest with
        | nil => exact hc
        | cons r' rs' =>
          obtain ⟨rr, uLo, uHi, arcsW, hnm, hw, rd, r0, r1, r2, r3, r11, klo, khi, vlo, vhi, harcs, htail⟩ := hc
          have hne : p ≠ u := by
            intro eq; subst eq; obtain rfl := Option.some.inj (rd.symm.trans hrd); exact h11r r11
          exact ⟨rr, uLo, uHi, arcsW, hnm, hw, (Finmap.lookup_insert_of_ne _ hne).trans rd,
            r0, r1, r2, r3, r11, KeyOwned12.preserve_update klo hrd h11k, KeyOwned12.preserve_update khi hrd h11k,
            vlo, vhi, harcs.preserve_update hrd h11k h11a, ih htail⟩

theorem ReportChain12.preserve_fresh {tkAddr lineSet tag tickets} {h : Rows 12}
    {addrs : List ℕ} {w tailW : Word} {rs : List RecordKeys.Report} {g : ℕ}
    {row : Fin 12 → Word} (hc : ReportChain12 tkAddr lineSet tag tickets h addrs w tailW rs)
    (hg : g ∉ h.keys) :
    ReportChain12 tkAddr lineSet tag tickets (h.insert g row) addrs w tailW rs :=
  hc.mono fun i _ rd =>
    (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd

theorem ReportChain12.snoc {tkAddr lineSet tag tickets} {h : Rows 12} {addrs : List ℕ} {w tailW : Word}
    {rs : List RecordKeys.Report} {g uLo uHi : ℕ} {arcsW : Word} {row : Fin 12 → Word}
    {r : RecordKeys.Report}
    (hc : ReportChain12 tkAddr lineSet tag tickets h addrs w tailW rs)
    (hg : g ∉ h.keys)
    (hr0 : row 0 = .ptr uLo) (hr1 : row 1 = .ptr uHi) (hr2 : row 2 = arcsW)
    (hr3 : row 3 = .nil) (hr11 : row 11 = .scalar 2)
    (klo : KeyOwned12 tickets h uLo r.lo) (khi : KeyOwned12 tickets h uHi r.hi)
    (vlo : ∀ q ∈ r.lo.origin, q.Valid tag) (vhi : ∀ q ∈ r.hi.origin, q.Valid tag)
    (harcs : ArcListOwned12 tkAddr lineSet tag tickets h arcsW r.arcs) :
    let h1 := h.insert g row
    match tailW with
    | .ptr tPtr =>
      ∃ tRow, h1.lookup tPtr = some tRow ∧
        ReportChain12 tkAddr lineSet tag tickets (h1.insert tPtr (Function.update tRow 3 (.ptr g)))
          (addrs ++ [g]) w (.ptr g) (rs ++ [r])
    | _ =>
      addrs = [] ∧ rs = [] ∧ w = .nil ∧ tailW = .nil ∧
        ReportChain12 tkAddr lineSet tag tickets h1 [g] (.ptr g) (.ptr g) [r] := by
  dsimp only
  have klo1 := KeyOwned12.preserve_fresh (row := row) klo hg
  have khi1 := KeyOwned12.preserve_fresh (row := row) khi hg
  have harcs1 := harcs.preserve_fresh (row := row) hg
  induction addrs generalizing w rs with
  | nil =>
    cases rs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, rfl, rfl, rfl, row, uLo, uHi, arcsW, rfl, rfl, Finmap.lookup_insert _,
        hr0, hr1, hr2, hr3, hr11, klo1, khi1, vlo, vhi, harcs1⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases rs with
      | nil => exact False.elim hc
      | cons r0 rest =>
        cases rest with
        | nil =>
          obtain ⟨rr, u0Lo, u0Hi, a0W, hw, rfl, rd, f0, f1, f2, f3, f11, k0Lo, k0Hi, v0Lo, v0Hi, ha0⟩ := hc
          have hne : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
          have hrd1 : (h.insert g row).lookup p = some rr := (Finmap.lookup_insert_of_ne _ hne).trans rd
          have h11k : rr 11 ≠ .nil := by simp [f11]
          have h11a : rr 11 ≠ .scalar 1 := by rw [f11]; intro h; have := Word.scalar.inj h; norm_num at this
          refine ⟨rr, hrd1, ?_⟩
          refine ⟨Function.update rr 3 (.ptr g), u0Lo, u0Hi, a0W, by simp [hne], hw, Finmap.lookup_insert _,
            by simp [f0], by simp [f1], by simp [f2], by simp, by simp [f11],
            KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Lo hg) hrd1 h11k,
            KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Hi hg) hrd1 h11k, v0Lo, v0Hi,
            (ha0.preserve_fresh hg).preserve_update hrd1 h11k h11a, ?_⟩
          exact ⟨row, uLo, uHi, arcsW, rfl, rfl,
            (Finmap.lookup_insert_of_ne _ hne.symm).trans (Finmap.lookup_insert _),
            hr0, hr1, hr2, hr3, hr11,
            KeyOwned12.preserve_update klo1 hrd1 h11k, KeyOwned12.preserve_update khi1 hrd1 h11k, vlo, vhi,
            harcs1.preserve_update hrd1 h11k h11a⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases rs with
      | nil => exact False.elim hc
      | cons r0 rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons r' rs' =>
          obtain ⟨rr, u0Lo, u0Hi, a0W, hnm, hw, rd, f0, f1, f2, f3, f11, k0Lo, k0Hi, v0Lo, v0Hi, ha0, htail⟩ := hc
          have hneG : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
          rcases htail.tail_info with ⟨habs, _⟩ | ⟨tPtr, tR0, htw, hmemT, rdT0, _, f11T⟩
          · cases habs
          · subst htw
            have hneT : p ≠ tPtr := fun eq => hnm (eq ▸ hmemT)
            obtain ⟨tRow, rdT, hrec⟩ := ih htail
            have hneTG : tPtr ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdT0))
            have htEq : tRow = tR0 :=
              Option.some.inj (rdT.symm.trans ((Finmap.lookup_insert_of_ne _ hneTG).trans rdT0))
            have h11k : tRow 11 ≠ .nil := by simp [htEq, f11T]
            have h11a : tRow 11 ≠ .scalar 1 := by rw [htEq, f11T]; intro h; have := Word.scalar.inj h; norm_num at this
            refine ⟨tRow, rdT, ?_⟩
            refine ⟨rr, u0Lo, u0Hi, a0W, ?_, hw,
              (Finmap.lookup_insert_of_ne _ hneT).trans ((Finmap.lookup_insert_of_ne _ hneG).trans rd),
              f0, f1, f2, f3, f11,
              KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Lo hg) rdT h11k,
              KeyOwned12.preserve_update (KeyOwned12.preserve_fresh k0Hi hg) rdT h11k, v0Lo, v0Hi,
              (ha0.preserve_fresh hg).preserve_update rdT h11k h11a, hrec⟩
            intro hm; rcases List.mem_cons.mp hm with rfl | hrest
            · exact hnm (.head _)
            · rcases List.mem_append.mp hrest with h1 | h2
              · exact hnm (.tail _ h1)
              · exact hneG (List.mem_singleton.mp h2)

theorem CallChain12.mono {tkAddr lineSet tag tickets} {h k : Rows 12} {addrs w tailW cs}
    (hc : CallChain12 tkAddr lineSet tag tickets h addrs w tailW cs)
    (hsub : ∀ i r, h.lookup i = some r → k.lookup i = some r) :
    CallChain12 tkAddr lineSet tag tickets k addrs w tailW cs := by
  induction addrs generalizing w cs with
  | nil => cases cs <;> exact hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases cs with
      | nil => exact hc
      | cons c rest =>
        cases rest with
        | nil =>
          obtain ⟨row, hw, ht, rd, r3, hcell⟩ := hc
          exact ⟨row, hw, ht, hsub p row rd, r3, hcell.mono hsub⟩
        | cons _ _ => exact hc
    | cons q qs =>
      cases cs with
      | nil => exact hc
      | cons c rest =>
        cases rest with
        | nil => exact hc
        | cons c' cs' =>
          obtain ⟨row, hnm, hw, rd, r3, hcell, htail⟩ := hc
          exact ⟨row, hnm, hw, hsub p row rd, r3, hcell.mono hsub, ih htail⟩

theorem CallChain12.preserve_fresh {tkAddr lineSet tag tickets} {h : Rows 12}
    {addrs : List ℕ} {w tailW : Word} {cs : List RecordKeys.Call} {g : ℕ}
    {row : Fin 12 → Word} (hc : CallChain12 tkAddr lineSet tag tickets h addrs w tailW cs)
    (hg : g ∉ h.keys) :
    CallChain12 tkAddr lineSet tag tickets (h.insert g row) addrs w tailW cs :=
  hc.mono fun i _ rd =>
    (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd

theorem CallChain12.preserve_update {tkAddr lineSet tag tickets} {h : Rows 12}
    {addrs : List ℕ} {w tailW : Word} {cs : List RecordKeys.Call} {u : ℕ}
    {uRow uRow' : Fin 12 → Word} (hc : CallChain12 tkAddr lineSet tag tickets h addrs w tailW cs)
    (hrd : h.lookup u = some uRow)
    (h11k : uRow 11 ≠ .nil) (h11a : uRow 11 ≠ .scalar 1)
    (h11r : uRow 11 ≠ .scalar 2) (h11g : uRow 11 ≠ .scalar 3) (h11c : uRow 11 ≠ .scalar 4) :
    CallChain12 tkAddr lineSet tag tickets (h.insert u uRow') addrs w tailW cs := by
  induction addrs generalizing w cs with
  | nil => cases cs <;> exact hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases cs with
      | nil => exact hc
      | cons c rest =>
        cases rest with
        | nil =>
          obtain ⟨row, hw, ht, rd, r3, hcell⟩ := hc
          have h11 : row 11 = .scalar 4 := by
            cases c with | erase _ => exact hcell.2.2.2 | publish _ _ => exact hcell.choose_spec.choose_spec.2.2.2.1
          have hne : p ≠ u := by
            intro eq; subst eq; obtain rfl := Option.some.inj (rd.symm.trans hrd); exact h11c h11
          exact ⟨row, hw, ht, (Finmap.lookup_insert_of_ne _ hne).trans rd, r3,
            hcell.preserve_update hrd h11k h11a h11r h11g⟩
        | cons _ _ => exact hc
    | cons q qs =>
      cases cs with
      | nil => exact hc
      | cons c rest =>
        cases rest with
        | nil => exact hc
        | cons c' cs' =>
          obtain ⟨row, hnm, hw, rd, r3, hcell, htail⟩ := hc
          have h11 : row 11 = .scalar 4 := by
            cases c with | erase _ => exact hcell.2.2.2 | publish _ _ => exact hcell.choose_spec.choose_spec.2.2.2.1
          have hne : p ≠ u := by
            intro eq; subst eq; obtain rfl := Option.some.inj (rd.symm.trans hrd); exact h11c h11
          exact ⟨row, hnm, hw, (Finmap.lookup_insert_of_ne _ hne).trans rd, r3,
            hcell.preserve_update hrd h11k h11a h11r h11g, ih htail⟩

theorem CallChain12.snoc {tkAddr lineSet tag tickets} {h : Rows 12} {addrs : List ℕ} {w tailW : Word}
    {cs : List RecordKeys.Call} {g : ℕ} {row : Fin 12 → Word} {c : RecordKeys.Call}
    (hc : CallChain12 tkAddr lineSet tag tickets h addrs w tailW cs)
    (hg : g ∉ h.keys) (hr3 : row 3 = .nil)
    (hcell : CallCell12 tkAddr lineSet tag tickets h row c) :
    let h1 := h.insert g row
    match tailW with
    | .ptr tPtr =>
      ∃ tRow, h1.lookup tPtr = some tRow ∧
        CallChain12 tkAddr lineSet tag tickets (h1.insert tPtr (Function.update tRow 3 (.ptr g)))
          (addrs ++ [g]) w (.ptr g) (cs ++ [c])
    | _ =>
      addrs = [] ∧ cs = [] ∧ w = .nil ∧ tailW = .nil ∧
        CallChain12 tkAddr lineSet tag tickets h1 [g] (.ptr g) (.ptr g) [c] := by
  dsimp only
  have hcell1 : CallCell12 tkAddr lineSet tag tickets (h.insert g row) row c :=
    hcell.mono fun i r rd =>
      (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))).trans rd
  induction addrs generalizing w cs with
  | nil =>
    cases cs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, rfl, rfl, rfl, row, rfl, rfl, Finmap.lookup_insert _, hr3, hcell1⟩
    | cons _ _ => exact False.elim hc
  | cons p ps ih =>
    cases ps with
    | nil =>
      cases cs with
      | nil => exact False.elim hc
      | cons c0 rest =>
        cases rest with
        | nil =>
          obtain ⟨r0, hw, rfl, rd, f3, hcell0⟩ := hc
          have hne : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
          have hrd1 : (h.insert g row).lookup p = some r0 := (Finmap.lookup_insert_of_ne _ hne).trans rd
          have h11 : r0 11 = .scalar 4 := by
            cases c0 with | erase _ => exact hcell0.2.2.2 | publish _ _ => exact hcell0.choose_spec.choose_spec.2.2.2.1
          have h11k : r0 11 ≠ .nil := by simp [h11]
          have h11a : r0 11 ≠ .scalar 1 := by rw [h11]; intro h; have := Word.scalar.inj h; norm_num at this
          have h11r : r0 11 ≠ .scalar 2 := by rw [h11]; intro h; have := Word.scalar.inj h; norm_num at this
          have h11g : r0 11 ≠ .scalar 3 := by rw [h11]; intro h; have := Word.scalar.inj h; norm_num at this
          have hcell0' : CallCell12 tkAddr lineSet tag tickets (h.insert g row) r0 c0 :=
            hcell0.mono fun i r rd' =>
              (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd')))).trans rd'
          have hcell0U : CallCell12 tkAddr lineSet tag tickets
              ((h.insert g row).insert p (Function.update r0 3 (.ptr g))) (Function.update r0 3 (.ptr g)) c0 := by
            have base := hcell0'.preserve_update (uRow' := Function.update r0 3 (.ptr g)) hrd1 h11k h11a h11r h11g
            cases c0 with
            | erase i =>
              obtain ⟨a0, a1, a2, a3⟩ := base
              exact ⟨by simp [a0], by simp [a1], a2, by simp [a3]⟩
            | publish gone rs =>
              obtain ⟨gW, rW, a0, a1, a2, a11, hin, htk, hrep⟩ := base
              exact ⟨gW, rW, by simp [a0], by simp [a1], by simp [a2], by simp [a11], hin, htk, hrep⟩
          refine ⟨r0, hrd1, ?_⟩
          refine ⟨Function.update r0 3 (.ptr g), by simp [hne], hw, Finmap.lookup_insert _, by simp, hcell0U, ?_⟩
          exact ⟨row, rfl, rfl, (Finmap.lookup_insert_of_ne _ hne.symm).trans (Finmap.lookup_insert _),
            hr3, hcell1.preserve_update hrd1 h11k h11a h11r h11g⟩
        | cons _ _ => exact False.elim hc
    | cons q qs =>
      cases cs with
      | nil => exact False.elim hc
      | cons c0 rest =>
        cases rest with
        | nil => exact False.elim hc
        | cons c' cs' =>
          obtain ⟨r0, hnm, hw, rd, f3, hcell0, htail⟩ := hc
          have hneG : p ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
          rcases htail.tail_info with ⟨habs, _⟩ | ⟨tPtr, tR0, htw, hmemT, rdT0, _, f11T⟩
          · cases habs
          · subst htw
            have hneT : p ≠ tPtr := fun eq => hnm (eq ▸ hmemT)
            obtain ⟨tRow, rdT, hrec⟩ := ih htail
            have hneTG : tPtr ≠ g := fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdT0))
            have htEq : tRow = tR0 :=
              Option.some.inj (rdT.symm.trans ((Finmap.lookup_insert_of_ne _ hneTG).trans rdT0))
            have h11k : tRow 11 ≠ .nil := by simp [htEq, f11T]
            have h11a : tRow 11 ≠ .scalar 1 := by rw [htEq, f11T]; intro h; have := Word.scalar.inj h; norm_num at this
            have h11r : tRow 11 ≠ .scalar 2 := by rw [htEq, f11T]; intro h; have := Word.scalar.inj h; norm_num at this
            have h11g : tRow 11 ≠ .scalar 3 := by rw [htEq, f11T]; intro h; have := Word.scalar.inj h; norm_num at this
            have hcell0' : CallCell12 tkAddr lineSet tag tickets (h.insert g row) r0 c0 :=
              hcell0.mono fun i r rd' =>
                (Finmap.lookup_insert_of_ne _ (show i ≠ g from fun eq => hg (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd')))).trans rd'
            refine ⟨tRow, rdT, ?_⟩
            refine ⟨r0, ?_, hw,
              (Finmap.lookup_insert_of_ne _ hneT).trans ((Finmap.lookup_insert_of_ne _ hneG).trans rd),
              f3, hcell0'.preserve_update rdT h11k h11a h11r h11g, hrec⟩
            intro hm; rcases List.mem_cons.mp hm with rfl | hrest
            · exact hnm (.head _)
            · rcases List.mem_append.mp hrest with h1 | h2
              · exact hnm (.tail _ h1)
              · exact hneG (List.mem_singleton.mp h2)

end Predicates

/-! ### 4. Key Builders (`buildSentinelKey12`, `buildEdgeKey12`, `buildLowerKey12`, `buildUpperKey12`) -/

section KeyBuilders

private theorem exec_seq {R F : ℕ} {a b : Script R F} {s m t : PointerMachine.Store R F}
    (ha : a.exec s = some m) (hb : b.exec m = some t) : (Script.seq a b).exec s = some t := by
  simp [Script.exec, ha, hb]

/-- Allocate a sentinel key row (`.zero`, `.bottom`, `.top`) in `dst`, chained on field `10`
onto `rAr` (and updating `rAr := dst`). -/
def buildSentinelKey12 {R : ℕ} (dst rAr tmp : Fin R) (k : RecordKeys.Key) : Routine R 12 :=
  let init : Script R 12 := ops [
    .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
    .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
    .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp,
    .write dst 10 rAr, .assignment (.copy dst rAr)]
  .seq tmp (Barrier.allocReg dst) (init.code tmp)

theorem buildSentinelKey12_runs {R : ℕ} {dst rAr tmp : Fin R}
    (hDA : dst ≠ rAr) (hDT : dst ≠ tmp) (hAT : rAr ≠ tmp)
    (k : RecordKeys.Key) (hsent : match k with | .crossing .. => False | _ => True)
    (s : PointerMachine.Store R 12) {tickets callRows frame : Rows 12} {order : List ℕ}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (hp : CallPool12 tickets callRows (s.reg rAr) order) :
    let g := s.heap.keys.sup Nat.succ
    ∃ t row, (buildSentinelKey12 dst rAr tmp k).Runs s t 20 (s.size + 1) ∧
      g ∉ callRows.keys ∧ g ∉ frame.keys ∧
      t.heap = callRows.insert g row ∪ frame ∧ (callRows.insert g row).Disjoint frame ∧
      t.reg dst = .ptr g ∧ t.reg rAr = .ptr g ∧
      CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) ∧
      KeyOwned12 tickets (callRows.insert g row) g k ∧
      (∀ r : Fin R, r ≠ dst → r ≠ rAr → r ≠ tmp → t.reg r = s.reg r) := by
  dsimp only
  let g := s.heap.keys.sup Nat.succ
  have hfresh : g ∉ s.heap.keys := fresh_notMem s.heap
  have hgC : g ∉ callRows.keys := fun m => hfresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
  have hgF : g ∉ frame.keys := fun m => hfresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let s1 : PointerMachine.Store R 12 := ⟨Function.update s.reg dst (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s dst
  let row : Fin 12 → Word :=
    Function.update
      (Function.update
        (Function.update
          (Function.update (fun _ => .nil) 0 (.scalar (Entry.tag k).val))
          4 (.scalar (QueryPageMachine.endpoint k).num))
        5 (.scalar (QueryPageMachine.endpoint k).den))
      10 (s.reg rAr)
  let t : PointerMachine.Store R 12 :=
    ⟨Function.update (Function.update s1.reg tmp (.scalar (QueryPageMachine.endpoint k).den)) rAr (.ptr g),
      s.heap.insert g row⟩
  have hins : s1.heap.insert g row = s.heap.insert g row := by
    apply Finmap.ext_lookup; intro i
    by_cases eq : i = g
    · subst eq; simp
    · simp [s1, Finmap.lookup_insert_of_ne _ eq]
  have hs1D : s1.reg dst = .ptr g := Function.update_self ..
  have hs1A : s1.reg rAr = s.reg rAr := Function.update_of_ne (Ne.symm hDA) ..
  have hs1Lk : s1.heap.lookup g = some (fun _ => .nil) := Finmap.lookup_insert _
  have hev : (ops [
      .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp,
      .write dst 10 rAr, .assignment (.copy dst rAr)] : Script R 12).exec s1 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1D, hs1A, hs1Lk,
      Function.update_of_ne hDT, Function.update_of_ne hAT, t, row, hins]
  have step2 := ((ops [
      .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp,
      .write dst 10 rAr, .assignment (.copy dst rAr)] : Script R 12).sound tmp hev).1
  have hcost : (ops [
      .assignment (.constant (Entry.tag k).val tmp), .write dst 0 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).num tmp), .write dst 4 tmp,
      .assignment (.constant (QueryPageMachine.endpoint k).den tmp), .write dst 5 tmp,
      .write dst 10 rAr, .assignment (.copy dst rAr)] : Script R 12).cost = 16 := by
    simp [ops, Script.cost]
  have hs1Sz : s1.size = s.size + 1 := by
    change (s.heap.insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert g (fun _ => .nil)).keys = insert g s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hfresh]
  have hrun : (buildSentinelKey12 dst rAr tmp k).Runs s t _ _ := Routine.seq_runs tmp step1 step2
  have hheap' : t.heap = callRows.insert g row ∪ frame := by
    change s.heap.insert g row = _
    rw [hheap, rows_insert_union (fun m => hgF (Finmap.mem_keys.mpr m))]
  have hdis' : (callRows.insert g row).Disjoint frame :=
    rows_disjoint_insert_left hdis (fun m => hgF (Finmap.mem_keys.mpr m))
  have hpool' : CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) := by
    refine hp.pushFresh hgC (by simp [row]) fun f a hptr => ?_
    fin_cases f <;> simp [row] at hptr
  have hkey : KeyOwned12 tickets (callRows.insert g row) g k := by
    refine ⟨row, Finmap.lookup_insert _, by simp [row], by simp [row], by simp [row], by simp [row],
      by simp [row], by simp [row], by simp [row], by simp [row], by simp [row], ?_⟩
    cases k with
    | zero | bottom | top => simp [row]
    | crossing _ _ _ => exact False.elim hsent
  refine ⟨t, row, hrun.mono (by rw [hcost]; omega) (by rw [hs1Sz]; omega),
    hgC, hgF, hheap', hdis',
    (Function.update_of_ne hDA ..).trans ((Function.update_of_ne hDT ..).trans hs1D),
    Function.update_self .., hpool', hkey, fun r hrD hrA hrT => ?_⟩
  change Function.update (Function.update (Function.update s.reg dst (.ptr g)) tmp _) rAr _ r = s.reg r
  rw [Function.update_of_ne hrA, Function.update_of_ne hrT, Function.update_of_ne hrD]

/-- Allocate a `KeyOwned12` row for `RecordKeys.Key.edge a b` into `dst`, chained on field `10`
onto `rAr` (and updating `rAr := dst`). Compares `a.x` vs `b.x`, writes tag `0`, crossing ticket
ptrs `1, 2`, cached homogeneous endpoint `4, 5`, and arena link `10`. -/
def buildEdgeKey12 {R : ℕ} (rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5 : Fin R) : Routine R 12 :=
  let writeCross (pLo pHi : Fin R) : Script R 12 :=
    let absDy : Script R 12 :=
      .branch (.less rT2 rT4) (assign (.arithmetic .sub rT4 rT2 rT5)) (assign (.copy rT2 rT5))
    .seq (ops [
        .read pLo 0 rT0, .read pLo 1 rT1,
        .read pHi 0 rT2, .read pHi 1 rT3,
        .assignment (.arithmetic .sub rT2 rT0 rT0),
        .assignment (.arithmetic .sub rT3 rT1 rT2),
        .assignment (.constant 0 rT4)])
      (.seq absDy (ops [
        .assignment (.arithmetic .add rT0 rT5 rT0),
        .assignment (.constant 3 rT1),
        .write dst 0 rT1, .write dst 1 pLo, .write dst 2 pHi,
        .write dst 4 rT2, .write dst 5 rT0,
        .write dst 10 rAr, .assignment (.copy dst rAr)]))
  let writeZero : Script R 12 := ops [
    .assignment (.constant 0 rT0), .write dst 0 rT0,
    .write dst 4 rT0,
    .assignment (.constant 1 rT0), .write dst 5 rT0,
    .write dst 10 rAr, .assignment (.copy dst rAr)]
  let body : Script R 12 :=
    .seq (ops [.read rP 0 rT0, .read rQ 0 rT1])
      (.branch (.less rT0 rT1) (writeCross rP rQ)
        (.branch (.less rT1 rT0) (writeCross rQ rP) writeZero))
  .seq rT5 (Barrier.allocReg dst) (body.code rT5)

theorem buildEdgeKey12_runs {R : ℕ} {rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5 : Fin R}
    (hdist : [rP, rQ, dst, rAr, rT0, rT1, rT2, rT3, rT4, rT5].Nodup)
    (s : PointerMachine.Store R 12) {tickets callRows frame : Rows 12} {order : List ℕ}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (htkSub : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (hp : CallPool12 tickets callRows (s.reg rAr) order)
    {pa pb : ℕ} {a b : RecordKeys.Row}
    (hpa : PointAt12 tickets pa a) (hpb : PointAt12 tickets pb b)
    (hrp : s.reg rP = .ptr pa) (hrq : s.reg rQ = .ptr pb) :
    let g := s.heap.keys.sup Nat.succ
    ∃ t row, (buildEdgeKey12 rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5).Runs s t 50 (s.size + 1) ∧
      g ∉ callRows.keys ∧ g ∉ frame.keys ∧
      t.heap = callRows.insert g row ∪ frame ∧ (callRows.insert g row).Disjoint frame ∧
      t.reg dst = .ptr g ∧ t.reg rAr = .ptr g ∧
      CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) ∧
      KeyOwned12 tickets (callRows.insert g row) g (RecordKeys.Key.edge a b) ∧
      (∀ r : Fin R, r ≠ dst → r ≠ rAr → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
        t.reg r = s.reg r) := by
  dsimp only
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨_, hPD, hPA, hP0, hP1, hP2, hP3, hP4, hP5⟩,
    ⟨hQD, hQA, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5⟩,
    ⟨hDA, hD0, hD1, hD2, hD3, hD4, hD5⟩,
    ⟨hA0, hA1, hA2, hA3, hA4, hA5⟩,
    ⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩,
    ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩ := hdist
  let g := s.heap.keys.sup Nat.succ
  have hfresh : g ∉ s.heap.keys := fresh_notMem s.heap
  have hgC : g ∉ callRows.keys := fun m => hfresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
  have hgF : g ∉ frame.keys := fun m => hfresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  have hpaS : PointAt12 s.heap pa a := hpa.mono (by
    obtain ⟨r, rd, _⟩ := hpa
    have hfr := htkSub pa r rd
    have hnc : pa ∉ callRows := fun m => hdis pa m (Finmap.mem_of_lookup_eq_some hfr)
    rw [rd, hheap, Finmap.lookup_union_right hnc, hfr])
  have hpbS : PointAt12 s.heap pb b := hpb.mono (by
    obtain ⟨r, rd, _⟩ := hpb
    have hfr := htkSub pb r rd
    have hnc : pb ∉ callRows := fun m => hdis pb m (Finmap.mem_of_lookup_eq_some hfr)
    rw [rd, hheap, Finmap.lookup_union_right hnc, hfr])
  have ⟨rowA, rdA, ha0, ha1, _⟩ := hpaS
  have ⟨rowB, rdB, hb0, hb1, _⟩ := hpbS
  have hneA : pa ≠ g := fun eq => hfresh (eq ▸ Finmap.mem_of_lookup_eq_some rdA)
  have hneB : pb ≠ g := fun eq => hfresh (eq ▸ Finmap.mem_of_lookup_eq_some rdB)
  have hpaTk : pa ∈ tickets.keys := by obtain ⟨_, rd, _⟩ := hpa; exact Finmap.mem_of_lookup_eq_some rd
  have hpbTk : pb ∈ tickets.keys := by obtain ⟨_, rd, _⟩ := hpb; exact Finmap.mem_of_lookup_eq_some rd
  let s1 : PointerMachine.Store R 12 := ⟨Function.update s.reg dst (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s dst
  have hs1Sz : s1.size = s.size + 1 := by
    change (s.heap.insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert g (fun _ => .nil)).keys = insert g s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hfresh]
  have hs1P : s1.reg rP = .ptr pa := (Function.update_of_ne hPD ..).trans hrp
  have hs1Q : s1.reg rQ = .ptr pb := (Function.update_of_ne hQD ..).trans hrq
  have hs1D : s1.reg dst = .ptr g := Function.update_self ..
  have hs1A : s1.reg rAr = s.reg rAr := Function.update_of_ne (Ne.symm hDA) ..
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
      PointAt12 tickets uLo xLo → PointAt12 tickets uHi xHi →
      PointAt12 s.heap uLo xLo → PointAt12 s.heap uHi xHi →
      uLo ∈ tickets.keys → uHi ∈ tickets.keys →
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
            .write dst 4 rT2, .write dst 5 rT0,
            .write dst 10 rAr, .assignment (.copy dst rAr)])) : Script R 12).exec s2 = some t ∧
        t.heap = s.heap.insert g row ∧ t.reg dst = .ptr g ∧ t.reg rAr = .ptr g ∧
        CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) ∧
        KeyOwned12 tickets (callRows.insert g row) g (.crossing xLo xHi hlt) ∧
        (∀ r : Fin R, r ≠ dst → r ≠ rAr → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
          t.reg r = s.reg r) := by
    intro pLo pHi uLo uHi xLo xHi hlt hL0 hL1 hL2 hL3 hL4 hL5 hH0 hH1 hH2 hH3 hH4 hH5
      hpLo hpHi hptLoT hptHiT hptLoS hptHiS huLoTk huHiTk hneLo hneHi
    have ⟨rLo, rdLo, hl0, hl1, _⟩ := hptLoS
    have ⟨rHi, rdHi, hh0, hh1, _⟩ := hptHiS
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
        simp only [m1, Store.put]; congr 1; funext r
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
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
        (fun _ => .nil) 0 (.scalar 3)) 1 (.ptr uLo)) 2 (.ptr uHi)) 4 (.scalar dy))
        5 (.scalar (dx + |dy|))) 10 (s.reg rAr)
    let t : PointerMachine.Store R 12 :=
      ⟨(((m2.put rT0 (.scalar (dx + |dy|))).put rT1 (.scalar 3)).put rAr (.ptr g)).reg, s.heap.insert g row⟩
    have hins : m2.heap.insert g row = s.heap.insert g row := by
      apply Finmap.ext_lookup; intro i
      by_cases hi : i = g
      · subst hi; simp
      · simp [m2, m1, s2, s1, Store.put, Finmap.lookup_insert_of_ne _ hi]
    have hm2D : m2.reg dst = .ptr g := by
      simp [m2, m1, s2, Store.put, Function.update_of_ne hD5, Function.update_of_ne hD4,
        Function.update_of_ne hD3, Function.update_of_ne hD2, Function.update_of_ne hD1,
        Function.update_of_ne hD0, hs1D]
    have hm2A : m2.reg rAr = s.reg rAr := by
      simp [m2, m1, s2, Store.put, Function.update_of_ne hA5, Function.update_of_ne hA4,
        Function.update_of_ne hA3, Function.update_of_ne hA2, Function.update_of_ne hA1,
        Function.update_of_ne hA0, hs1A]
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
        .write dst 4 rT2, .write dst 5 rT0,
        .write dst 10 rAr, .assignment (.copy dst rAr)] : Script R 12).exec m2 = some t := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
        hm20, hm25, hm2D, hm2A, hm2Lo, hm2Hi, hm22, hm2Lk,
        Function.update_of_ne hD0, Function.update_of_ne hD1, Function.update_of_ne hA0,
        Function.update_of_ne hA1, Function.update_of_ne hL0, Function.update_of_ne hL1,
        Function.update_of_ne hH0, Function.update_of_ne hH1, Function.update_of_ne h01,
        Function.update_of_ne (Ne.symm h12), Function.update_of_ne (Ne.symm h02),
        t, row, hins]
    have hpool' : CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) := by
      refine hp.pushFresh hgC (by simp [row]) fun f a hptr => ?_
      fin_cases f <;> simp [row] at hptr
      · subst hptr; exact Finset.mem_union_right _ huLoTk
      · subst hptr; exact Finset.mem_union_right _ huHiTk
    refine ⟨t, row, exec_seq hm1 (exec_seq hm2 hm3), rfl, ?_, Function.update_self .., hpool', ?_, ?_⟩
    · simp [t, Store.put, Function.update_of_ne hDA, Function.update_of_ne hD1, Function.update_of_ne hD0, hm2D]
    · refine ⟨row, Finmap.lookup_insert _, by simp [row, Entry.tag], by simp [row],
        by simp [row, QueryPageMachine.endpoint, QueryPageMachine.bounded, Ratio.contact, dy],
        by simp [row, QueryPageMachine.endpoint, QueryPageMachine.bounded, Ratio.contact, dx, dy],
        by simp [row], by simp [row], by simp [row], by simp [row], by simp [row],
        ⟨uLo, uHi, by simp [row], by simp [row], hptLoT, hptHiT⟩⟩
    · intro r hD hA h0 h1 h2 h3 h4 h5
      simp [t, m2, m1, s2, s1, Store.put, Function.update_of_ne hD, Function.update_of_ne hA,
        Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5]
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
            .write dst 4 rT2, .write dst 5 rT0,
            .write dst 10 rAr, .assignment (.copy dst rAr)])))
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
              .write dst 4 rT2, .write dst 5 rT0,
              .write dst 10 rAr, .assignment (.copy dst rAr)])))
          (ops [
            .assignment (.constant 0 rT0), .write dst 0 rT0,
            .write dst 4 rT0,
            .assignment (.constant 1 rT0), .write dst 5 rT0,
            .write dst 10 rAr, .assignment (.copy dst rAr)])))
  have hcost : body.cost ≤ 47 := by simp [body, ops, assign, Script.cost]
  have hs2P : s2.reg rP = .ptr pa := by
    simp [s2, Store.put, Function.update_of_ne hP1, Function.update_of_ne hP0, hs1P]
  have hs2Q : s2.reg rQ = .ptr pb := by
    simp [s2, Store.put, Function.update_of_ne hQ1, Function.update_of_ne hQ0, hs1Q]
  have hdisIns : ∀ row, (callRows.insert g row).Disjoint frame := fun _ =>
    rows_disjoint_insert_left hdis (fun m => hgF (Finmap.mem_keys.mpr m))
  have hheapIns : ∀ row, s.heap.insert g row = callRows.insert g row ∪ frame := fun row => by
    rw [hheap, rows_insert_union (fun m => hgF (Finmap.mem_keys.mpr m))]
  by_cases hlt1 : a.point.1 < b.point.1
  · obtain ⟨t, row, hevB, hth, htD, htA, hpool', hko, htKeep⟩ :=
      hcross rP rQ pa pb a b hlt1 hP0 hP1 hP2 hP3 hP4 hP5 hQ0 hQ1 hQ2 hQ3 hQ4 hQ5
        hs2P hs2Q hpa hpb hpaS hpbS hpaTk hpbTk hneA hneB
    have hev : body.exec s1 = some t :=
      exec_seq hevPre (by simp only [Script.exec, Comparison.target, hs20, hs21, decide_eq_true hlt1]; exact hevB)
    have step2 := (body.sound rT5 hev).1
    have hrun : (buildEdgeKey12 rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5).Runs s t _ _ :=
      Routine.seq_runs rT5 step1 step2
    refine ⟨t, row, hrun.mono (by omega) (by rw [hs1Sz]; omega),
      hgC, hgF, hth.trans (hheapIns row), hdisIns row, htD, htA, hpool',
      by simp [RecordKeys.Key.edge, hlt1]; exact hko, htKeep⟩
  · by_cases hlt2 : b.point.1 < a.point.1
    · obtain ⟨t, row, hevB, hth, htD, htA, hpool', hko, htKeep⟩ :=
        hcross rQ rP pb pa b a hlt2 hQ0 hQ1 hQ2 hQ3 hQ4 hQ5 hP0 hP1 hP2 hP3 hP4 hP5
          hs2Q hs2P hpb hpa hpbS hpaS hpbTk hpaTk hneB hneA
      have hev : body.exec s1 = some t :=
        exec_seq hevPre (by simp only [Script.exec, Comparison.target, hs20, hs21, decide_eq_false hlt1, decide_eq_true hlt2]; exact hevB)
      have step2 := (body.sound rT5 hev).1
      have hrun : (buildEdgeKey12 rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5).Runs s t _ _ :=
        Routine.seq_runs rT5 step1 step2
      refine ⟨t, row, hrun.mono (by omega) (by rw [hs1Sz]; omega),
        hgC, hgF, hth.trans (hheapIns row), hdisIns row, htD, htA, hpool',
        by simp [RecordKeys.Key.edge, hlt1, hlt2]; exact hko, htKeep⟩
    · let row : Fin 12 → Word :=
        Function.update (Function.update (Function.update (Function.update
          (fun _ => .nil) 0 (.scalar 0)) 4 (.scalar 0)) 5 (.scalar 1)) 10 (s.reg rAr)
      let t : PointerMachine.Store R 12 :=
        ⟨((((s2.put rT0 (.scalar 0)).put rT0 (.scalar 1)).put rAr (.ptr g))).reg, s.heap.insert g row⟩
      have hins : s2.heap.insert g row = s.heap.insert g row := by
        apply Finmap.ext_lookup; intro i
        by_cases hi : i = g
        · subst hi; simp
        · simp [s2, s1, Store.put, Finmap.lookup_insert_of_ne _ hi]
      have hs2D : s2.reg dst = .ptr g := by
        simp [s2, Store.put, Function.update_of_ne hD1, Function.update_of_ne hD0, hs1D]
      have hs2A : s2.reg rAr = s.reg rAr := by
        simp [s2, Store.put, Function.update_of_ne hA1, Function.update_of_ne hA0, hs1A]
      have hs2LkG : s2.heap.lookup g = some (fun _ => .nil) := hs1LkG
      have hevZ : (ops [
          .assignment (.constant 0 rT0), .write dst 0 rT0,
          .write dst 4 rT0,
          .assignment (.constant 1 rT0), .write dst 5 rT0,
          .write dst 10 rAr, .assignment (.copy dst rAr)] : Script R 12).exec s2 = some t := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2D, hs2A, hs2LkG,
          Function.update_of_ne hD0, Function.update_of_ne hA0, t, row, hins]
      have hev : body.exec s1 = some t :=
        exec_seq hevPre (by simp only [Script.exec, Comparison.target, hs20, hs21, decide_eq_false hlt1, decide_eq_false hlt2]; exact hevZ)
      have step2 := (body.sound rT5 hev).1
      have hrun : (buildEdgeKey12 rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5).Runs s t _ _ :=
        Routine.seq_runs rT5 step1 step2
      have hpool' : CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) := by
        refine hp.pushFresh hgC (by simp [row]) fun f a hptr => ?_
        fin_cases f <;> simp [row] at hptr
      refine ⟨t, row, hrun.mono (by omega) (by rw [hs1Sz]; omega),
        hgC, hgF, hheapIns row, hdisIns row,
        by simp [t, Store.put, Function.update_of_ne hDA, Function.update_of_ne hD0, hs2D, g],
        Function.update_self .., hpool', ?_, ?_⟩
      · simp only [RecordKeys.Key.edge, hlt1, hlt2, ↓reduceDIte]
        exact ⟨row, Finmap.lookup_insert _, by simp [row, Entry.tag], by simp [row],
          by simp [row, QueryPageMachine.endpoint, Ratio.scalar],
          by simp [row, QueryPageMachine.endpoint, Ratio.scalar],
          by simp [row], by simp [row], by simp [row], by simp [row], by simp [row],
          by simp [row]⟩
      · intro r hD hA h0 h1 _ _ _ _
        simp [t, s2, s1, Store.put, Function.update_of_ne hD, Function.update_of_ne hA,
          Function.update_of_ne h0, Function.update_of_ne h1]

/-- Build `RecordKeys.lower a b?` into `dst` (`.bottom` if `rQ = rNil`, else `Key.edge a b`). -/
def buildLowerKey12 {R : ℕ} (rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5 : Fin R) : Routine R 12 :=
  .branch (.equal rQ rNil)
    (buildSentinelKey12 dst rAr rT0 .bottom)
    (buildEdgeKey12 rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5)

theorem buildLowerKey12_runs {R : ℕ} {rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5 : Fin R}
    (hdist : [rP, rQ, dst, rAr, rNil, rT0, rT1, rT2, rT3, rT4, rT5].Nodup)
    (s : PointerMachine.Store R 12) {tickets callRows frame : Rows 12} {order : List ℕ}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (htkSub : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (hp : CallPool12 tickets callRows (s.reg rAr) order) (hnil : s.reg rNil = .nil)
    {pa : ℕ} {a : RecordKeys.Row} {bq : Option RecordKeys.Row}
    (hpa : PointAt12 tickets pa a) (hrp : s.reg rP = .ptr pa)
    (hrq : match bq with | none => s.reg rQ = .nil | some b => ∃ pb, s.reg rQ = .ptr pb ∧ PointAt12 tickets pb b) :
    let g := s.heap.keys.sup Nat.succ
    ∃ t row, (buildLowerKey12 rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5).Runs s t 51 (s.size + 1) ∧
      g ∉ callRows.keys ∧ g ∉ frame.keys ∧
      t.heap = callRows.insert g row ∪ frame ∧ (callRows.insert g row).Disjoint frame ∧
      t.reg dst = .ptr g ∧ t.reg rAr = .ptr g ∧
      CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) ∧
      KeyOwned12 tickets (callRows.insert g row) g (RecordKeys.lower a bq) ∧
      (∀ r : Fin R, r ≠ dst → r ≠ rAr → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
        t.reg r = s.reg r) := by
  dsimp only
  have hdist10 : [rP, rQ, dst, rAr, rT0, rT1, rT2, rT3, rT4, rT5].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist ⊢
    tauto
  have hDA : dst ≠ rAr := by simp only [List.nodup_cons, List.mem_cons, not_or] at hdist; tauto
  have hDT : dst ≠ rT0 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hdist; tauto
  have hAT : rAr ≠ rT0 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hdist; tauto
  cases bq with
  | none =>
    have hbr : (Comparison.equal rQ rNil).target s = some true := by
      simp [Comparison.target, hrq, hnil]
    obtain ⟨t, row, hrun, hgC, hgF, hth, hdis', htD, htA, hpool', hkey, hkeep⟩ :=
      buildSentinelKey12_runs hDA hDT hAT .bottom trivial s hheap hdis hp
    have hbrRun : (buildLowerKey12 rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5).Runs s t _ _ :=
      Routine.branch_runs (Q := buildEdgeKey12 rP rQ dst rAr rT0 rT1 rT2 rT3 rT4 rT5) hbr hrun
    exact ⟨t, row, hbrRun.mono (by omega) (max_le (Nat.le_succ _) le_rfl), hgC, hgF, hth, hdis', htD, htA, hpool', hkey,
      fun r hD hA h0 _ _ _ _ _ => hkeep r hD hA h0⟩
  | some b =>
    obtain ⟨pb, hqPtr, hpb⟩ := hrq
    have hbr : (Comparison.equal rQ rNil).target s = some false := by
      simp [Comparison.target, hqPtr, hnil]
    obtain ⟨t, row, hrun, hgC, hgF, hth, hdis', htD, htA, hpool', hkey, hkeep⟩ :=
      buildEdgeKey12_runs hdist10 s hheap hdis htkSub hp hpa hpb hrp hqPtr
    have hbrRun : (buildLowerKey12 rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5).Runs s t _ _ :=
      Routine.branch_runs (P := buildSentinelKey12 dst rAr rT0 .bottom) hbr hrun
    exact ⟨t, row, hbrRun.mono (by omega) (max_le (Nat.le_succ _) le_rfl), hgC, hgF, hth, hdis', htD, htA, hpool', hkey, hkeep⟩

/-- Build `RecordKeys.upper a b?` into `dst` (`.top` if `rQ = rNil`, else `Key.edge b a`). -/
def buildUpperKey12 {R : ℕ} (rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5 : Fin R) : Routine R 12 :=
  .branch (.equal rQ rNil)
    (buildSentinelKey12 dst rAr rT0 .top)
    (buildEdgeKey12 rQ rP dst rAr rT0 rT1 rT2 rT3 rT4 rT5)

theorem buildUpperKey12_runs {R : ℕ} {rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5 : Fin R}
    (hdist : [rP, rQ, dst, rAr, rNil, rT0, rT1, rT2, rT3, rT4, rT5].Nodup)
    (s : PointerMachine.Store R 12) {tickets callRows frame : Rows 12} {order : List ℕ}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (htkSub : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (hp : CallPool12 tickets callRows (s.reg rAr) order) (hnil : s.reg rNil = .nil)
    {pa : ℕ} {a : RecordKeys.Row} {bq : Option RecordKeys.Row}
    (hpa : PointAt12 tickets pa a) (hrp : s.reg rP = .ptr pa)
    (hrq : match bq with | none => s.reg rQ = .nil | some b => ∃ pb, s.reg rQ = .ptr pb ∧ PointAt12 tickets pb b) :
    let g := s.heap.keys.sup Nat.succ
    ∃ t row, (buildUpperKey12 rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5).Runs s t 51 (s.size + 1) ∧
      g ∉ callRows.keys ∧ g ∉ frame.keys ∧
      t.heap = callRows.insert g row ∪ frame ∧ (callRows.insert g row).Disjoint frame ∧
      t.reg dst = .ptr g ∧ t.reg rAr = .ptr g ∧
      CallPool12 tickets (callRows.insert g row) (.ptr g) (g :: order) ∧
      KeyOwned12 tickets (callRows.insert g row) g (RecordKeys.upper a bq) ∧
      (∀ r : Fin R, r ≠ dst → r ≠ rAr → r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r ≠ rT4 → r ≠ rT5 →
        t.reg r = s.reg r) := by
  dsimp only
  have hdist10 : [rQ, rP, dst, rAr, rT0, rT1, rT2, rT3, rT4, rT5].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist ⊢
    tauto
  have hDA : dst ≠ rAr := by simp only [List.nodup_cons, List.mem_cons, not_or] at hdist; tauto
  have hDT : dst ≠ rT0 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hdist; tauto
  have hAT : rAr ≠ rT0 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hdist; tauto
  cases bq with
  | none =>
    have hbr : (Comparison.equal rQ rNil).target s = some true := by
      simp [Comparison.target, hrq, hnil]
    obtain ⟨t, row, hrun, hgC, hgF, hth, hdis', htD, htA, hpool', hkey, hkeep⟩ :=
      buildSentinelKey12_runs hDA hDT hAT .top trivial s hheap hdis hp
    have hbrRun : (buildUpperKey12 rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5).Runs s t _ _ :=
      Routine.branch_runs (Q := buildEdgeKey12 rQ rP dst rAr rT0 rT1 rT2 rT3 rT4 rT5) hbr hrun
    exact ⟨t, row, hbrRun.mono (by omega) (max_le (Nat.le_succ _) le_rfl), hgC, hgF, hth, hdis', htD, htA, hpool', hkey,
      fun r hD hA h0 _ _ _ _ _ => hkeep r hD hA h0⟩
  | some b =>
    obtain ⟨pb, hqPtr, hpb⟩ := hrq
    have hbr : (Comparison.equal rQ rNil).target s = some false := by
      simp [Comparison.target, hqPtr, hnil]
    obtain ⟨t, row, hrun, hgC, hgF, hth, hdis', htD, htA, hpool', hkey, hkeep⟩ :=
      buildEdgeKey12_runs hdist10 s hheap hdis htkSub hp hpb hpa hqPtr hrp
    have hbrRun : (buildUpperKey12 rP rQ dst rAr rNil rT0 rT1 rT2 rT3 rT4 rT5).Runs s t _ _ :=
      Routine.branch_runs (P := buildSentinelKey12 dst rAr rT0 .top) hbr hrun
    exact ⟨t, row, hbrRun.mono (by omega) (max_le (Nat.le_succ _) le_rfl), hgC, hgF, hth, hdis', htD, htA, hpool', hkey, hkeep⟩

end KeyBuilders

/-! ### 5. Forward Tail-Append Helper & Call/Gone/Arc/Report Stream Builders -/

section StreamBuilders

/-- Append `rCell` to a singly-linked `(rHead, rTail)` chain using `nextField`.
If `rTail = rNil`, sets `rHead := rCell; rTail := rCell`; otherwise writes
`rTail[nextField] := rCell` and sets `rTail := rCell`. -/
def appendTail12 {R : ℕ} (rHead rTail rCell rNil rTmp : Fin R) (nextField : Fin 12) : Routine R 12 :=
  .branch (.equal rTail rNil)
    ((ops [.assignment (.copy rCell rHead), .assignment (.copy rCell rTail)] : Script R 12).code rTmp)
    ((ops [.write rTail nextField rCell, .assignment (.copy rCell rTail)] : Script R 12).code rTmp)

theorem appendTail12_runs_nil {R : ℕ} (rHead rTail rCell rNil rTmp : Fin R)
    (hHT : rHead ≠ rTail) (hHC : rHead ≠ rCell) (hTC : rTail ≠ rCell)
    (nextField : Fin 12) (s : PointerMachine.Store R 12) {g : ℕ}
    (htNil : s.reg rTail = .nil) (hnil : s.reg rNil = .nil) (hcell : s.reg rCell = .ptr g) :
    let t := (s.put rHead (.ptr g)).put rTail (.ptr g)
    (appendTail12 rHead rTail rCell rNil rTmp nextField).Runs s t 6 s.size := by
  have hbr : (Comparison.equal rTail rNil).target s = some true := by
    simp [Comparison.target, htNil, hnil]
  have hev : (ops [.assignment (.copy rCell rHead), .assignment (.copy rCell rTail)] : Script R 12).exec s =
      some ((s.put rHead (.ptr g)).put rTail (.ptr g)) := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hcell, Function.update_of_ne hHC.symm]
  have step := ((ops [.assignment (.copy rCell rHead), .assignment (.copy rCell rTail)] : Script R 12).sound rTmp hev).1
  have hrun : (appendTail12 rHead rTail rCell rNil rTmp nextField).Runs s _ _ _ :=
    Routine.branch_runs (Q := (ops [.write rTail nextField rCell, .assignment (.copy rCell rTail)] : Script R 12).code rTmp) hbr step
  have _ := hHT; have _ := hTC
  exact hrun.mono (by simp [ops, Script.cost]) (max_self s.size).le

theorem appendTail12_runs_ptr {R : ℕ} (rHead rTail rCell rNil rTmp : Fin R)
    (hTC : rTail ≠ rCell) (nextField : Fin 12) (s : PointerMachine.Store R 12)
    {tPtr g : ℕ} {tRow : Fin 12 → Word}
    (htPtr : s.reg rTail = .ptr tPtr) (hnil : s.reg rNil = .nil) (hcell : s.reg rCell = .ptr g)
    (hrd : s.heap.lookup tPtr = some tRow) :
    let t : PointerMachine.Store R 12 :=
      ⟨Function.update s.reg rTail (.ptr g), s.heap.insert tPtr (Function.update tRow nextField (.ptr g))⟩
    (appendTail12 rHead rTail rCell rNil rTmp nextField).Runs s t 6 s.size := by
  have hbr : (Comparison.equal rTail rNil).target s = some false := by
    simp [Comparison.target, htPtr, hnil]
  have hev : (ops [.write rTail nextField rCell, .assignment (.copy rCell rTail)] : Script R 12).exec s =
      some ⟨Function.update s.reg rTail (.ptr g), s.heap.insert tPtr (Function.update tRow nextField (.ptr g))⟩ := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, htPtr, hcell, hrd]
  have step := ((ops [.write rTail nextField rCell, .assignment (.copy rCell rTail)] : Script R 12).sound rTmp hev).1
  have hrun : (appendTail12 rHead rTail rCell rNil rTmp nextField).Runs s _ _ _ :=
    Routine.branch_runs (P := (ops [.assignment (.copy rCell rHead), .assignment (.copy rCell rTail)] : Script R 12).code rTmp) hbr step
  have _ := hTC
  exact hrun.mono (by simp [ops, Script.cost]) (max_self s.size).le


/-- Register bundle shared by `buildArcStream12` and `buildDescribe12`, backed by an
injective map `Fin 27 → Fin R` so `simp [g.inj.eq_iff]` resolves
all register non-aliasing automatically. -/
structure CallRegs (R : ℕ) where
  reg : Fin 27 → Fin R
  inj : Function.Injective reg

namespace CallRegs
variable {R : ℕ} (g : CallRegs R)
abbrev rNil := g.reg 0
abbrev rAr := g.reg 1
abbrev rCurCh := g.reg 2
abbrev rStopCh := g.reg 3
abbrev rDLeft := g.reg 4
abbrev rDRight := g.reg 5
abbrev rRepHead := g.reg 6
abbrev rRepTail := g.reg 7
abbrev rDNextCh := g.reg 8
abbrev rDChRight := g.reg 9
abbrev rArcHead := g.reg 10
abbrev rArcTail := g.reg 11
abbrev rCurPt := g.reg 12
abbrev rALeft := g.reg 13
abbrev rPTk := g.reg 14
abbrev rNextPt := g.reg 15
abbrev rNextTk := g.reg 16
abbrev rLo := g.reg 17
abbrev rHi := g.reg 18
abbrev rCell := g.reg 19
abbrev rFlag := g.reg 20
abbrev rT0 := g.reg 21
abbrev rT1 := g.reg 22
abbrev rT2 := g.reg 23
abbrev rT3 := g.reg 24
abbrev rT4 := g.reg 25
abbrev rT5 := g.reg 26

theorem ne {i j : Fin 27} (h : i ≠ j) : g.reg i ≠ g.reg j :=
  fun eq => h (g.inj eq)

theorem nodup_map {idxs : List (Fin 27)} (h : idxs.Nodup) : (idxs.map g.reg).Nodup :=
  List.Nodup.map g.inj h
end CallRegs

/-- Optional boundary ticket word matching an `Option Point`. -/
def optTk (tkAddr : ℕ → ℕ) (tag : Point → ℕ) (w : Word) : Option Point → Prop
  | none => w = .nil
  | some q => w = .ptr (tkAddr (tag q))

private theorem key_lower_valid (tag : Point → ℕ) (p : Point) (q? : Option Point) :
    ∀ x ∈ (RecordKeys.lower (Row.ofPoint tag p) (q?.map (Row.ofPoint tag))).origin, x.Valid tag := by
  rw [RecordKeys.lower_named]; exact RecordKeys.Key.named_valid tag _

private theorem key_upper_valid (tag : Point → ℕ) (p : Point) (q? : Option Point) :
    ∀ x ∈ (RecordKeys.upper (Row.ofPoint tag p) (q?.map (Row.ofPoint tag))).origin, x.Valid tag := by
  rw [RecordKeys.upper_named]; exact RecordKeys.Key.named_valid tag _

/-- One iteration of `buildArcStream12`: consumes `g.rCurPt`, appends one `RecordKeys.Arc`
cell onto `(g.rArcHead, g.rArcTail)`, advances `g.rALeft` and `g.rCurPt`, and refreshes `g.rFlag`. -/
def arcStreamStep12 {R : ℕ} (g : CallRegs R) : Routine R 12 :=
  let readPt : Script R 12 := ops [.read g.rCurPt 0 g.rPTk, .read g.rCurPt 1 g.rNextPt]
  let pickNext : Routine R 12 :=
    .branch (.equal g.rNextPt g.rNil)
      ((assign (.copy g.rDChRight g.rNextTk) : Script R 12).code g.rT5)
      ((ops [.read g.rNextPt 0 g.rNextTk] : Script R 12).code g.rT5)
  let initCell : Script R 12 := ops [
    .write g.rCell 0 g.rPTk, .write g.rCell 1 g.rLo, .write g.rCell 2 g.rHi,
    .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
    .assignment (.constant 1 g.rT0), .write g.rCell 11 g.rT0,
    .assignment (.copy g.rCell g.rAr)]
  let adv : Script R 12 := ops [
    .assignment (.copy g.rPTk g.rALeft), .assignment (.copy g.rNextPt g.rCurPt)]
  .seq g.rT5 (readPt.code g.rT5)
    (.seq g.rT5 pickNext
      (.seq g.rT5 (buildLowerKey12 g.rPTk g.rNextTk g.rLo g.rAr g.rNil g.rT0 g.rT1 g.rT2 g.rT3 g.rT4 g.rT5)
        (.seq g.rT5 (buildUpperKey12 g.rPTk g.rALeft g.rHi g.rAr g.rNil g.rT0 g.rT1 g.rT2 g.rT3 g.rT4 g.rT5)
          (.seq g.rT5 (Barrier.allocReg g.rCell)
            (.seq g.rT5 (initCell.code g.rT5)
              (.seq g.rT5 (appendTail12 g.rArcHead g.rArcTail g.rCell g.rNil g.rT5 3)
                (.seq g.rT5 (adv.code g.rT5)
                  (setEqFlag12 g.rCurPt g.rNil g.rFlag g.rT5))))))))

/-- Build `(RecordKeys.arcStream l r ps).ret` in forward order into `g.rArcHead`. -/
def buildArcStream12 {R : ℕ} (g : CallRegs R) : Routine R 12 :=
  let init : Script R 12 := ops [.assignment (.clear g.rArcHead), .assignment (.clear g.rArcTail)]
  .seq g.rT5 (init.code g.rT5)
    (.seq g.rT5 (setEqFlag12 g.rCurPt g.rNil g.rFlag g.rT5)
      (.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (arcStreamStep12 g)))

private theorem arcStreamLoop_runs {R : ℕ} (g : CallRegs R)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets frame : Rows 12} (frozen : Finset ℕ)
    (htkSub : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (ps : List Point) :
    ∀ (s : PointerMachine.Store R 12) (callRows : Rows 12) (order addrs : List ℕ)
      (acc : List RecordKeys.Arc) (l r : Option Point),
      s.heap = callRows ∪ frame → callRows.Disjoint frame →
      CallPool12 tickets callRows (s.reg g.rAr) order →
      frozen ⊆ callRows.keys → (∀ a ∈ addrs, a ∉ frozen) →
      s.reg g.rNil = .nil →
      s.reg g.rFlag = (if s.reg g.rCurPt = .nil then .scalar 1 else .nil) →
      PointList12 tkAddr tag frame (s.reg g.rCurPt) ps →
      (∀ p ∈ ps, tag p ∈ lineSet) →
      (∀ q, l = some q → tag q ∈ lineSet) →
      (∀ q, r = some q → tag q ∈ lineSet) →
      optTk tkAddr tag (s.reg g.rALeft) l →
      optTk tkAddr tag (s.reg g.rDChRight) r →
      ArcChain12 tkAddr lineSet tag tickets callRows addrs (s.reg g.rArcHead) (s.reg g.rArcTail) acc →
      ∃ t callRows' order' addrs' work,
        (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (arcStreamStep12 g)).Runs s t work
          (s.size + 3 * ps.length) ∧
        work ≤ 160 * ps.length + 2 ∧
        t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
        CallPool12 tickets callRows' (t.reg g.rAr) order' ∧
        callRows'.keys.card = callRows.keys.card + 3 * ps.length ∧
        (∀ i ∈ frozen, callRows'.lookup i = callRows.lookup i) ∧
        ArcChain12 tkAddr lineSet tag tickets callRows' addrs' (t.reg g.rArcHead) (t.reg g.rArcTail)
          (acc ++ (RecordKeys.arcStream (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
            (ps.map (Row.ofPoint tag))).ret) ∧
        (∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rCurPt →
          reg ≠ g.rALeft → reg ≠ g.rPTk → reg ≠ g.rNextPt → reg ≠ g.rNextTk →
          reg ≠ g.rLo → reg ≠ g.rHi → reg ≠ g.rCell → reg ≠ g.rFlag →
          reg ≠ g.rT0 → reg ≠ g.rT1 → reg ≠ g.rT2 → reg ≠ g.rT3 → reg ≠ g.rT4 → reg ≠ g.rT5 →
          t.reg reg = s.reg reg) := by
  have hdLo : [g.rPTk, g.rNextTk, g.rLo, g.rAr, g.rNil, g.rT0, g.rT1, g.rT2, g.rT3, g.rT4, g.rT5].Nodup :=
    g.nodup_map (idxs := [14, 16, 17, 1, 0, 21, 22, 23, 24, 25, 26]) (by decide)
  have hdHi : [g.rPTk, g.rALeft, g.rHi, g.rAr, g.rNil, g.rT0, g.rT1, g.rT2, g.rT3, g.rT4, g.rT5].Nodup :=
    g.nodup_map (idxs := [14, 13, 18, 1, 0, 21, 22, 23, 24, 25, 26]) (by decide)
  induction ps with
  | nil =>
    intro s callRows order addrs acc l r hheap hdis hpool _ _ hnil hflag hpt _ _ _ _ _ hchain
    have hcurNil : s.reg g.rCurPt = .nil := hpt
    have hfl1 : s.reg g.rFlag = .scalar 1 := by rw [hflag, ite_eq_left hcurNil]
    have hbr : (Comparison.equal g.rFlag g.rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    have hstop : (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (arcStreamStep12 g)).Runs s s 1 s.size :=
      Routine.while_done hbr
    refine ⟨s, callRows, order, addrs, 1, hstop.mono le_rfl (by omega), by omega,
      hheap, hdis, hpool, by simp, fun _ _ => rfl, by simpa [RecordKeys.arcStream] using hchain,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons p ps ih =>
    intro s callRows order addrs acc l r hheap hdis hpool hfrzSub hfrzDis hnil hflag hpt hpsIn hlIn hrIn hlTk hrTk hchain
    obtain ⟨ptPtr, ptRow, nextPtW, hcurPtr, hrdPtFr, hpt0, hpt1, hrestPt⟩ := hpt
    have hfl0 : s.reg g.rFlag = .nil := by rw [hflag, hcurPtr]; rfl
    have hbrLoop : (Comparison.equal g.rFlag g.rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    have hpIn : tag p ∈ lineSet := hpsIn p (.head _)
    have hpsIn' : ∀ q ∈ ps, tag q ∈ lineSet := fun q hq => hpsIn q (.tail _ hq)
    have hptNotC : ptPtr ∉ callRows := fun m => hdis ptPtr m (Finmap.mem_of_lookup_eq_some hrdPtFr)
    have hrdPtS : s.heap.lookup ptPtr = some ptRow := by
      rw [hheap, Finmap.lookup_union_right hptNotC, hrdPtFr]
    -- Step 1: read ptPtr[0] -> rPTk, ptPtr[1] -> rNextPt
    let s1 := (s.put g.rPTk (.ptr (tkAddr (tag p)))).put g.rNextPt nextPtW
    have ev1 : (ops [.read g.rCurPt 0 g.rPTk, .read g.rCurPt 1 g.rNextPt] : Script R 12).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, Store.put, g.inj.eq_iff,
        hcurPtr, hrdPtS, hpt0, hpt1, s1]
    have step1 := ((ops [.read g.rCurPt 0 g.rPTk, .read g.rCurPt 1 g.rNextPt] : Script R 12).sound g.rT5 ev1).1
    have hcost1 : (ops [.read g.rCurPt 0 g.rPTk, .read g.rCurPt 1 g.rNextPt] : Script R 12).cost ≤ 4 := by
      simp [ops, Script.cost]
    -- Step 2: pickNext -> rNextTk
    let nextOpt : Option Point := ps.head?.or r
    have hnextOptIn : ∀ q, nextOpt = some q → tag q ∈ lineSet := by
      intro q hq; cases ps with
      | nil => exact hrIn q hq
      | cons p2 ps2 =>
        simp only [nextOpt, List.head?_cons] at hq
        cases hq; exact hpsIn' q (.head _)
    let nextTkW : Word := Option.elim nextOpt .nil (fun q => .ptr (tkAddr (tag q)))
    let s2 := s1.put g.rNextTk nextTkW
    have hs1Nil : s1.reg g.rNil = .nil := by simp [s1, Store.put, g.inj.eq_iff, hnil]
    have hs1DR : s1.reg g.rDChRight = s.reg g.rDChRight := by simp [s1, Store.put, g.inj.eq_iff]
    have hs1NP : s1.reg g.rNextPt = nextPtW := Function.update_self ..
    have step2 : (Routine.branch (.equal g.rNextPt g.rNil)
        ((assign (.copy g.rDChRight g.rNextTk) : Script R 12).code g.rT5)
        ((ops [.read g.rNextPt 0 g.rNextTk] : Script R 12).code g.rT5)).Runs s1 s2 4 s1.size := by
      cases ps with
      | nil =>
        have hnpNil : nextPtW = .nil := hrestPt
        have hbr : (Comparison.equal g.rNextPt g.rNil).target s1 = some true := by
          simp [Comparison.target, hs1NP, hnpNil, hs1Nil]
        have hnw : s1.reg g.rDChRight = nextTkW := by
          rw [hs1DR]; cases r with | none => exact hrTk | some q => exact hrTk
        have hev : (assign (.copy g.rDChRight g.rNextTk) : Script R 12).exec s1 = some s2 := by
          simp [assign, Script.exec, Atom.exec, Assignment.eval, hnw, s2]
        exact (Routine.branch_runs hbr ((assign (.copy g.rDChRight g.rNextTk) : Script R 12).sound g.rT5 hev).1).mono
          (by simp [assign, Script.cost]) (max_self _).le
      | cons p2 ps2 =>
        obtain ⟨ptr2, row2, _, hnpPtr, hrd2Fr, hr20, _⟩ := hrestPt
        have hbr : (Comparison.equal g.rNextPt g.rNil).target s1 = some false := by
          simp [Comparison.target, hs1NP, hnpPtr, hs1Nil]
        have hnotC2 : ptr2 ∉ callRows := fun m => hdis ptr2 m (Finmap.mem_of_lookup_eq_some hrd2Fr)
        have hrd2S : s1.heap.lookup ptr2 = some row2 := by
          change s.heap.lookup ptr2 = some row2
          rw [hheap, Finmap.lookup_union_right hnotC2, hrd2Fr]
        have hev : (ops [.read g.rNextPt 0 g.rNextTk] : Script R 12).exec s1 = some s2 := by
          simp [ops, Script.exec, Atom.exec, hs1NP, hnpPtr, hrd2S, hr20, s2, nextTkW, nextOpt]
        exact (Routine.branch_runs hbr ((ops [.read g.rNextPt 0 g.rNextTk] : Script R 12).sound g.rT5 hev).1).mono
          (by simp [ops, Script.cost]) (max_self _).le
    -- Step 3: buildLowerKey12 -> g.rLo
    have hs2Ar : s2.reg g.rAr = s.reg g.rAr := by simp [s2, s1, Store.put, g.inj.eq_iff]
    have hs2Nil : s2.reg g.rNil = .nil := by simp [s2, Store.put, g.inj.eq_iff, hs1Nil]
    have hs2PTk : s2.reg g.rPTk = .ptr (tkAddr (tag p)) := by simp [s2, s1, Store.put, g.inj.eq_iff]
    have hs2NTk : match nextOpt.map (Row.ofPoint tag) with
        | none => s2.reg g.rNextTk = .nil
        | some b => ∃ pb, s2.reg g.rNextTk = .ptr pb ∧ PointAt12 tickets pb b := by
      cases hno : nextOpt with
      | none => simp [s2, Store.put, nextTkW, hno]
      | some q => exact ⟨tkAddr (tag q), by simp [s2, Store.put, nextTkW, hno], htkPts q (hnextOptIn q hno)⟩
    obtain ⟨s3, rowLo, step3, hgLoC, hgLoF, hs3Heap, hdis3, hs3Lo, hs3Ar, hpool3, hkeyLo3, hs3Keep⟩ :=
      buildLowerKey12_runs hdLo s2 hheap hdis htkSub (hs2Ar ▸ hpool) hs2Nil (htkPts p hpIn) hs2PTk hs2NTk
    set gLo := s2.heap.keys.sup Nat.succ
    let c3 := callRows.insert gLo rowLo
    -- Step 4: buildUpperKey12 -> g.rHi
    have hs3KeepI : ∀ i : Fin 27, i ≠ 17 → i ≠ 1 → i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 →
        s3.reg (g.reg i) = s2.reg (g.reg i) := fun i h1 h2 h3 h4 h5 h6 h7 h8 =>
      hs3Keep (g.reg i) (g.ne h1) (g.ne h2) (g.ne h3) (g.ne h4) (g.ne h5) (g.ne h6) (g.ne h7) (g.ne h8)
    have hs3Nil : s3.reg g.rNil = .nil :=
      (hs3KeepI 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2Nil
    have hs3PTk : s3.reg g.rPTk = .ptr (tkAddr (tag p)) :=
      (hs3KeepI 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2PTk
    have hs3ALeft : s3.reg g.rALeft = s.reg g.rALeft := by
      rw [hs3KeepI 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [s2, s1, Store.put, g.inj.eq_iff]
    have hs3LArg : match l.map (Row.ofPoint tag) with
        | none => s3.reg g.rALeft = .nil
        | some b => ∃ pb, s3.reg g.rALeft = .ptr pb ∧ PointAt12 tickets pb b := by
      rw [hs3ALeft]; cases hl : l with
      | none => rw [hl] at hlTk; exact hlTk
      | some q => rw [hl] at hlTk; exact ⟨tkAddr (tag q), hlTk, htkPts q (hlIn q hl)⟩
    obtain ⟨s4, rowHi, step4, hgHiC, hgHiF, hs4Heap, hdis4, hs4Hi, hs4Ar, hpool4, hkeyHi4, hs4Keep⟩ :=
      buildUpperKey12_runs hdHi s3 hs3Heap hdis3 htkSub (hs3Ar ▸ hpool3) hs3Nil (htkPts p hpIn) hs3PTk hs3LArg
    set gHi := s3.heap.keys.sup Nat.succ
    let c4 := c3.insert gHi rowHi
    have hs4KeepI : ∀ i : Fin 27, i ≠ 18 → i ≠ 1 → i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 →
        s4.reg (g.reg i) = s3.reg (g.reg i) := fun i h1 h2 h3 h4 h5 h6 h7 h8 =>
      hs4Keep (g.reg i) (g.ne h1) (g.ne h2) (g.ne h3) (g.ne h4) (g.ne h5) (g.ne h6) (g.ne h7) (g.ne h8)
    -- Step 5 & 6: alloc arc cell `gArc` & initialize fields
    let gArc := s4.heap.keys.sup Nat.succ
    have hgArcFresh : gArc ∉ s4.heap.keys := fresh_notMem s4.heap
    have hgArcC : gArc ∉ c4.keys := fun m => hgArcFresh (by rw [hs4Heap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
    have hgArcF : gArc ∉ frame.keys := fun m => hgArcFresh (by rw [hs4Heap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
    let s5 : PointerMachine.Store R 12 := ⟨Function.update s4.reg g.rCell (.ptr gArc), s4.heap.insert gArc (fun _ => .nil)⟩
    have step5 := Barrier.allocReg_runs s4 g.rCell
    have hs4PTk : s4.reg g.rPTk = .ptr (tkAddr (tag p)) :=
      (hs4KeepI 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3PTk
    have hs4Lo : s4.reg g.rLo = .ptr gLo :=
      (hs4KeepI 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3Lo
    have hs4Nil : s4.reg g.rNil = .nil :=
      (hs4KeepI 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs3Nil
    let rowArc : Fin 12 → Word :=
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (fun _ => .nil)
          0 (.ptr (tkAddr (tag p)))) 1 (.ptr gLo)) 2 (.ptr gHi)) 3 .nil) 10 (.ptr gHi)) 11 (.scalar 1)
    let s6 : PointerMachine.Store R 12 :=
      ⟨Function.update (Function.update s5.reg g.rT0 (.scalar 1)) g.rAr (.ptr gArc), s4.heap.insert gArc rowArc⟩
    have hins6 : s5.heap.insert gArc rowArc = s4.heap.insert gArc rowArc := by
      apply Finmap.ext_lookup; intro i; by_cases eq : i = gArc
      · subst eq; simp
      · simp [s5, Finmap.lookup_insert_of_ne _ eq]
    have ev6 : (ops [
        .write g.rCell 0 g.rPTk, .write g.rCell 1 g.rLo, .write g.rCell 2 g.rHi,
        .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
        .assignment (.constant 1 g.rT0), .write g.rCell 11 g.rT0,
        .assignment (.copy g.rCell g.rAr)] : Script R 12).exec s5 = some s6 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, g.inj.eq_iff,
        s5, hs4PTk, hs4Lo, hs4Hi, hs4Nil, hs4Ar, s6, rowArc]
    have step6 := ((ops [
        .write g.rCell 0 g.rPTk, .write g.rCell 1 g.rLo, .write g.rCell 2 g.rHi,
        .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
        .assignment (.constant 1 g.rT0), .write g.rCell 11 g.rT0,
        .assignment (.copy g.rCell g.rAr)] : Script R 12).sound g.rT5 ev6).1
    have hcost6 : (ops [
        .write g.rCell 0 g.rPTk, .write g.rCell 1 g.rLo, .write g.rCell 2 g.rHi,
        .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
        .assignment (.constant 1 g.rT0), .write g.rCell 11 g.rT0,
        .assignment (.copy g.rCell g.rAr)] : Script R 12).cost ≤ 16 := by simp [ops, Script.cost]
    let c6 := c4.insert gArc rowArc
    have hs6Heap : s6.heap = c6 ∪ frame := by
      change s4.heap.insert gArc rowArc = _
      rw [hs4Heap, rows_insert_union (fun m => hgArcF (Finmap.mem_keys.mpr m))]
    have hdis6 : c6.Disjoint frame := rows_disjoint_insert_left hdis4 (fun m => hgArcF (Finmap.mem_keys.mpr m))
    have hpool6 : CallPool12 tickets c6 (.ptr gArc) (gArc :: gHi :: gLo :: order) := by
      refine hpool4.pushFresh hgArcC (by simp [rowArc]) fun f a hptr => ?_
      fin_cases f <;> simp [rowArc] at hptr
      · subst hptr
        have ⟨_, rd, _⟩ := htkPts p hpIn
        exact Finset.mem_union_right _ (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
      · subst hptr; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [Finmap.mem_keys]))
      · subst hptr; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [Finmap.mem_keys]))
    let newArc : RecordKeys.Arc :=
      ⟨Row.ofPoint tag p,
        RecordKeys.lower (Row.ofPoint tag p) (nextOpt.map (Row.ofPoint tag)),
        RecordKeys.upper (Row.ofPoint tag p) (l.map (Row.ofPoint tag))⟩
    have hchain4 : ArcChain12 tkAddr lineSet tag tickets c4 addrs (s.reg g.rArcHead) (s.reg g.rArcTail) acc :=
      (hchain.preserve_fresh hgLoC).preserve_fresh hgHiC
    have hs6KeepFromS : ∀ i : Fin 27, i ≠ 1 → i ≠ 14 → i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 18 → i ≠ 19 →
        i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → s6.reg (g.reg i) = s.reg (g.reg i) := by
      intro i h1 h14 h15 h16 h17 h18 h19 h21 h22 h23 h24 h25 h26
      simp only [s6, s5, Function.update_apply, g.inj.eq_iff, h1, h21, h19, ite_false]
      rw [hs4KeepI i h18 h1 h21 h22 h23 h24 h25 h26, hs3KeepI i h17 h1 h21 h22 h23 h24 h25 h26]
      simp [s2, s1, Store.put, g.inj.eq_iff, h16, h15, h14]
    have hs6Head : s6.reg g.rArcHead = s.reg g.rArcHead :=
      hs6KeepFromS 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hs6Tail : s6.reg g.rArcTail = s.reg g.rArcTail :=
      hs6KeepFromS 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hs6Cell : s6.reg g.rCell = .ptr gArc := by simp [s6, s5, g.inj.eq_iff]
    have hs6Nil : s6.reg g.rNil = .nil :=
      (hs6KeepFromS 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hnil
    -- Step 7: appendTail12 onto (rArcHead, rArcTail)
    have hstep7 : ∃ s7 c7,
        (appendTail12 g.rArcHead g.rArcTail g.rCell g.rNil g.rT5 3).Runs s6 s7 6 s6.size ∧
        s7.heap = c7 ∪ frame ∧ c7.Disjoint frame ∧
        CallPool12 tickets c7 (.ptr gArc) (gArc :: gHi :: gLo :: order) ∧
        c7.keys.card = callRows.keys.card + 3 ∧
        frozen ⊆ c7.keys ∧ (∀ a ∈ addrs ++ [gArc], a ∉ frozen) ∧
        (∀ i ∈ frozen, c7.lookup i = callRows.lookup i) ∧
        ArcChain12 tkAddr lineSet tag tickets c7 (addrs ++ [gArc]) (s7.reg g.rArcHead) (s7.reg g.rArcTail)
          (acc ++ [newArc]) ∧
        (∀ reg : Fin R, reg ≠ g.rArcHead → reg ≠ g.rArcTail → s7.reg reg = s6.reg reg) := by
      have hc6Card : c6.keys.card = callRows.keys.card + 3 := by
        have h1 : c3.keys.card = callRows.keys.card + 1 := by
          have hk : c3.keys = insert gLo callRows.keys := by ext x; simp [c3, Finmap.mem_keys]
          rw [hk, Finset.card_insert_of_notMem hgLoC]
        have h2 : c4.keys.card = c3.keys.card + 1 := by
          have hk : c4.keys = insert gHi c3.keys := by ext x; simp [c4, Finmap.mem_keys]
          rw [hk, Finset.card_insert_of_notMem hgHiC]
        have h3 : c6.keys.card = c4.keys.card + 1 := by
          have hk : c6.keys = insert gArc c4.keys := by ext x; simp [c6, Finmap.mem_keys]
          rw [hk, Finset.card_insert_of_notMem hgArcC]
        omega
      have hc6Sub : callRows.keys ⊆ c6.keys := fun x hx => by
        simp [c6, c4, c3, Finmap.mem_keys, Finmap.mem_keys.mp hx]
      have hgArcNotFrz : gArc ∉ frozen := fun m => hgArcC (by
        have h1 := hfrzSub m; simp [c4, c3, Finmap.mem_keys, Finmap.mem_keys.mp h1])
      have hfrzDis' : ∀ a ∈ addrs ++ [gArc], a ∉ frozen := fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact hfrzDis a h1
        · obtain rfl := List.mem_singleton.mp h2; exact hgArcNotFrz
      have hc6Pres : ∀ i ∈ frozen, c6.lookup i = callRows.lookup i := fun i hi => by
        have hiC : i ∈ callRows.keys := hfrzSub hi
        have hne1 : i ≠ gLo := fun eq => hgLoC (eq ▸ hiC)
        have hne2 : i ≠ gHi := fun eq => hgHiC (eq ▸ by simp [Finmap.mem_keys, Finmap.mem_keys.mp hiC])
        have hne3 : i ≠ gArc := fun eq => hgArcC (eq ▸ by simp [c4, c3, Finmap.mem_keys, Finmap.mem_keys.mp hiC])
        exact (Finmap.lookup_insert_of_ne _ hne3).trans
          ((Finmap.lookup_insert_of_ne _ hne2).trans (Finmap.lookup_insert_of_ne _ hne1))
      cases htw : s.reg g.rArcTail with
      | nil =>
        have hch4' : ArcChain12 tkAddr lineSet tag tickets c4 addrs (s.reg g.rArcHead) .nil acc := htw ▸ hchain4
        obtain ⟨rfl, rfl, _, _, hch⟩ := hch4'.snoc hgArcC (row := rowArc) (a := newArc) (uLo := gLo) (uHi := gHi)
          (by simp [rowArc, newArc, Row.ofPoint]) (by simp [rowArc]) (by simp [rowArc])
          (by simp [rowArc]) (by simp [rowArc]) (by simpa [newArc, Row.ofPoint] using hpIn)
          (KeyOwned12.preserve_fresh hkeyLo3 hgHiC) hkeyHi4
          (key_lower_valid tag p nextOpt) (key_upper_valid tag p l)
        have hrun7 := appendTail12_runs_nil g.rArcHead g.rArcTail g.rCell g.rNil g.rT5
          (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
          3 s6 (hs6Tail.trans htw) hs6Nil hs6Cell
        refine ⟨_, c6, hrun7, hs6Heap, hdis6, hpool6, hc6Card, hfrzSub.trans hc6Sub, hfrzDis', hc6Pres, ?_, ?_⟩
        · simpa [Store.put, g.inj.eq_iff] using hch
        · intro reg h1 h2; simp [Store.put, Function.update_of_ne h1, Function.update_of_ne h2]
      | scalar x =>
        have hch4' : ArcChain12 tkAddr lineSet tag tickets c4 addrs (s.reg g.rArcHead) (.scalar x) acc := htw ▸ hchain4
        have hbad := hch4'.snoc hgArcC (row := rowArc) (a := newArc) (uLo := gLo) (uHi := gHi)
          (by simp [rowArc, newArc, Row.ofPoint]) (by simp [rowArc]) (by simp [rowArc])
          (by simp [rowArc]) (by simp [rowArc]) (by simpa [newArc, Row.ofPoint] using hpIn)
          (KeyOwned12.preserve_fresh hkeyLo3 hgHiC) hkeyHi4
          (key_lower_valid tag p nextOpt) (key_upper_valid tag p l)
        exact False.elim (by cases hbad.2.2.2.1)
      | ptr tPtr =>
        have hch4' : ArcChain12 tkAddr lineSet tag tickets c4 addrs (s.reg g.rArcHead) (.ptr tPtr) acc := htw ▸ hchain4
        obtain ⟨tRow, rdT, hch⟩ := hch4'.snoc hgArcC (row := rowArc) (a := newArc) (uLo := gLo) (uHi := gHi)
          (by simp [rowArc, newArc, Row.ofPoint]) (by simp [rowArc]) (by simp [rowArc])
          (by simp [rowArc]) (by simp [rowArc]) (by simpa [newArc, Row.ofPoint] using hpIn)
          (KeyOwned12.preserve_fresh hkeyLo3 hgHiC) hkeyHi4
          (key_lower_valid tag p nextOpt) (key_upper_valid tag p l)
        have htMemC6 : tPtr ∈ c6 := Finmap.mem_of_lookup_eq_some rdT
        have htNotF : tPtr ∉ frame := fun m => hdis6 tPtr htMemC6 m
        have hrdTS : s6.heap.lookup tPtr = some tRow := by rw [hs6Heap, Finmap.lookup_union_left htMemC6, rdT]
        have hrun7 := appendTail12_runs_ptr g.rArcHead g.rArcTail g.rCell g.rNil g.rT5
          (g.ne (by decide)) 3 s6 (hs6Tail.trans htw) hs6Nil hs6Cell hrdTS
        let c7 := c6.insert tPtr (Function.update tRow 3 (.ptr gArc))
        have htMemAddrs : tPtr ∈ addrs := by
          rcases hchain4.tail_info with ⟨_, _, _, htN⟩ | ⟨tP, _, htw', hmemA, _, _, _⟩
          · rw [htw] at htN; cases htN
          · rw [htw] at htw'; obtain rfl := Word.ptr.inj htw'; exact hmemA
        have hc7Keys : c7.keys = c6.keys := by
          ext x; simp [c7, Finmap.mem_keys]; intro eq; subst eq; exact htMemC6
        have hc7Card : c7.keys.card = callRows.keys.card + 3 := by rw [hc7Keys, hc6Card]
        have hpool7 : CallPool12 tickets c7 (.ptr gArc) (gArc :: gHi :: gLo :: order) := by
          have h3 : (3 : Fin 12) = Fin.castAdd 2 (3 : Fin 10) := rfl
          have hmemG : gArc ∈ c6.keys := by simp [c6, Finmap.mem_keys]
          simpa [c7, h3] using hpool6.updateLink rdT (f := (3 : Fin 10)) hmemG
        refine ⟨_, c7, hrun7, ?_, rows_disjoint_insert_left hdis6 htNotF, hpool7, hc7Card,
          hc7Keys.symm ▸ hfrzSub.trans hc6Sub, hfrzDis', ?_, ?_, ?_⟩
        · change s6.heap.insert tPtr _ = _; rw [hs6Heap, rows_insert_union htNotF]
        · intro i hi
          have hneIT : i ≠ tPtr := fun eq => hfrzDis tPtr htMemAddrs (eq ▸ hi)
          exact (Finmap.lookup_insert_of_ne _ hneIT).trans (hc6Pres i hi)
        · simpa [g.inj.eq_iff, hs6Head] using hch
        · intro reg _ h2; exact Function.update_of_ne h2 ..
    obtain ⟨s7, c7, step7, hs7Heap, hdis7, hpool7, hc7Card, hfrzSub7, hfrzDis7, hc7Pres, hchain7, hs7Keep⟩ := hstep7
    -- Step 8 & 9: advance rALeft := rPTk, rCurPt := rNextPt, setEqFlag12
    have hs7PTk : s7.reg g.rPTk = .ptr (tkAddr (tag p)) := by
      rw [hs7Keep g.rPTk (g.ne (by decide)) (g.ne (by decide))]
      simp [s6, s5, g.inj.eq_iff, hs4PTk]
    have hs7NP : s7.reg g.rNextPt = nextPtW := by
      rw [hs7Keep g.rNextPt (g.ne (by decide)) (g.ne (by decide))]
      simp only [s6, s5, Function.update_apply, g.inj.eq_iff, show (15 : Fin 27) ≠ 1 by decide,
        show (15 : Fin 27) ≠ 21 by decide, show (15 : Fin 27) ≠ 19 by decide, ite_false]
      rw [hs4KeepI 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs3KeepI 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [s2, Store.put, g.inj.eq_iff, hs1NP]
    let s8 := (s7.put g.rALeft (.ptr (tkAddr (tag p)))).put g.rCurPt nextPtW
    have ev8 : (ops [.assignment (.copy g.rPTk g.rALeft), .assignment (.copy g.rNextPt g.rCurPt)] :
        Script R 12).exec s7 = some s8 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, g.inj.eq_iff,
        hs7PTk, hs7NP, s8]
    have step8 := ((ops [.assignment (.copy g.rPTk g.rALeft), .assignment (.copy g.rNextPt g.rCurPt)] :
      Script R 12).sound g.rT5 ev8).1
    have hcost8 : (ops [.assignment (.copy g.rPTk g.rALeft), .assignment (.copy g.rNextPt g.rCurPt)] :
        Script R 12).cost ≤ 4 := by simp [ops, Script.cost]
    have hs8Nil : s8.reg g.rNil = .nil := by
      simp only [s8, Store.put, Function.update_apply, g.inj.eq_iff,
        show (0 : Fin 27) ≠ 12 by decide, show (0 : Fin 27) ≠ 13 by decide, ite_false]
      rw [hs7Keep g.rNil (g.ne (by decide)) (g.ne (by decide))]; exact hs6Nil
    let s9 := s8.put g.rFlag (if s8.reg g.rCurPt = s8.reg g.rNil then .scalar 1 else .nil)
    have step9 := setEqFlag12_runs g.rCurPt g.rNil g.rFlag g.rT5 s8
    have hstepBody : (arcStreamStep12 g).Runs s s9 _ _ :=
      Routine.seq_runs g.rT5 step1
        (Routine.seq_runs g.rT5 step2
          (Routine.seq_runs g.rT5 step3
            (Routine.seq_runs g.rT5 step4
              (Routine.seq_runs g.rT5 step5
                (Routine.seq_runs g.rT5 step6
                  (Routine.seq_runs g.rT5 step7
                    (Routine.seq_runs g.rT5 step8 step9)))))))
    have hsz1 : s1.size = s.size := rfl
    have hsz2 : s2.size = s.size := rfl
    have hsz3 : s3.size = s.size + 1 := by
      unfold PointerMachine.Store.size
      rw [hs3Heap, rows_union_card hdis3, hheap, rows_union_card hdis]
      have hk : c3.keys = insert gLo callRows.keys := by ext x; simp [c3, Finmap.mem_keys]
      rw [hk, Finset.card_insert_of_notMem hgLoC]; omega
    have hsz4 : s4.size = s.size + 2 := by
      unfold PointerMachine.Store.size
      rw [hs4Heap, rows_union_card hdis4, hheap, rows_union_card hdis]
      have hk1 : c3.keys = insert gLo callRows.keys := by ext x; simp [c3, Finmap.mem_keys]
      have hk2 : c4.keys = insert gHi c3.keys := by ext x; simp [c4, Finmap.mem_keys]
      rw [hk2, Finset.card_insert_of_notMem hgHiC, hk1, Finset.card_insert_of_notMem hgLoC]; omega
    have hsz5 : s5.size = s.size + 3 := by
      change (s4.heap.insert gArc (fun _ => .nil)).keys.card = s.heap.keys.card + 3
      have hk : (s4.heap.insert gArc (fun _ => .nil)).keys = insert gArc s4.heap.keys := by ext x; simp [Finmap.mem_keys]
      rw [hk, Finset.card_insert_of_notMem hgArcFresh]; exact congrArg (· + 1) hsz4
    have hsz6 : s6.size = s.size + 3 := by
      unfold PointerMachine.Store.size
      rw [hs6Heap, rows_union_card hdis6, hheap, rows_union_card hdis]
      have hk1 : c3.keys = insert gLo callRows.keys := by ext x; simp [c3, Finmap.mem_keys]
      have hk2 : c4.keys = insert gHi c3.keys := by ext x; simp [c4, Finmap.mem_keys]
      have hk3 : c6.keys = insert gArc c4.keys := by ext x; simp [c6, Finmap.mem_keys]
      rw [hk3, Finset.card_insert_of_notMem hgArcC, hk2, Finset.card_insert_of_notMem hgHiC,
        hk1, Finset.card_insert_of_notMem hgLoC]; omega
    have hsz7 : s7.size = s.size + 3 := by
      unfold PointerMachine.Store.size
      rw [hs7Heap, rows_union_card hdis7, hc7Card, hheap, rows_union_card hdis]; omega
    have hsz8 : s8.size = s.size + 3 := hsz7
    have hsz9 : s9.size = s.size + 3 := hsz7
    have hs9Keep : ∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rCurPt →
        reg ≠ g.rALeft → reg ≠ g.rPTk → reg ≠ g.rNextPt → reg ≠ g.rNextTk →
        reg ≠ g.rLo → reg ≠ g.rHi → reg ≠ g.rCell → reg ≠ g.rFlag →
        reg ≠ g.rT0 → reg ≠ g.rT1 → reg ≠ g.rT2 → reg ≠ g.rT3 → reg ≠ g.rT4 → reg ≠ g.rT5 →
        s9.reg reg = s.reg reg := by
      intro reg hA hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5
      simp only [s9, s8, Store.put, Function.update_of_ne hFl, Function.update_of_ne hCP, Function.update_of_ne hAL]
      rw [hs7Keep reg hAH hAT]
      simp only [s6, s5, Function.update_of_ne hA, Function.update_of_ne h0, Function.update_of_ne hC]
      rw [hs4Keep reg hH hA h0 h1 h2 h3 h4 h5, hs3Keep reg hL hA h0 h1 h2 h3 h4 h5]
      simp [s2, s1, Store.put, Function.update_of_ne hNT, Function.update_of_ne hNP, Function.update_of_ne hPT]
    have hs9Ar : s9.reg g.rAr = .ptr gArc := by
      simp only [s9, s8, Store.put, Function.update_apply, g.inj.eq_iff,
        show (1 : Fin 27) ≠ 20 by decide, show (1 : Fin 27) ≠ 12 by decide,
        show (1 : Fin 27) ≠ 13 by decide, ite_false]
      rw [hs7Keep g.rAr (g.ne (by decide)) (g.ne (by decide))]; simp [s6]
    have hs9Head : s9.reg g.rArcHead = s7.reg g.rArcHead := by
      simp [s9, s8, Store.put, g.inj.eq_iff]
    have hs9Tail : s9.reg g.rArcTail = s7.reg g.rArcTail := by
      simp [s9, s8, Store.put, g.inj.eq_iff]
    have hs9Cur : s9.reg g.rCurPt = nextPtW := by
      simp [s9, s8, Store.put, g.inj.eq_iff]
    have hs9ALeft : s9.reg g.rALeft = .ptr (tkAddr (tag p)) := by
      simp [s9, s8, Store.put, g.inj.eq_iff]
    have hs9Nil : s9.reg g.rNil = .nil := by
      simp [s9, Store.put, g.inj.eq_iff, hs8Nil]
    have hs9Flag : s9.reg g.rFlag = if s9.reg g.rCurPt = .nil then .scalar 1 else .nil := by
      rw [hs9Cur]; simp only [s9, Store.put, Function.update_self, hs8Nil]; simp [s8, Store.put]
    have hs9DR : s9.reg g.rDChRight = s.reg g.rDChRight :=
      hs9Keep g.rDChRight (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
    obtain ⟨t, callRows', order', addrs', workTail, hrunTail, hworkTail, htHeap, hdis', hpool',
        hcard', hpresTail, hchain', htKeep⟩ :=
      ih s9 c7 (gArc :: gHi :: gLo :: order) (addrs ++ [gArc]) (acc ++ [newArc]) (some p) r
        hs7Heap hdis7 (hs9Ar ▸ hpool7) hfrzSub7 hfrzDis7 hs9Nil hs9Flag (hs9Cur ▸ hrestPt) hpsIn'
        (fun q hq => by cases hq; exact hpIn) hrIn hs9ALeft (hs9DR ▸ hrTk)
        (hs9Head ▸ hs9Tail ▸ hchain7)
    have hstepBody' : (arcStreamStep12 g).Runs s s9 156 (s.size + 3) :=
      hstepBody.mono (by omega) (by rw [hsz1, hsz2, hsz3, hsz4, hsz5, hsz6, hsz7, hsz8]; omega)
    have hloop : (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (arcStreamStep12 g)).Runs s t _ _ :=
      Routine.while_step hbrLoop hstepBody' hrunTail
    have hnextEq : (ps.map (Row.ofPoint tag)).head?.or (r.map (Row.ofPoint tag)) =
        nextOpt.map (Row.ofPoint tag) := by cases ps <;> rfl
    have haccEq : (acc ++ [newArc]) ++
        (RecordKeys.arcStream ((some p).map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
          (ps.map (Row.ofPoint tag))).ret =
        acc ++ (RecordKeys.arcStream (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
          ((p :: ps).map (Row.ofPoint tag))).ret := by
      simp only [List.map_cons, RecordKeys.arcStream, newArc, hnextEq, List.append_assoc,
        List.singleton_append, Option.map_some]
    refine ⟨t, callRows', order', addrs', _,
      hloop.mono le_rfl (by rw [hsz9]; simp only [List.length_cons]; omega),
      by simp only [List.length_cons]; omega, htHeap, hdis', hpool',
      by simp only [List.length_cons]; omega,
      fun i hi => (hpresTail i hi).trans (hc7Pres i hi),
      haccEq ▸ hchain',
      fun reg hA hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5 =>
        (htKeep reg hA hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5).trans
          (hs9Keep reg hA hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5)⟩

theorem buildArcStream12_runs {R : ℕ} (g : CallRegs R)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets callRows frame : Rows 12} {order : List ℕ} {ps : List Point} {l r : Option Point}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (htkSub : ∀ i row, tickets.lookup i = some row → frame.lookup i = some row)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hpool : CallPool12 tickets callRows (s.reg g.rAr) order)
    (hnil : s.reg g.rNil = .nil)
    (hpt : PointList12 tkAddr tag frame (s.reg g.rCurPt) ps)
    (hpsIn : ∀ p ∈ ps, tag p ∈ lineSet)
    (hlIn : ∀ q, l = some q → tag q ∈ lineSet)
    (hrIn : ∀ q, r = some q → tag q ∈ lineSet)
    (hlTk : optTk tkAddr tag (s.reg g.rALeft) l)
    (hrTk : optTk tkAddr tag (s.reg g.rDChRight) r) :
    ∃ t callRows' order' work,
      (buildArcStream12 g).Runs s t work (s.size + 3 * ps.length) ∧
      work ≤ 160 * ps.length + 12 ∧
      t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
      CallPool12 tickets callRows' (t.reg g.rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + 3 * ps.length ∧
      (∀ i row, callRows.lookup i = some row → callRows'.lookup i = some row) ∧
      ArcListOwned12 tkAddr lineSet tag tickets callRows' (t.reg g.rArcHead)
        ((RecordKeys.arcStream (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
          (ps.map (Row.ofPoint tag))).ret) ∧
      (∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rCurPt →
        reg ≠ g.rALeft → reg ≠ g.rPTk → reg ≠ g.rNextPt → reg ≠ g.rNextTk →
        reg ≠ g.rLo → reg ≠ g.rHi → reg ≠ g.rCell → reg ≠ g.rFlag →
        reg ≠ g.rT0 → reg ≠ g.rT1 → reg ≠ g.rT2 → reg ≠ g.rT3 → reg ≠ g.rT4 → reg ≠ g.rT5 →
        t.reg reg = s.reg reg) := by
  let s1 := (s.put g.rArcHead .nil).put g.rArcTail .nil
  have ev1 : (ops [.assignment (.clear g.rArcHead), .assignment (.clear g.rArcTail)] : Script R 12).exec s =
      some s1 := rfl
  have step1 := ((ops [.assignment (.clear g.rArcHead), .assignment (.clear g.rArcTail)] : Script R 12).sound g.rT5 ev1).1
  have hcost1 : (ops [.assignment (.clear g.rArcHead), .assignment (.clear g.rArcTail)] : Script R 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  let s2 := s1.put g.rFlag (if s1.reg g.rCurPt = s1.reg g.rNil then .scalar 1 else .nil)
  have step2 := setEqFlag12_runs g.rCurPt g.rNil g.rFlag g.rT5 s1
  have hs2Keep : ∀ reg : Fin R, reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rFlag →
      s2.reg reg = s.reg reg := fun reg h1 h2 h3 => by
    simp [s2, s1, Store.put, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hs2Nil : s2.reg g.rNil = .nil := (hs2Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil
  have hs2Ar : s2.reg g.rAr = s.reg g.rAr := hs2Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2Cur : s2.reg g.rCurPt = s.reg g.rCurPt := hs2Keep g.rCurPt (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2AL : s2.reg g.rALeft = s.reg g.rALeft := hs2Keep g.rALeft (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2DR : s2.reg g.rDChRight = s.reg g.rDChRight := hs2Keep g.rDChRight (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2Flag : s2.reg g.rFlag = if s2.reg g.rCurPt = .nil then .scalar 1 else .nil := by
    simp [s2, s1, Store.put, g.inj.eq_iff, hnil]
  have hs2Head : s2.reg g.rArcHead = .nil := by simp [s2, s1, Store.put, g.inj.eq_iff]
  have hs2Tail : s2.reg g.rArcTail = .nil := by simp [s2, s1, Store.put, g.inj.eq_iff]
  obtain ⟨t, callRows', order', addrs', workL, hrunL, hworkL, htHeap, hdis', hpool', hcard',
      hpres, hchain', htKeep⟩ :=
    arcStreamLoop_runs g callRows.keys htkSub htkPts ps s2 callRows order [] [] l r
      hheap hdis (hs2Ar ▸ hpool) Finset.Subset.rfl (fun _ h => by cases h) hs2Nil hs2Flag
      (hs2Cur ▸ hpt) hpsIn hlIn hrIn (hs2AL ▸ hlTk) (hs2DR ▸ hrTk) ⟨hs2Head, hs2Tail⟩
  have hfull : (buildArcStream12 g).Runs s t _ _ :=
    Routine.seq_runs g.rT5 step1 (Routine.seq_runs g.rT5 step2 hrunL)
  refine ⟨t, callRows', order', _,
    hfull.mono le_rfl (by change max s.size (max s.size (s.size + 3 * ps.length)) ≤ _; omega),
    by omega, htHeap, hdis', hpool', hcard',
    fun i row rd => (hpres i (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))).trans rd,
    by simpa using hchain'.toList,
    fun reg hA hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5 =>
      (htKeep reg hA hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5).trans
        (hs2Keep reg hAH hAT hFl)⟩

/-- One iteration of `buildDescribe12`. -/
def describeStep12 {R : ℕ} (g : CallRegs R) : Routine R 12 :=
  let prepChunk : Script R 12 := ops [.read g.rCurCh 5 g.rDNextCh]
  let pickRight : Routine R 12 :=
    .branch (.equal g.rDNextCh g.rStopCh)
      ((assign (.copy g.rDRight g.rDChRight) : Script R 12).code g.rT5)
      ((ops [.read g.rDNextCh 2 g.rDChRight] : Script R 12).code g.rT5)
  let startArcs : Script R 12 := ops [.read g.rCurCh 1 g.rCurPt, .assignment (.copy g.rDLeft g.rALeft)]
  let readLast : Script R 12 := ops [.read g.rCurCh 3 g.rPTk]
  let readFirst : Script R 12 := ops [.read g.rCurCh 2 g.rPTk]
  let initRep : Script R 12 := ops [
    .write g.rCell 0 g.rLo, .write g.rCell 1 g.rHi, .write g.rCell 2 g.rArcHead,
    .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
    .assignment (.constant 2 g.rT0), .write g.rCell 11 g.rT0,
    .assignment (.copy g.rCell g.rAr)]
  let adv : Script R 12 := ops [
    .read g.rCurCh 3 g.rDLeft, .assignment (.copy g.rDNextCh g.rCurCh)]
  .seq g.rT5 (prepChunk.code g.rT5)
    (.seq g.rT5 pickRight
      (.seq g.rT5 (startArcs.code g.rT5)
        (.seq g.rT5 (buildArcStream12 g)
          (.seq g.rT5 (readLast.code g.rT5)
            (.seq g.rT5 (buildLowerKey12 g.rPTk g.rDChRight g.rLo g.rAr g.rNil g.rT0 g.rT1 g.rT2 g.rT3 g.rT4 g.rT5)
              (.seq g.rT5 (readFirst.code g.rT5)
                (.seq g.rT5 (buildUpperKey12 g.rPTk g.rDLeft g.rHi g.rAr g.rNil g.rT0 g.rT1 g.rT2 g.rT3 g.rT4 g.rT5)
                  (.seq g.rT5 (Barrier.allocReg g.rCell)
                    (.seq g.rT5 (initRep.code g.rT5)
                      (.seq g.rT5 (appendTail12 g.rRepHead g.rRepTail g.rCell g.rNil g.rT5 3)
                        (.seq g.rT5 (adv.code g.rT5)
                          (setEqFlag12 g.rCurCh g.rStopCh g.rFlag g.rT5))))))))))))

/-- Build `(RecordKeys.describe l r cs).ret` in forward order into `g.rRepHead`. -/
def buildDescribe12 {R : ℕ} (g : CallRegs R) : Routine R 12 :=
  let init : Script R 12 := ops [.assignment (.clear g.rRepHead), .assignment (.clear g.rRepTail)]
  .seq g.rT5 (init.code g.rT5)
    (.seq g.rT5 (setEqFlag12 g.rCurCh g.rStopCh g.rFlag g.rT5)
      (.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (describeStep12 g)))

private def describeCommit12 {R : ℕ} (g : CallRegs R) : Routine R 12 :=
  let initRep : Script R 12 := ops [
    .write g.rCell 0 g.rLo, .write g.rCell 1 g.rHi, .write g.rCell 2 g.rArcHead,
    .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
    .assignment (.constant 2 g.rT0), .write g.rCell 11 g.rT0,
    .assignment (.copy g.rCell g.rAr)]
  let adv : Script R 12 := ops [.read g.rCurCh 3 g.rDLeft, .assignment (.copy g.rDNextCh g.rCurCh)]
  .seq g.rT5 (Barrier.allocReg g.rCell)
    (.seq g.rT5 (initRep.code g.rT5)
      (.seq g.rT5 (appendTail12 g.rRepHead g.rRepTail g.rCell g.rNil g.rT5 3)
        (.seq g.rT5 (adv.code g.rT5)
          (setEqFlag12 g.rCurCh g.rStopCh g.rFlag g.rT5))))

private theorem describeCommit12_runs {R : ℕ} (g : CallRegs R)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets frame : Rows 12} {stopW : Word} (frozen : Finset ℕ)
    (s8 : PointerMachine.Store R 12) (c8 : Rows 12) (ord8 addrs : List ℕ)
    (acc : List RecordKeys.Report) (chPtr gLo gHi : ℕ) (chRow : Fin 12 → Word)
    (nextChW : Word) (lastPt : Point) (newRep : RecordKeys.Report)
    (hheap : s8.heap = c8 ∪ frame) (hdis : c8.Disjoint frame)
    (hpool : CallPool12 tickets c8 (s8.reg g.rAr) ord8)
    (hfrzSub : frozen ⊆ c8.keys) (hfrzDis : ∀ a ∈ addrs, a ∉ frozen)
    (hnil : s8.reg g.rNil = .nil) (hstop : s8.reg g.rStopCh = stopW)
    (hcur : s8.reg g.rCurCh = .ptr chPtr) (hrdChFr : frame.lookup chPtr = some chRow)
    (hr3 : chRow 3 = .ptr (tkAddr (tag lastPt)))
    (hnch : s8.reg g.rDNextCh = nextChW)
    (hlo : s8.reg g.rLo = .ptr gLo) (hhi : s8.reg g.rHi = .ptr gHi)
    (hloMem : gLo ∈ c8.keys) (hhiMem : gHi ∈ c8.keys)
    (harcsIn : ∀ a, s8.reg g.rArcHead = .ptr a → a ∈ c8.keys)
    (hkeyLo : KeyOwned12 tickets c8 gLo newRep.lo) (hkeyHi : KeyOwned12 tickets c8 gHi newRep.hi)
    (vlo : ∀ q ∈ newRep.lo.origin, q.Valid tag) (vhi : ∀ q ∈ newRep.hi.origin, q.Valid tag)
    (harcs : ArcListOwned12 tkAddr lineSet tag tickets c8 (s8.reg g.rArcHead) newRep.arcs)
    (hchain : ReportChain12 tkAddr lineSet tag tickets c8 addrs (s8.reg g.rRepHead) (s8.reg g.rRepTail) acc) :
    ∃ s13 c11 ord11 gRep,
      (describeCommit12 g).Runs s8 s13 35 (s8.size + 1) ∧
      s13.heap = c11 ∪ frame ∧ c11.Disjoint frame ∧
      CallPool12 tickets c11 (s13.reg g.rAr) ord11 ∧
      c11.keys.card = c8.keys.card + 1 ∧
      s13.size = s8.size + 1 ∧
      frozen ⊆ c11.keys ∧ (∀ a ∈ addrs ++ [gRep], a ∉ frozen) ∧
      (∀ i ∈ frozen, c11.lookup i = c8.lookup i) ∧
      s13.reg g.rNil = .nil ∧ s13.reg g.rStopCh = stopW ∧
      s13.reg g.rCurCh = nextChW ∧
      s13.reg g.rDLeft = .ptr (tkAddr (tag lastPt)) ∧
      s13.reg g.rFlag = (if s13.reg g.rCurCh = stopW then .scalar 1 else .nil) ∧
      ReportChain12 tkAddr lineSet tag tickets c11 (addrs ++ [gRep])
        (s13.reg g.rRepHead) (s13.reg g.rRepTail) (acc ++ [newRep]) ∧
      (∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rCurCh → reg ≠ g.rDLeft →
        reg ≠ g.rRepHead → reg ≠ g.rRepTail → reg ≠ g.rCell → reg ≠ g.rFlag → reg ≠ g.rT0 →
        s13.reg reg = s8.reg reg) := by
  let gRep := s8.heap.keys.sup Nat.succ
  have hgRepFresh : gRep ∉ s8.heap.keys := fresh_notMem s8.heap
  have hgRepC : gRep ∉ c8.keys := fun m => hgRepFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
  have hgRepF : gRep ∉ frame.keys := fun m => hgRepFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let s9 : PointerMachine.Store R 12 := ⟨Function.update s8.reg g.rCell (.ptr gRep), s8.heap.insert gRep (fun _ => .nil)⟩
  have step9 := Barrier.allocReg_runs s8 g.rCell
  let rowRep : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ => .nil)
        0 (.ptr gLo)) 1 (.ptr gHi)) 2 (s8.reg g.rArcHead)) 3 .nil) 10 (s8.reg g.rAr)) 11 (.scalar 2)
  let s10 : PointerMachine.Store R 12 :=
    ⟨Function.update (Function.update s9.reg g.rT0 (.scalar 2)) g.rAr (.ptr gRep), s8.heap.insert gRep rowRep⟩
  have ev10 : (ops [
      .write g.rCell 0 g.rLo, .write g.rCell 1 g.rHi, .write g.rCell 2 g.rArcHead,
      .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
      .assignment (.constant 2 g.rT0), .write g.rCell 11 g.rT0,
      .assignment (.copy g.rCell g.rAr)] : Script R 12).exec s9 = some s10 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, g.inj.eq_iff,
      s9, hlo, hhi, hnil, s10, rowRep]
  have step10 := ((ops [
      .write g.rCell 0 g.rLo, .write g.rCell 1 g.rHi, .write g.rCell 2 g.rArcHead,
      .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
      .assignment (.constant 2 g.rT0), .write g.rCell 11 g.rT0,
      .assignment (.copy g.rCell g.rAr)] : Script R 12).sound g.rT5 ev10).1
  have hcost10 : (ops [
      .write g.rCell 0 g.rLo, .write g.rCell 1 g.rHi, .write g.rCell 2 g.rArcHead,
      .write g.rCell 3 g.rNil, .write g.rCell 10 g.rAr,
      .assignment (.constant 2 g.rT0), .write g.rCell 11 g.rT0,
      .assignment (.copy g.rCell g.rAr)] : Script R 12).cost ≤ 16 := by simp [ops, Script.cost]
  let c10 := c8.insert gRep rowRep
  have hs10Heap : s10.heap = c10 ∪ frame := by
    change s8.heap.insert gRep rowRep = _
    rw [hheap, rows_insert_union (fun m => hgRepF (Finmap.mem_keys.mpr m))]
  have hdis10 : c10.Disjoint frame := rows_disjoint_insert_left hdis (fun m => hgRepF (Finmap.mem_keys.mpr m))
  have hpool10 : CallPool12 tickets c10 (.ptr gRep) (gRep :: ord8) := by
    refine hpool.pushFresh hgRepC (by simp [rowRep]) fun f a hptr => ?_
    fin_cases f <;> simp [rowRep] at hptr
    · subst hptr; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hloMem)
    · subst hptr; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hhiMem)
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (harcsIn a hptr))
  have hs10RepH : s10.reg g.rRepHead = s8.reg g.rRepHead := by simp [s10, s9, g.inj.eq_iff]
  have hs10RepT : s10.reg g.rRepTail = s8.reg g.rRepTail := by simp [s10, s9, g.inj.eq_iff]
  have hs10Cell : s10.reg g.rCell = .ptr gRep := by simp [s10, s9, g.inj.eq_iff]
  have hs10Nil : s10.reg g.rNil = .nil := by simp [s10, s9, g.inj.eq_iff, hnil]
  have hc10Card : c10.keys.card = c8.keys.card + 1 := by
    have hk : c10.keys = insert gRep c8.keys := by ext x; simp [c10, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgRepC]
  have hc10Sub : c8.keys ⊆ c10.keys := fun x hx => by simp [c10, Finmap.mem_keys, Finmap.mem_keys.mp hx]
  have hgRepNotFrz : gRep ∉ frozen := fun m => hgRepC (hfrzSub m)
  have hfrzDis' : ∀ a ∈ addrs ++ [gRep], a ∉ frozen := fun a ha => by
    rcases List.mem_append.mp ha with h1 | h2
    · exact hfrzDis a h1
    · obtain rfl := List.mem_singleton.mp h2; exact hgRepNotFrz
  have hc10Pres : ∀ i ∈ frozen, c10.lookup i = c8.lookup i := fun i hi =>
    Finmap.lookup_insert_of_ne _ (fun eq => hgRepC (eq ▸ hfrzSub hi))
  have hstep11 : ∃ s11 c11,
      (appendTail12 g.rRepHead g.rRepTail g.rCell g.rNil g.rT5 3).Runs s10 s11 6 s10.size ∧
      s11.heap = c11 ∪ frame ∧ c11.Disjoint frame ∧
      CallPool12 tickets c11 (.ptr gRep) (gRep :: ord8) ∧
      c11.keys.card = c8.keys.card + 1 ∧
      frozen ⊆ c11.keys ∧ (∀ i ∈ frozen, c11.lookup i = c8.lookup i) ∧
      ReportChain12 tkAddr lineSet tag tickets c11 (addrs ++ [gRep]) (s11.reg g.rRepHead) (s11.reg g.rRepTail)
        (acc ++ [newRep]) ∧
      (∀ reg : Fin R, reg ≠ g.rRepHead → reg ≠ g.rRepTail → s11.reg reg = s10.reg reg) := by
    cases htw : s8.reg g.rRepTail with
    | nil =>
      have hch8' : ReportChain12 tkAddr lineSet tag tickets c8 addrs (s8.reg g.rRepHead) .nil acc := htw ▸ hchain
      obtain ⟨rfl, rfl, _, _, hch⟩ := hch8'.snoc hgRepC (row := rowRep) (r := newRep) (uLo := gLo) (uHi := gHi)
        (arcsW := s8.reg g.rArcHead)
        (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep])
        hkeyLo hkeyHi vlo vhi harcs
      have hrun11 := appendTail12_runs_nil g.rRepHead g.rRepTail g.rCell g.rNil g.rT5
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        3 s10 (hs10RepT.trans htw) hs10Nil hs10Cell
      refine ⟨_, c10, hrun11, hs10Heap, hdis10, hpool10, hc10Card, hfrzSub.trans hc10Sub, hc10Pres, ?_, ?_⟩
      · simpa [Store.put, g.inj.eq_iff] using hch
      · intro reg h1 h2; simp [Store.put, Function.update_of_ne h1, Function.update_of_ne h2]
    | scalar x =>
      have hch8' : ReportChain12 tkAddr lineSet tag tickets c8 addrs (s8.reg g.rRepHead) (.scalar x) acc := htw ▸ hchain
      have hbad := hch8'.snoc hgRepC (row := rowRep) (r := newRep) (uLo := gLo) (uHi := gHi)
        (arcsW := s8.reg g.rArcHead)
        (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep])
        hkeyLo hkeyHi vlo vhi harcs
      exact False.elim (by cases hbad.2.2.2.1)
    | ptr tPtr =>
      have hch8' : ReportChain12 tkAddr lineSet tag tickets c8 addrs (s8.reg g.rRepHead) (.ptr tPtr) acc := htw ▸ hchain
      obtain ⟨tRow, rdT, hch⟩ := hch8'.snoc hgRepC (row := rowRep) (r := newRep) (uLo := gLo) (uHi := gHi)
        (arcsW := s8.reg g.rArcHead)
        (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep]) (by simp [rowRep])
        hkeyLo hkeyHi vlo vhi harcs
      have htMemC10 : tPtr ∈ c10 := Finmap.mem_of_lookup_eq_some rdT
      have htNotF : tPtr ∉ frame := fun m => hdis10 tPtr htMemC10 m
      have hrdTS : s10.heap.lookup tPtr = some tRow := by rw [hs10Heap, Finmap.lookup_union_left htMemC10, rdT]
      have hrun11 := appendTail12_runs_ptr g.rRepHead g.rRepTail g.rCell g.rNil g.rT5
        (g.ne (by decide)) 3 s10 (hs10RepT.trans htw) hs10Nil hs10Cell hrdTS
      let c11 := c10.insert tPtr (Function.update tRow 3 (.ptr gRep))
      have htMemAddrs : tPtr ∈ addrs := by
        rcases hchain.tail_info with ⟨_, _, _, htN⟩ | ⟨tP, _, htw', hmemA, _, _, _⟩
        · rw [htw] at htN; cases htN
        · rw [htw] at htw'; obtain rfl := Word.ptr.inj htw'; exact hmemA
      have hc11Keys : c11.keys = c10.keys := by
        ext x; simp [c11, Finmap.mem_keys]; intro eq; subst eq; exact htMemC10
      have hpool11 : CallPool12 tickets c11 (.ptr gRep) (gRep :: ord8) := by
        have h3 : (3 : Fin 12) = Fin.castAdd 2 (3 : Fin 10) := rfl
        have hmemG : gRep ∈ c10.keys := by simp [c10, Finmap.mem_keys]
        simpa [c11, h3] using hpool10.updateLink rdT (f := (3 : Fin 10)) hmemG
      refine ⟨_, c11, hrun11, ?_, rows_disjoint_insert_left hdis10 htNotF, hpool11, hc11Keys ▸ hc10Card,
        hc11Keys.symm ▸ hfrzSub.trans hc10Sub, ?_, ?_, ?_⟩
      · change s10.heap.insert tPtr _ = _; rw [hs10Heap, rows_insert_union htNotF]
      · intro i hi
        have hneIT : i ≠ tPtr := fun eq => hfrzDis tPtr htMemAddrs (eq ▸ hi)
        exact (Finmap.lookup_insert_of_ne _ hneIT).trans (hc10Pres i hi)
      · simpa [g.inj.eq_iff, hs10RepH] using hch
      · intro reg _ h2; exact Function.update_of_ne h2 ..
  obtain ⟨s11, c11, step11, hs11Heap, hdis11, hpool11, hc11Card, hfrzSub11, hc11Pres, hchain11, hs11Keep⟩ := hstep11
  have hs11Cur : s11.reg g.rCurCh = .ptr chPtr := by
    rw [hs11Keep g.rCurCh (g.ne (by decide)) (g.ne (by decide))]; simp [s10, s9, g.inj.eq_iff, hcur]
  have hs11NCh : s11.reg g.rDNextCh = nextChW := by
    rw [hs11Keep g.rDNextCh (g.ne (by decide)) (g.ne (by decide))]; simp [s10, s9, g.inj.eq_iff, hnch]
  have hrdChS11 : s11.heap.lookup chPtr = some chRow := by
    have hnc11 : chPtr ∉ c11 := fun m => hdis11 chPtr m (Finmap.mem_of_lookup_eq_some hrdChFr)
    rw [hs11Heap, Finmap.lookup_union_right hnc11, hrdChFr]
  let s12 := (s11.put g.rDLeft (.ptr (tkAddr (tag lastPt)))).put g.rCurCh nextChW
  have ev12 : (ops [.read g.rCurCh 3 g.rDLeft, .assignment (.copy g.rDNextCh g.rCurCh)] :
      Script R 12).exec s11 = some s12 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, g.inj.eq_iff,
      hs11Cur, hrdChS11, hr3, hs11NCh, s12]
  have step12 := ((ops [.read g.rCurCh 3 g.rDLeft, .assignment (.copy g.rDNextCh g.rCurCh)] :
    Script R 12).sound g.rT5 ev12).1
  have hcost12 : (ops [.read g.rCurCh 3 g.rDLeft, .assignment (.copy g.rDNextCh g.rCurCh)] :
      Script R 12).cost ≤ 4 := by simp [ops, Script.cost]
  let s13 := s12.put g.rFlag (if s12.reg g.rCurCh = s12.reg g.rStopCh then .scalar 1 else .nil)
  have step13 := setEqFlag12_runs g.rCurCh g.rStopCh g.rFlag g.rT5 s12
  have hrun : (describeCommit12 g).Runs s8 s13 _ _ :=
    Routine.seq_runs g.rT5 step9
      (Routine.seq_runs g.rT5 step10
        (Routine.seq_runs g.rT5 step11
          (Routine.seq_runs g.rT5 step12 step13)))
  have hsz9 : s9.size = s8.size + 1 := by
    change (s8.heap.insert gRep (fun _ => .nil)).keys.card = s8.heap.keys.card + 1
    have hk : (s8.heap.insert gRep (fun _ => .nil)).keys = insert gRep s8.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgRepFresh]
  have hsz10 : s10.size = s8.size + 1 := by
    unfold PointerMachine.Store.size
    rw [hs10Heap, rows_union_card hdis10, hc10Card, hheap, rows_union_card hdis]; omega
  have hsz11 : s11.size = s8.size + 1 := by
    unfold PointerMachine.Store.size
    rw [hs11Heap, rows_union_card hdis11, hc11Card, hheap, rows_union_card hdis]; omega
  have hs13Keep : ∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rCurCh → reg ≠ g.rDLeft →
      reg ≠ g.rRepHead → reg ≠ g.rRepTail → reg ≠ g.rCell → reg ≠ g.rFlag → reg ≠ g.rT0 →
      s13.reg reg = s8.reg reg := by
    intro reg hA hCC hDL hRH hRT hC hFl h0
    simp only [s13, s12, Store.put, Function.update_of_ne hFl, Function.update_of_ne hCC, Function.update_of_ne hDL]
    rw [hs11Keep reg hRH hRT]
    simp [s10, s9, Function.update_of_ne hA, Function.update_of_ne h0, Function.update_of_ne hC]
  have hs12Stop : s12.reg g.rStopCh = stopW := by
    simp only [s12, Store.put, Function.update_apply, g.inj.eq_iff,
      show (3 : Fin 27) ≠ 2 by decide, show (3 : Fin 27) ≠ 4 by decide, ite_false]
    rw [hs11Keep g.rStopCh (g.ne (by decide)) (g.ne (by decide))]
    simp [s10, s9, g.inj.eq_iff, hstop]
  have hs13Ar : s13.reg g.rAr = .ptr gRep := by
    simp only [s13, s12, Store.put, Function.update_apply, g.inj.eq_iff,
      show (1 : Fin 27) ≠ 20 by decide, show (1 : Fin 27) ≠ 2 by decide,
      show (1 : Fin 27) ≠ 4 by decide, ite_false]
    rw [hs11Keep g.rAr (g.ne (by decide)) (g.ne (by decide))]; simp [s10]
  have hs13Cur : s13.reg g.rCurCh = nextChW := by simp [s13, s12, Store.put, g.inj.eq_iff]
  have hs13DL : s13.reg g.rDLeft = .ptr (tkAddr (tag lastPt)) := by simp [s13, s12, Store.put, g.inj.eq_iff]
  have hs13RepH : s13.reg g.rRepHead = s11.reg g.rRepHead := by simp [s13, s12, Store.put, g.inj.eq_iff]
  have hs13RepT : s13.reg g.rRepTail = s11.reg g.rRepTail := by simp [s13, s12, Store.put, g.inj.eq_iff]
  have hs13Flag : s13.reg g.rFlag = if s13.reg g.rCurCh = stopW then .scalar 1 else .nil := by
    rw [hs13Cur]; simp only [s13, Store.put, Function.update_self, hs12Stop]; simp [s12, Store.put]
  refine ⟨s13, c11, gRep :: ord8, gRep,
    hrun.mono (by omega) (by change max _ (max s9.size (max s10.size (max s11.size s11.size))) ≤ _; rw [hsz9, hsz10, hsz11]; omega),
    hs11Heap, hdis11, hs13Ar ▸ hpool11, hc11Card, hsz11, hfrzSub11, hfrzDis', hc11Pres,
    (hs13Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil,
    (hs13Keep g.rStopCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hstop,
    hs13Cur, hs13DL, hs13Flag, hs13RepH ▸ hs13RepT ▸ hchain11, hs13Keep⟩

private theorem describeStep12_runs {R : ℕ} (g : CallRegs R)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets frame : Rows 12} {stopW : Word} (frozen : Finset ℕ)
    (htkSub : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (s : PointerMachine.Store R 12) (callRows : Rows 12) (order addrs : List ℕ)
    (acc : List RecordKeys.Report) (p : Point) (ps : List Point) (rest : List (List Point))
    (l r : Option Point)
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (hpool : CallPool12 tickets callRows (s.reg g.rAr) order)
    (hfrzSub : frozen ⊆ callRows.keys) (hfrzDis : ∀ a ∈ addrs, a ∉ frozen)
    (hnil : s.reg g.rNil = .nil) (hstop : s.reg g.rStopCh = stopW)
    (hslice : ChunkSlice12 tkAddr tag frame stopW (s.reg g.rCurCh) ((p :: ps) :: rest))
    (hcsIn : ∀ c ∈ (p :: ps) :: rest, ∀ q ∈ c, tag q ∈ lineSet)
    (hlIn : ∀ q, l = some q → tag q ∈ lineSet)
    (hrIn : ∀ q, r = some q → tag q ∈ lineSet)
    (hlTk : optTk tkAddr tag (s.reg g.rDLeft) l)
    (hrTk : optTk tkAddr tag (s.reg g.rDRight) r)
    (hchain : ReportChain12 tkAddr lineSet tag tickets callRows addrs (s.reg g.rRepHead) (s.reg g.rRepTail) acc) :
    let lastPt := (p :: ps).getLastD p
    let chRightOpt : Option Point := (rest.head?.bind List.head?).or r
    let newRep : RecordKeys.Report :=
      ⟨(p :: ps).map (Row.ofPoint tag),
        RecordKeys.lower (Row.ofPoint tag lastPt) (chRightOpt.map (Row.ofPoint tag)),
        RecordKeys.upper (Row.ofPoint tag p) (l.map (Row.ofPoint tag)),
        (RecordKeys.arcStream (l.map (Row.ofPoint tag)) (chRightOpt.map (Row.ofPoint tag))
          ((p :: ps).map (Row.ofPoint tag))).ret⟩
    ∃ s' callRows' order' gRep wStep,
      (describeStep12 g).Runs s s' wStep (s.size + 3 * ((p :: ps).length + 1)) ∧
      wStep ≤ 185 * ((p :: ps).length + 1) ∧
      s'.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
      CallPool12 tickets callRows' (s'.reg g.rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + 3 * ((p :: ps).length + 1) ∧
      s'.size = s.size + 3 * ((p :: ps).length + 1) ∧
      frozen ⊆ callRows'.keys ∧ (∀ a ∈ addrs ++ [gRep], a ∉ frozen) ∧
      (∀ i ∈ frozen, callRows'.lookup i = callRows.lookup i) ∧
      s'.reg g.rNil = .nil ∧ s'.reg g.rStopCh = stopW ∧
      s'.reg g.rFlag = (if s'.reg g.rCurCh = stopW then .scalar 1 else .nil) ∧
      ChunkSlice12 tkAddr tag frame stopW (s'.reg g.rCurCh) rest ∧
      optTk tkAddr tag (s'.reg g.rDLeft) (some lastPt) ∧
      optTk tkAddr tag (s'.reg g.rDRight) r ∧
      ReportChain12 tkAddr lineSet tag tickets callRows' (addrs ++ [gRep])
        (s'.reg g.rRepHead) (s'.reg g.rRepTail) (acc ++ [newRep]) ∧
      (∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rCurCh → reg ≠ g.rDLeft →
        reg ≠ g.rRepHead → reg ≠ g.rRepTail → reg ≠ g.rDNextCh → reg ≠ g.rDChRight →
        reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rCurPt → reg ≠ g.rALeft →
        reg ≠ g.rPTk → reg ≠ g.rNextPt → reg ≠ g.rNextTk → reg ≠ g.rLo → reg ≠ g.rHi →
        reg ≠ g.rCell → reg ≠ g.rFlag →
        reg ≠ g.rT0 → reg ≠ g.rT1 → reg ≠ g.rT2 → reg ≠ g.rT3 → reg ≠ g.rT4 → reg ≠ g.rT5 →
        s'.reg reg = s.reg reg) := by
  have hdLo : [g.rPTk, g.rDChRight, g.rLo, g.rAr, g.rNil, g.rT0, g.rT1, g.rT2, g.rT3, g.rT4, g.rT5].Nodup :=
    g.nodup_map (idxs := [14, 9, 17, 1, 0, 21, 22, 23, 24, 25, 26]) (by decide)
  have hdHi : [g.rPTk, g.rDLeft, g.rHi, g.rAr, g.rNil, g.rT0, g.rT1, g.rT2, g.rT3, g.rT4, g.rT5].Nodup :=
    g.nodup_map (idxs := [14, 4, 18, 1, 0, 21, 22, 23, 24, 25, 26]) (by decide)
  obtain ⟨chPtr, chRow, ptHead, nextChW, p0, ps0, hcurPtr, _, hrdChFr, hptsEq,
    hr1, hr2, hr3, hr5, hptList, hrestSlice⟩ := hslice
  obtain ⟨rfl, rfl⟩ := List.cons.inj hptsEq
  have hptsIn : ∀ q ∈ p :: ps, tag q ∈ lineSet := fun q hq => hcsIn (p :: ps) (.head _) q hq
  have hrestIn : ∀ c ∈ rest, ∀ q ∈ c, tag q ∈ lineSet := fun c hc => hcsIn c (.tail _ hc)
  let lastPt := (p :: ps).getLastD p
  have hpIn : tag p ∈ lineSet := hptsIn p (.head _)
  have hlastIn : tag lastPt ∈ lineSet := hptsIn lastPt (by
    cases ps with
    | nil => simp [lastPt]
    | cons x xs =>
      have : (p :: x :: xs).getLastD p = (p :: x :: xs).getLast (by simp) := by
        simp [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil]
      rw [show lastPt = _ from this]; exact List.getLast_mem _)
  have hchNotC : chPtr ∉ callRows := fun m => hdis chPtr m (Finmap.mem_of_lookup_eq_some hrdChFr)
  have hrdChS : s.heap.lookup chPtr = some chRow := by rw [hheap, Finmap.lookup_union_right hchNotC, hrdChFr]
  -- Step 1: read curCh[5] -> rDNextCh
  let s1 := s.put g.rDNextCh nextChW
  have ev1 : (ops [.read g.rCurCh 5 g.rDNextCh] : Script R 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hcurPtr, hrdChS, hr5, s1]
  have step1 := ((ops [.read g.rCurCh 5 g.rDNextCh] : Script R 12).sound g.rT5 ev1).1
  have hcost1 : (ops [.read g.rCurCh 5 g.rDNextCh] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  -- Step 2: pickRight -> rDChRight
  let chRightOpt : Option Point := (rest.head?.bind List.head?).or r
  have hchRightIn : ∀ q, chRightOpt = some q → tag q ∈ lineSet := by
    intro q hq; cases rest with
    | nil => exact hrIn q hq
    | cons c2 cs2 =>
      obtain ⟨_, _, _, _, p2, ps2, _, _, _, hc2Eq, _⟩ := hrestSlice
      subst hc2Eq
      simp only [chRightOpt, List.head?_cons, Option.bind_some] at hq
      cases hq; exact hrestIn (q :: ps2) (.head _) q (.head _)
  let chRightW : Word := Option.elim chRightOpt .nil (fun q => .ptr (tkAddr (tag q)))
  let s2 := s1.put g.rDChRight chRightW
  have hs1Stop : s1.reg g.rStopCh = stopW := by simp [s1, Store.put, g.inj.eq_iff, hstop]
  have hs1DR : s1.reg g.rDRight = s.reg g.rDRight := by simp [s1, Store.put, g.inj.eq_iff]
  have hs1NCh : s1.reg g.rDNextCh = nextChW := Function.update_self ..
  have step2 : (Routine.branch (.equal g.rDNextCh g.rStopCh)
      ((assign (.copy g.rDRight g.rDChRight) : Script R 12).code g.rT5)
      ((ops [.read g.rDNextCh 2 g.rDChRight] : Script R 12).code g.rT5)).Runs s1 s2 4 s1.size := by
    cases rest with
    | nil =>
      have hnw : nextChW = stopW := hrestSlice
      have hbr : (Comparison.equal g.rDNextCh g.rStopCh).target s1 = some true := by
        simp [Comparison.target, hs1NCh, hnw, hs1Stop]
      have hdr : s1.reg g.rDRight = chRightW := by
        rw [hs1DR]; cases r with | none => exact hrTk | some q => exact hrTk
      have hev : (assign (.copy g.rDRight g.rDChRight) : Script R 12).exec s1 = some s2 := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, hdr, s2]
      exact (Routine.branch_runs hbr ((assign (.copy g.rDRight g.rDChRight) : Script R 12).sound g.rT5 hev).1).mono
        (by simp [assign, Script.cost]) (max_self _).le
    | cons c2 cs2 =>
      obtain ⟨ptr2, row2, _, _, p2, ps2, hptr2, hneStop2, hrd2Fr, hc2Eq, _, hr22, _⟩ := hrestSlice
      subst hc2Eq
      have hneS : nextChW ≠ stopW := hptr2.symm ▸ hneStop2
      have hbr : (Comparison.equal g.rDNextCh g.rStopCh).target s1 = some false := by
        simp [Comparison.target, hs1NCh, hs1Stop, hneS]
      have hnotC2 : ptr2 ∉ callRows := fun m => hdis ptr2 m (Finmap.mem_of_lookup_eq_some hrd2Fr)
      have hrd2S : s1.heap.lookup ptr2 = some row2 := by
        change s.heap.lookup ptr2 = some row2
        rw [hheap, Finmap.lookup_union_right hnotC2, hrd2Fr]
      have hev : (ops [.read g.rDNextCh 2 g.rDChRight] : Script R 12).exec s1 = some s2 := by
        simp [ops, Script.exec, Atom.exec, hs1NCh, hptr2, hrd2S, hr22, s2, chRightW, chRightOpt]
      exact (Routine.branch_runs hbr ((ops [.read g.rDNextCh 2 g.rDChRight] : Script R 12).sound g.rT5 hev).1).mono
        (by simp [ops, Script.cost]) (max_self _).le
  -- Step 3: startArcs
  let s3 := (s2.put g.rCurPt ptHead).put g.rALeft (s.reg g.rDLeft)
  have ev3 : (ops [.read g.rCurCh 1 g.rCurPt, .assignment (.copy g.rDLeft g.rALeft)] :
      Script R 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, g.inj.eq_iff,
      s2, s1, hcurPtr, hrdChS, hr1, s3]
  have step3 := ((ops [.read g.rCurCh 1 g.rCurPt, .assignment (.copy g.rDLeft g.rALeft)] :
    Script R 12).sound g.rT5 ev3).1
  have hcost3 : (ops [.read g.rCurCh 1 g.rCurPt, .assignment (.copy g.rDLeft g.rALeft)] :
      Script R 12).cost ≤ 4 := by simp [ops, Script.cost]
  -- Step 4: buildArcStream12
  have hs3Ar : s3.reg g.rAr = s.reg g.rAr := by simp [s3, s2, s1, Store.put, g.inj.eq_iff]
  have hs3Nil : s3.reg g.rNil = .nil := by simp [s3, s2, s1, Store.put, g.inj.eq_iff, hnil]
  have hs3CurPt : s3.reg g.rCurPt = ptHead := by simp [s3, Store.put, g.inj.eq_iff]
  have hs3ALeft : s3.reg g.rALeft = s.reg g.rDLeft := Function.update_self ..
  have hs3ChR : s3.reg g.rDChRight = chRightW := by simp [s3, s2, Store.put, g.inj.eq_iff]
  have hs3ChROpt : optTk tkAddr tag (s3.reg g.rDChRight) chRightOpt := by
    rw [hs3ChR]; dsimp only [chRightW]; cases chRightOpt <;> rfl
  obtain ⟨s4, c4, ord4, wArcs, step4, hwArcs, hs4Heap, hdis4, hpool4, hc4Card, hc4Pres, harcs4, hs4Keep⟩ :=
    buildArcStream12_runs g s3 hheap hdis htkSub htkPts (hs3Ar ▸ hpool) hs3Nil
      (hs3CurPt ▸ hptList) hptsIn hlIn hchRightIn (hs3ALeft ▸ hlTk) hs3ChROpt
  have hs4KeepL : ∀ i : Fin 27,
      i ∉ ([1, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] : List (Fin 27)) →
      s4.reg (g.reg i) = s3.reg (g.reg i) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    exact hs4Keep (g.reg i) (g.ne hi.1) (g.ne hi.2.1) (g.ne hi.2.2.1) (g.ne hi.2.2.2.1)
      (g.ne hi.2.2.2.2.1) (g.ne hi.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hs4ChCur : s4.reg g.rCurCh = .ptr chPtr := by
    rw [hs4KeepL 2 (by decide)]; simp [s3, s2, s1, Store.put, g.inj.eq_iff, hcurPtr]
  have hrdChS4 : s4.heap.lookup chPtr = some chRow := by
    have hnc4 : chPtr ∉ c4 := fun m => hdis4 chPtr m (Finmap.mem_of_lookup_eq_some hrdChFr)
    rw [hs4Heap, Finmap.lookup_union_right hnc4, hrdChFr]
  -- Step 5: readLast (curCh[3] -> rPTk)
  let s5 := s4.put g.rPTk (.ptr (tkAddr (tag lastPt)))
  have ev5 : (ops [.read g.rCurCh 3 g.rPTk] : Script R 12).exec s4 = some s5 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs4ChCur, hrdChS4, hr3, s5, lastPt]
  have step5 := ((ops [.read g.rCurCh 3 g.rPTk] : Script R 12).sound g.rT5 ev5).1
  have hcost5 : (ops [.read g.rCurCh 3 g.rPTk] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  -- Step 6: buildLowerKey12 (last, chRightOpt) -> g.rLo
  have hs5Nil : s5.reg g.rNil = .nil := by
    simp only [s5, Store.put, Function.update_apply, g.inj.eq_iff, show (0 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs4KeepL 0 (by decide)]; exact hs3Nil
  have hs5Ar : s5.reg g.rAr = s4.reg g.rAr := by simp [s5, Store.put, g.inj.eq_iff]
  have hs5ChR : s5.reg g.rDChRight = chRightW := by
    simp only [s5, Store.put, Function.update_apply, g.inj.eq_iff, show (9 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs4KeepL 9 (by decide)]; exact hs3ChR
  have hs5RArg : match chRightOpt.map (Row.ofPoint tag) with
      | none => s5.reg g.rDChRight = .nil
      | some b => ∃ pb, s5.reg g.rDChRight = .ptr pb ∧ PointAt12 tickets pb b := by
    rw [hs5ChR]; cases hcr : chRightOpt with
    | none => simp [chRightW, hcr]
    | some q => exact ⟨tkAddr (tag q), by simp [chRightW, hcr], htkPts q (hchRightIn q hcr)⟩
  obtain ⟨s6, rowLo, step6, hgLoC, hgLoF, hs6Heap, hdis6, hs6Lo, hs6Ar, hpool6, hkeyLo6, hs6Keep⟩ :=
    buildLowerKey12_runs hdLo s5 hs4Heap hdis4 htkSub (hs5Ar ▸ hpool4) hs5Nil
      (htkPts lastPt hlastIn) (Function.update_self ..) hs5RArg
  set gLo := s5.heap.keys.sup Nat.succ
  let c6 := c4.insert gLo rowLo
  have hs6KeepL : ∀ i : Fin 27, i ∉ ([17, 1, 21, 22, 23, 24, 25, 26] : List (Fin 27)) →
      s6.reg (g.reg i) = s5.reg (g.reg i) := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    exact hs6Keep (g.reg i) (g.ne hi.1) (g.ne hi.2.1) (g.ne hi.2.2.1) (g.ne hi.2.2.2.1)
      (g.ne hi.2.2.2.2.1) (g.ne hi.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2)
  -- Step 7: readFirst (curCh[2] -> rPTk)
  have hs6Cur : s6.reg g.rCurCh = .ptr chPtr := by
    rw [hs6KeepL 2 (by decide)]; simp [s5, Store.put, g.inj.eq_iff, hs4ChCur]
  have hrdChS6 : s6.heap.lookup chPtr = some chRow := by
    have hnc6 : chPtr ∉ c6 := fun m => hdis6 chPtr m (Finmap.mem_of_lookup_eq_some hrdChFr)
    rw [hs6Heap, Finmap.lookup_union_right hnc6, hrdChFr]
  let s7 := s6.put g.rPTk (.ptr (tkAddr (tag p)))
  have ev7 : (ops [.read g.rCurCh 2 g.rPTk] : Script R 12).exec s6 = some s7 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs6Cur, hrdChS6, hr2, s7]
  have step7 := ((ops [.read g.rCurCh 2 g.rPTk] : Script R 12).sound g.rT5 ev7).1
  have hcost7 : (ops [.read g.rCurCh 2 g.rPTk] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  -- Step 8: buildUpperKey12 (p, l) -> g.rHi
  have hs7Nil : s7.reg g.rNil = .nil := by
    simp only [s7, Store.put, Function.update_apply, g.inj.eq_iff, show (0 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs6KeepL 0 (by decide)]; exact hs5Nil
  have hs7Ar : s7.reg g.rAr = .ptr gLo := by simp [s7, Store.put, g.inj.eq_iff, hs6Ar]
  have hs7DL : s7.reg g.rDLeft = s.reg g.rDLeft := by
    simp only [s7, Store.put, Function.update_apply, g.inj.eq_iff, show (4 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs6KeepL 4 (by decide)]
    simp only [s5, Store.put, Function.update_apply, g.inj.eq_iff, show (4 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs4KeepL 4 (by decide)]; simp [s3, s2, s1, Store.put, g.inj.eq_iff]
  have hs7LArg : match l.map (Row.ofPoint tag) with
      | none => s7.reg g.rDLeft = .nil
      | some b => ∃ pb, s7.reg g.rDLeft = .ptr pb ∧ PointAt12 tickets pb b := by
    rw [hs7DL]; cases hl : l with
    | none => rw [hl] at hlTk; exact hlTk
    | some q => rw [hl] at hlTk; exact ⟨tkAddr (tag q), hlTk, htkPts q (hlIn q hl)⟩
  obtain ⟨s8, rowHi, step8, hgHiC, hgHiF, hs8Heap, hdis8, hs8Hi, hs8Ar, hpool8, hkeyHi8, hs8Keep⟩ :=
    buildUpperKey12_runs hdHi s7 hs6Heap hdis6 htkSub (hs7Ar ▸ hpool6) hs7Nil
      (htkPts p hpIn) (Function.update_self ..) hs7LArg
  set gHi := s7.heap.keys.sup Nat.succ
  let c8 := c6.insert gHi rowHi
  have hs8KeepL : ∀ i : Fin 27, i ∉ ([18, 1, 21, 22, 23, 24, 25, 26] : List (Fin 27)) →
      s8.reg (g.reg i) = s7.reg (g.reg i) := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    exact hs8Keep (g.reg i) (g.ne hi.1) (g.ne hi.2.1) (g.ne hi.2.2.1) (g.ne hi.2.2.2.1)
      (g.ne hi.2.2.2.2.1) (g.ne hi.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2)
  have hs8FromS : ∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rDNextCh → reg ≠ g.rDChRight →
      reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rCurPt → reg ≠ g.rALeft →
      reg ≠ g.rPTk → reg ≠ g.rNextPt → reg ≠ g.rNextTk → reg ≠ g.rLo → reg ≠ g.rHi →
      reg ≠ g.rCell → reg ≠ g.rFlag →
      reg ≠ g.rT0 → reg ≠ g.rT1 → reg ≠ g.rT2 → reg ≠ g.rT3 → reg ≠ g.rT4 → reg ≠ g.rT5 →
      s8.reg reg = s.reg reg := by
    intro reg hA hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5
    rw [hs8Keep reg hH hA h0 h1 h2 h3 h4 h5]
    simp only [s7, Store.put, Function.update_of_ne hPT]
    rw [hs6Keep reg hL hA h0 h1 h2 h3 h4 h5]
    simp only [s5, Store.put, Function.update_of_ne hPT]
    rw [hs4Keep reg hA hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5]
    simp [s3, s2, s1, Store.put, Function.update_of_ne hAL, Function.update_of_ne hCP,
      Function.update_of_ne hDR, Function.update_of_ne hDN]
  have hs8FromSL : ∀ i : Fin 27,
      i ∉ ([1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] : List (Fin 27)) →
      s8.reg (g.reg i) = s.reg (g.reg i) := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    exact hs8FromS (g.reg i) (g.ne hi.1) (g.ne hi.2.1) (g.ne hi.2.2.1) (g.ne hi.2.2.2.1)
      (g.ne hi.2.2.2.2.1) (g.ne hi.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (g.ne hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hs8Lo : s8.reg g.rLo = .ptr gLo := by rw [hs8KeepL 17 (by decide)]; simp [s7, Store.put, g.inj.eq_iff, hs6Lo]
  have hs8AH : s8.reg g.rArcHead = s4.reg g.rArcHead := by
    rw [hs8KeepL 10 (by decide)]
    simp only [s7, Store.put, Function.update_apply, g.inj.eq_iff, show (10 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs6KeepL 10 (by decide)]; simp [s5, Store.put, g.inj.eq_iff]
  have hs8NCh : s8.reg g.rDNextCh = nextChW := by
    rw [hs8KeepL 8 (by decide)]
    simp only [s7, Store.put, Function.update_apply, g.inj.eq_iff, show (8 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs6KeepL 8 (by decide)]
    simp only [s5, Store.put, Function.update_apply, g.inj.eq_iff, show (8 : Fin 27) ≠ 14 by decide, ite_false]
    rw [hs4KeepL 8 (by decide)]; simp [s3, s2, s1, Store.put, g.inj.eq_iff]
  have hcrSubC4 : callRows.keys ⊆ c4.keys := fun x hx => by
    obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hx)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (hc4Pres x row rd))
  have hc8Card : c8.keys.card = callRows.keys.card + 3 * (p :: ps).length + 2 := by
    have h1 : c6.keys.card = c4.keys.card + 1 := by
      have hk : c6.keys = insert gLo c4.keys := by ext x; simp [c6, Finmap.mem_keys]
      rw [hk, Finset.card_insert_of_notMem hgLoC]
    have h2 : c8.keys.card = c6.keys.card + 1 := by
      have hk : c8.keys = insert gHi c6.keys := by ext x; simp [c8, Finmap.mem_keys]
      rw [hk, Finset.card_insert_of_notMem hgHiC]
    omega
  have hc8Pres : ∀ i ∈ frozen, c8.lookup i = callRows.lookup i := fun i hi => by
    have hiC : i ∈ callRows.keys := hfrzSub hi
    obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hiC)
    have hi4 : i ∈ c4.keys := hcrSubC4 hiC
    have hne1 : i ≠ gLo := fun eq => hgLoC (eq ▸ hi4)
    have hne2 : i ≠ gHi := fun eq => hgHiC (eq ▸ by simp [Finmap.mem_keys, Finmap.mem_keys.mp hi4])
    rw [rd]; exact (Finmap.lookup_insert_of_ne _ hne2).trans ((Finmap.lookup_insert_of_ne _ hne1).trans (hc4Pres i row rd))
  have harcsHeadIn : ∀ a, s8.reg g.rArcHead = .ptr a → a ∈ c8.keys := fun a ha => by
    rw [hs8AH] at ha
    cases hst : (RecordKeys.arcStream (l.map (Row.ofPoint tag)) (chRightOpt.map (Row.ofPoint tag))
        ((p :: ps).map (Row.ofPoint tag))).ret with
    | nil => rw [hst] at harcs4; rw [harcs4] at ha; cases ha
    | cons a0 as0 =>
      rw [hst] at harcs4
      obtain ⟨ptr, _, _, _, _, hptr, rd, _⟩ := harcs4
      rw [ha] at hptr; obtain rfl := Word.ptr.inj hptr
      have hm4 : a ∈ c4.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
      simp [c8, c6, Finmap.mem_keys, Finmap.mem_keys.mp hm4]
  let newRep : RecordKeys.Report :=
    ⟨(p :: ps).map (Row.ofPoint tag),
      RecordKeys.lower (Row.ofPoint tag lastPt) (chRightOpt.map (Row.ofPoint tag)),
      RecordKeys.upper (Row.ofPoint tag p) (l.map (Row.ofPoint tag)),
      (RecordKeys.arcStream (l.map (Row.ofPoint tag)) (chRightOpt.map (Row.ofPoint tag))
        ((p :: ps).map (Row.ofPoint tag))).ret⟩
  have hchain8 : ReportChain12 tkAddr lineSet tag tickets c8 addrs (s8.reg g.rRepHead) (s8.reg g.rRepTail) acc := by
    rw [hs8FromSL 6 (by decide), hs8FromSL 7 (by decide)]
    exact ((hchain.mono hc4Pres).preserve_fresh hgLoC).preserve_fresh hgHiC
  obtain ⟨s13, c11, ord11, gRep, stepCommit, hs13Heap, hdis11, hpool11, hc11Card, hs13Sz,
      hfrzSub11, hfrzDis11, hc11Pres, hs13Nil, hs13Stop, hs13Cur, hs13DL, hs13Flag, hchain11, hs13Keep⟩ :=
    describeCommit12_runs g frozen s8 c8 (gHi :: gLo :: ord4) addrs acc chPtr gLo gHi chRow nextChW lastPt newRep
      hs8Heap hdis8 (hs8Ar ▸ hpool8)
      (fun x hx => by have hx4 := hcrSubC4 (hfrzSub hx); simp [c8, c6, Finmap.mem_keys, Finmap.mem_keys.mp hx4])
      hfrzDis ((hs8KeepL 0 (by decide)).trans hs7Nil) ((hs8FromSL 3 (by decide)).trans hstop)
      ((hs8FromSL 2 (by decide)).trans hcurPtr) hrdChFr hr3 hs8NCh hs8Lo hs8Hi
      (by simp [c8, c6, Finmap.mem_keys]) (by simp [c8, Finmap.mem_keys]) harcsHeadIn
      (KeyOwned12.preserve_fresh hkeyLo6 hgHiC) hkeyHi8
      (key_lower_valid tag lastPt chRightOpt) (key_upper_valid tag p l)
      (hs8AH.symm ▸ (harcs4.preserve_fresh hgLoC).preserve_fresh hgHiC) hchain8
  have hstepBody : (describeStep12 g).Runs s s13 _ _ :=
    Routine.seq_runs g.rT5 step1
      (Routine.seq_runs g.rT5 step2
        (Routine.seq_runs g.rT5 step3
          (Routine.seq_runs g.rT5 step4
            (Routine.seq_runs g.rT5 step5
              (Routine.seq_runs g.rT5 step6
                (Routine.seq_runs g.rT5 step7
                  (Routine.seq_runs g.rT5 step8 stepCommit)))))))
  have hsz4 : s4.size = s.size + 3 * (p :: ps).length := by
    unfold PointerMachine.Store.size
    rw [hs4Heap, rows_union_card hdis4, hc4Card, hheap, rows_union_card hdis]; omega
  have hsz6 : s6.size = s.size + 3 * (p :: ps).length + 1 := by
    unfold PointerMachine.Store.size
    rw [hs6Heap, rows_union_card hdis6, hheap, rows_union_card hdis]
    have hk : c6.keys = insert gLo c4.keys := by ext x; simp [c6, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgLoC, hc4Card]; omega
  have hsz8 : s8.size = s.size + 3 * (p :: ps).length + 2 := by
    unfold PointerMachine.Store.size
    rw [hs8Heap, rows_union_card hdis8, hc8Card, hheap, rows_union_card hdis]; omega
  have hs13DR : s13.reg g.rDRight = s.reg g.rDRight :=
    (hs13Keep g.rDRight (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans (hs8FromSL 5 (by decide))
  refine ⟨s13, c11, ord11, gRep, wArcs + 168,
    hstepBody.mono (by omega)
      (by change max s.size (max s.size (max s.size (max (s.size + 3 * (p :: ps).length)
            (max s4.size (max (s4.size + 1) (max s6.size (max (s6.size + 1) (s8.size + 1)))))))) ≤ _
          rw [hsz4, hsz6, hsz8]; omega),
    by omega, hs13Heap, hdis11, hpool11, by omega, by omega, hfrzSub11, hfrzDis11,
    fun i hi => (hc11Pres i hi).trans (hc8Pres i hi),
    hs13Nil, hs13Stop, hs13Flag, hs13Cur ▸ hrestSlice, hs13DL, hs13DR ▸ hrTk, hchain11,
    fun reg hA hCC hDL hRH hRT hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5 =>
      (hs13Keep reg hA hCC hDL hRH hRT hC hFl h0).trans
        (hs8FromS reg hA hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5)⟩

private theorem describeLoop_runs {R : ℕ} (g : CallRegs R)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets frame : Rows 12} {stopW : Word} (frozen : Finset ℕ)
    (htkSub : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (cs : List (List Point)) :
    ∀ (s : PointerMachine.Store R 12) (callRows : Rows 12) (order addrs : List ℕ)
      (acc : List RecordKeys.Report) (l r : Option Point),
      s.heap = callRows ∪ frame → callRows.Disjoint frame →
      CallPool12 tickets callRows (s.reg g.rAr) order →
      frozen ⊆ callRows.keys → (∀ a ∈ addrs, a ∉ frozen) →
      s.reg g.rNil = .nil → s.reg g.rStopCh = stopW →
      s.reg g.rFlag = (if s.reg g.rCurCh = stopW then .scalar 1 else .nil) →
      ChunkSlice12 tkAddr tag frame stopW (s.reg g.rCurCh) cs →
      (∀ c ∈ cs, ∀ p ∈ c, tag p ∈ lineSet) →
      (∀ q, l = some q → tag q ∈ lineSet) →
      (∀ q, r = some q → tag q ∈ lineSet) →
      optTk tkAddr tag (s.reg g.rDLeft) l →
      optTk tkAddr tag (s.reg g.rDRight) r →
      ReportChain12 tkAddr lineSet tag tickets callRows addrs (s.reg g.rRepHead) (s.reg g.rRepTail) acc →
      ∃ t callRows' order' addrs' work,
        (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (describeStep12 g)).Runs s t work
          (s.size + 3 * (totalPts cs + cs.length)) ∧
        work ≤ 190 * (totalPts cs + cs.length) + 2 ∧
        t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
        CallPool12 tickets callRows' (t.reg g.rAr) order' ∧
        callRows'.keys.card = callRows.keys.card + 3 * (totalPts cs + cs.length) ∧
        (∀ i ∈ frozen, callRows'.lookup i = callRows.lookup i) ∧
        ReportChain12 tkAddr lineSet tag tickets callRows' addrs' (t.reg g.rRepHead) (t.reg g.rRepTail)
          (acc ++ (RecordKeys.describe (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
            (cs.map (List.map (Row.ofPoint tag)))).ret) ∧
        (∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rCurCh → reg ≠ g.rDLeft →
          reg ≠ g.rRepHead → reg ≠ g.rRepTail → reg ≠ g.rDNextCh → reg ≠ g.rDChRight →
          reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rCurPt → reg ≠ g.rALeft →
          reg ≠ g.rPTk → reg ≠ g.rNextPt → reg ≠ g.rNextTk → reg ≠ g.rLo → reg ≠ g.rHi →
          reg ≠ g.rCell → reg ≠ g.rFlag →
          reg ≠ g.rT0 → reg ≠ g.rT1 → reg ≠ g.rT2 → reg ≠ g.rT3 → reg ≠ g.rT4 → reg ≠ g.rT5 →
          t.reg reg = s.reg reg) := by
  induction cs with
  | nil =>
    intro s callRows order addrs acc l r hheap hdis hpool _ _ hnil hstop hflag hslice _ _ _ _ _ hchain
    have hcurStop : s.reg g.rCurCh = stopW := hslice
    have hfl1 : s.reg g.rFlag = .scalar 1 := by rw [hflag, ite_eq_left hcurStop]
    have hbr : (Comparison.equal g.rFlag g.rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    have hstopRun : (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (describeStep12 g)).Runs s s 1 s.size :=
      Routine.while_done hbr
    refine ⟨s, callRows, order, addrs, 1, hstopRun.mono le_rfl (by omega), by omega,
      hheap, hdis, hpool, by simp, fun _ _ => rfl, by simpa [RecordKeys.describe] using hchain,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons pts rest ih =>
    intro s callRows order addrs acc l r hheap hdis hpool hfrzSub hfrzDis hnil hstop hflag hslice hcsIn hlIn hrIn hlTk hrTk hchain
    have hslice0 := hslice
    obtain ⟨_, _, _, _, p, ps, hcurPtr, hcurNeStop, _, hptsEq, _⟩ := hslice
    subst hptsEq
    have hfl0 : s.reg g.rFlag = .nil := by rw [hflag, ite_eq_right (hcurPtr.symm ▸ hcurNeStop)]
    have hbrLoop : (Comparison.equal g.rFlag g.rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    let lastPt := (p :: ps).getLastD p
    let chRightOpt : Option Point := (rest.head?.bind List.head?).or r
    let newRep : RecordKeys.Report :=
      ⟨(p :: ps).map (Row.ofPoint tag),
        RecordKeys.lower (Row.ofPoint tag lastPt) (chRightOpt.map (Row.ofPoint tag)),
        RecordKeys.upper (Row.ofPoint tag p) (l.map (Row.ofPoint tag)),
        (RecordKeys.arcStream (l.map (Row.ofPoint tag)) (chRightOpt.map (Row.ofPoint tag))
          ((p :: ps).map (Row.ofPoint tag))).ret⟩
    have hlastIn : tag lastPt ∈ lineSet := hcsIn (p :: ps) (.head _) lastPt (by
      cases ps with
      | nil => simp [lastPt]
      | cons x xs =>
        have : (p :: x :: xs).getLastD p = (p :: x :: xs).getLast (by simp) := by
          simp [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil]
        rw [show lastPt = _ from this]; exact List.getLast_mem _)
    obtain ⟨s', c', ord', gRep, wStep, hstep, hwStep, hs'Heap, hdis', hpool', hc'Card, hs'Sz,
        hfrzSub', hfrzDis', hc'Pres, hs'Nil, hs'Stop, hs'Flag, hs'Slice, hs'DL, hs'DR, hchain', hs'Keep⟩ :=
      describeStep12_runs g frozen htkSub htkPts s callRows order addrs acc p ps rest l r
        hheap hdis hpool hfrzSub hfrzDis hnil hstop hslice0 hcsIn hlIn hrIn hlTk hrTk hchain
    obtain ⟨t, callRows', order', addrs', workTail, hrunTail, hworkTail, htHeap, hdisT, hpoolT,
        hcardT, hpresTail, hchainT, htKeep⟩ :=
      ih s' c' ord' (addrs ++ [gRep]) (acc ++ [newRep]) (some lastPt) r
        hs'Heap hdis' hpool' hfrzSub' hfrzDis' hs'Nil hs'Stop hs'Flag hs'Slice
        (fun c hc => hcsIn c (.tail _ hc)) (fun q hq => by cases hq; exact hlastIn) hrIn
        hs'DL hs'DR hchain'
    have hloop : (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT5 (describeStep12 g)).Runs s t
        (wStep + 2 + workTail)
        (max (max s.size (s.size + 3 * ((p :: ps).length + 1)))
             (max s'.size (s'.size + 3 * (totalPts rest + rest.length)))) :=
      Routine.while_step hbrLoop hstep hrunTail
    have hrightEq : ((rest.map (List.map (Row.ofPoint tag))).head?.bind List.head?).or
        (r.map (Row.ofPoint tag)) = chRightOpt.map (Row.ofPoint tag) := by
      cases rest with | nil => rfl | cons c2 cs2 => cases c2 <;> rfl
    have hlastEq : (Row.ofPoint tag p :: ps.map (Row.ofPoint tag)).getLastD (Row.ofPoint tag p) =
        Row.ofPoint tag lastPt := by
      change ((p :: ps).map (Row.ofPoint tag)).getLastD (Row.ofPoint tag p) = _
      exact List.getLastD_map ..
    have haccEq : (acc ++ [newRep]) ++
        (RecordKeys.describe ((some lastPt).map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
          (rest.map (List.map (Row.ofPoint tag)))).ret =
        acc ++ (RecordKeys.describe (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
          (((p :: ps) :: rest).map (List.map (Row.ofPoint tag)))).ret := by
      simp only [List.map_cons, RecordKeys.describe, hrightEq, hlastEq, Option.map_some,
        List.append_assoc, List.singleton_append, newRep]
    refine ⟨t, callRows', order', addrs', wStep + 2 + workTail,
      hloop.mono le_rfl (by rw [hs'Sz]; simp only [totalPts_cons, List.length_cons]; omega),
      by simp only [totalPts_cons, List.length_cons] at *; omega,
      htHeap, hdisT, hpoolT, by simp only [totalPts_cons, List.length_cons] at *; omega,
      fun i hi => (hpresTail i hi).trans (hc'Pres i hi),
      haccEq ▸ hchainT,
      fun reg hA hCC hDL hRH hRT hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5 =>
        (htKeep reg hA hCC hDL hRH hRT hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5).trans
          (hs'Keep reg hA hCC hDL hRH hRT hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5)⟩

theorem buildDescribe12_runs {R : ℕ} (g : CallRegs R)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets callRows frame : Rows 12} {order : List ℕ} {stopW : Word}
    {cs : List (List Point)} {l r : Option Point}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (htkSub : ∀ i row, tickets.lookup i = some row → frame.lookup i = some row)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hpool : CallPool12 tickets callRows (s.reg g.rAr) order)
    (hnil : s.reg g.rNil = .nil) (hstop : s.reg g.rStopCh = stopW)
    (hslice : ChunkSlice12 tkAddr tag frame stopW (s.reg g.rCurCh) cs)
    (hcsIn : ∀ c ∈ cs, ∀ p ∈ c, tag p ∈ lineSet)
    (hlIn : ∀ q, l = some q → tag q ∈ lineSet)
    (hrIn : ∀ q, r = some q → tag q ∈ lineSet)
    (hlTk : optTk tkAddr tag (s.reg g.rDLeft) l)
    (hrTk : optTk tkAddr tag (s.reg g.rDRight) r) :
    ∃ t callRows' order' work,
      (buildDescribe12 g).Runs s t work (s.size + 3 * (totalPts cs + cs.length)) ∧
      work ≤ 190 * (totalPts cs + cs.length) + 12 ∧
      t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
      CallPool12 tickets callRows' (t.reg g.rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + 3 * (totalPts cs + cs.length) ∧
      (∀ i row, callRows.lookup i = some row → callRows'.lookup i = some row) ∧
      ReportListOwned12 tkAddr lineSet tag tickets callRows' (t.reg g.rRepHead)
        ((RecordKeys.describe (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag))
          (cs.map (List.map (Row.ofPoint tag)))).ret) ∧
      (∀ reg : Fin R, reg ≠ g.rAr → reg ≠ g.rCurCh → reg ≠ g.rDLeft →
        reg ≠ g.rRepHead → reg ≠ g.rRepTail → reg ≠ g.rDNextCh → reg ≠ g.rDChRight →
        reg ≠ g.rArcHead → reg ≠ g.rArcTail → reg ≠ g.rCurPt → reg ≠ g.rALeft →
        reg ≠ g.rPTk → reg ≠ g.rNextPt → reg ≠ g.rNextTk → reg ≠ g.rLo → reg ≠ g.rHi →
        reg ≠ g.rCell → reg ≠ g.rFlag →
        reg ≠ g.rT0 → reg ≠ g.rT1 → reg ≠ g.rT2 → reg ≠ g.rT3 → reg ≠ g.rT4 → reg ≠ g.rT5 →
        t.reg reg = s.reg reg) := by
  let s1 := (s.put g.rRepHead .nil).put g.rRepTail .nil
  have ev1 : (ops [.assignment (.clear g.rRepHead), .assignment (.clear g.rRepTail)] : Script R 12).exec s =
      some s1 := rfl
  have step1 := ((ops [.assignment (.clear g.rRepHead), .assignment (.clear g.rRepTail)] : Script R 12).sound g.rT5 ev1).1
  have hcost1 : (ops [.assignment (.clear g.rRepHead), .assignment (.clear g.rRepTail)] : Script R 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  let s2 := s1.put g.rFlag (if s1.reg g.rCurCh = s1.reg g.rStopCh then .scalar 1 else .nil)
  have step2 := setEqFlag12_runs g.rCurCh g.rStopCh g.rFlag g.rT5 s1
  have hs2Keep : ∀ reg : Fin R, reg ≠ g.rRepHead → reg ≠ g.rRepTail → reg ≠ g.rFlag →
      s2.reg reg = s.reg reg := fun reg h1 h2 h3 => by
    simp [s2, s1, Store.put, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hs2Nil : s2.reg g.rNil = .nil := (hs2Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil
  have hs2Stop : s2.reg g.rStopCh = stopW := (hs2Keep g.rStopCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hstop
  have hs2Ar : s2.reg g.rAr = s.reg g.rAr := hs2Keep g.rAr (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2Cur : s2.reg g.rCurCh = s.reg g.rCurCh := hs2Keep g.rCurCh (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2DL : s2.reg g.rDLeft = s.reg g.rDLeft := hs2Keep g.rDLeft (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2DR : s2.reg g.rDRight = s.reg g.rDRight := hs2Keep g.rDRight (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs2Flag : s2.reg g.rFlag = if s2.reg g.rCurCh = stopW then .scalar 1 else .nil := by
    simp [s2, s1, Store.put, g.inj.eq_iff, hstop]
  have hs2Head : s2.reg g.rRepHead = .nil := by simp [s2, s1, Store.put, g.inj.eq_iff]
  have hs2Tail : s2.reg g.rRepTail = .nil := by simp [s2, s1, Store.put, g.inj.eq_iff]
  obtain ⟨t, callRows', order', addrs', workL, hrunL, hworkL, htHeap, hdis', hpool', hcard',
      hpres, hchain', htKeep⟩ :=
    describeLoop_runs g callRows.keys htkSub htkPts cs s2 callRows order [] [] l r
      hheap hdis (hs2Ar ▸ hpool) Finset.Subset.rfl (fun _ h => by cases h) hs2Nil hs2Stop hs2Flag
      (hs2Cur ▸ hslice) hcsIn hlIn hrIn (hs2DL ▸ hlTk) (hs2DR ▸ hrTk) ⟨hs2Head, hs2Tail⟩
  have hfull : (buildDescribe12 g).Runs s t _ _ :=
    Routine.seq_runs g.rT5 step1 (Routine.seq_runs g.rT5 step2 hrunL)
  refine ⟨t, callRows', order', _,
    hfull.mono le_rfl (by change max s.size (max s.size (s.size + 3 * (totalPts cs + cs.length))) ≤ _; omega),
    by omega, htHeap, hdis', hpool', hcard',
    fun i row rd => (hpres i (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))).trans rd,
    by simpa using hchain'.toList,
    fun reg hA hCC hDL hRH hRT hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5 =>
      (htKeep reg hA hCC hDL hRH hRT hDN hDR hAH hAT hCP hAL hPT hNP hNT hL hH hC hFl h0 h1 h2 h3 h4 h5).trans
        (hs2Keep reg hRH hRT hFl)⟩

/-! ### 6. Gone-List Appender & Call-Cell Appenders -/

/-- One iteration of `pushGonePtList12`. -/
def pushGoneStep12 {R : ℕ} (rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0 : Fin R) :
    Routine R 12 :=
  let rd : Script R 12 := ops [.read rCurPt 0 rPTk, .read rCurPt 1 rCurPt]
  let init : Script R 12 := ops [
    .write rCell 0 rPTk, .write rCell 1 rNil, .write rCell 10 rAr,
    .assignment (.constant 3 rT0), .write rCell 11 rT0,
    .assignment (.copy rCell rAr)]
  .seq rT0 (rd.code rT0)
    (.seq rT0 (Barrier.allocReg rCell)
      (.seq rT0 (init.code rT0)
        (.seq rT0 (appendTail12 rGoneHead rGoneTail rCell rNil rT0 1)
          (setEqFlag12 rCurPt rNil rFlag rT0))))

/-- Append every point's ticket in `rCurPt` (`PointList12` in `frame`) onto `(rGoneHead, rGoneTail)`. -/
def pushGonePtList12 {R : ℕ} (rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0 : Fin R) :
    Routine R 12 :=
  .seq rT0 (setEqFlag12 rCurPt rNil rFlag rT0)
    (.repeatWhile (.equal rFlag rNil) rT0
      (pushGoneStep12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0))

private theorem pushGoneLoop_runs {R : ℕ}
    {rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0 : Fin R}
    (hdist : [rCurPt, rGoneHead, rGoneTail, rAr, rNil, rPTk, rCell, rFlag, rT0].Nodup)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets frame : Rows 12} (frozen : Finset ℕ)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (ps : List Point) :
    ∀ (s : PointerMachine.Store R 12) (callRows : Rows 12) (order addrs : List ℕ) (acc : List ℕ),
      s.heap = callRows ∪ frame → callRows.Disjoint frame →
      CallPool12 tickets callRows (s.reg rAr) order →
      frozen ⊆ callRows.keys → (∀ a ∈ addrs, a ∉ frozen) →
      s.reg rNil = .nil →
      s.reg rFlag = (if s.reg rCurPt = .nil then .scalar 1 else .nil) →
      PointList12 tkAddr tag frame (s.reg rCurPt) ps →
      (∀ p ∈ ps, tag p ∈ lineSet) →
      TkChain12 tkAddr callRows addrs (s.reg rGoneHead) (s.reg rGoneTail) acc →
      ∃ t callRows' order' addrs' work,
        (Routine.repeatWhile (.equal rFlag rNil) rT0
          (pushGoneStep12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0)).Runs s t work
          (s.size + ps.length) ∧
        work ≤ 35 * ps.length + 2 ∧
        t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
        CallPool12 tickets callRows' (t.reg rAr) order' ∧
        callRows'.keys.card = callRows.keys.card + ps.length ∧
        (∀ i ∈ frozen, callRows'.lookup i = callRows.lookup i) ∧
        (∀ a ∈ addrs', a ∉ frozen) ∧
        TkChain12 tkAddr callRows' addrs' (t.reg rGoneHead) (t.reg rGoneTail) (acc ++ ps.map tag) ∧
        (∀ reg : Fin R, reg ≠ rCurPt → reg ≠ rGoneHead → reg ≠ rGoneTail → reg ≠ rAr →
          reg ≠ rPTk → reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨hCP_GH, hCP_GT, hCP_A, hCP_Z, hCP_P, hCP_C, hCP_Fl, hCP_0⟩,
    ⟨hGH_GT, hGH_A, hGH_Z, hGH_P, hGH_C, hGH_Fl, hGH_0⟩,
    ⟨hGT_A, hGT_Z, hGT_P, hGT_C, hGT_Fl, hGT_0⟩,
    ⟨hA_Z, hA_P, hA_C, hA_Fl, hA_0⟩,
    ⟨hZ_P, hZ_C, hZ_Fl, hZ_0⟩,
    ⟨hP_C, hP_Fl, hP_0⟩,
    ⟨hC_Fl, hC_0⟩, hFl_0, _⟩ := hdist
  induction ps with
  | nil =>
    intro s callRows order addrs acc hheap hdis hpool _ hfrzDis hnil hflag hpt _ hchain
    have hcurNil : s.reg rCurPt = .nil := hpt
    have hfl1 : s.reg rFlag = .scalar 1 := by rw [hflag, ite_eq_left hcurNil]
    have hbr : (Comparison.equal rFlag rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    have hstop : (Routine.repeatWhile (.equal rFlag rNil) rT0
        (pushGoneStep12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0)).Runs s s 1 s.size :=
      Routine.while_done hbr
    refine ⟨s, callRows, order, addrs, 1, hstop.mono le_rfl (by omega), by omega,
      hheap, hdis, hpool, by simp, fun _ _ => rfl, hfrzDis, by simpa using hchain,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons p ps ih =>
    intro s callRows order addrs acc hheap hdis hpool hfrzSub hfrzDis hnil hflag hpt hpsIn hchain
    obtain ⟨ptPtr, ptRow, nextPtW, hcurPtr, hrdPtFr, hpt0, hpt1, hrestPt⟩ := hpt
    have hfl0 : s.reg rFlag = .nil := by rw [hflag, hcurPtr]; rfl
    have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    have hpIn : tag p ∈ lineSet := hpsIn p (.head _)
    have hpsIn' : ∀ q ∈ ps, tag q ∈ lineSet := fun q hq => hpsIn q (.tail _ hq)
    have hptNotC : ptPtr ∉ callRows := fun m => hdis ptPtr m (Finmap.mem_of_lookup_eq_some hrdPtFr)
    have hrdPtS : s.heap.lookup ptPtr = some ptRow := by rw [hheap, Finmap.lookup_union_right hptNotC, hrdPtFr]
    let s1 := (s.put rPTk (.ptr (tkAddr (tag p)))).put rCurPt nextPtW
    have ev1 : (ops [.read rCurPt 0 rPTk, .read rCurPt 1 rCurPt] : Script R 12).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, Store.put, hcurPtr, hrdPtS, hpt0, hpt1,
        Function.update_of_ne hCP_P, s1]
    have step1 := ((ops [.read rCurPt 0 rPTk, .read rCurPt 1 rCurPt] : Script R 12).sound rT0 ev1).1
    have hcost1 : (ops [.read rCurPt 0 rPTk, .read rCurPt 1 rCurPt] : Script R 12).cost ≤ 4 := by
      simp [ops, Script.cost]
    let gGone := s1.heap.keys.sup Nat.succ
    have hgFresh : gGone ∉ s1.heap.keys := fresh_notMem s1.heap
    have hgC : gGone ∉ callRows.keys := fun m => hgFresh (by change _ ∈ s.heap.keys; rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
    have hgF : gGone ∉ frame.keys := fun m => hgFresh (by change _ ∈ s.heap.keys; rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
    let s2 : PointerMachine.Store R 12 := ⟨Function.update s1.reg rCell (.ptr gGone), s1.heap.insert gGone (fun _ => .nil)⟩
    have step2 := Barrier.allocReg_runs s1 rCell
    let rowG : Fin 12 → Word :=
      Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
        0 (.ptr (tkAddr (tag p)))) 1 .nil) 10 (s.reg rAr)) 11 (.scalar 3)
    let s3 : PointerMachine.Store R 12 :=
      ⟨Function.update (Function.update s2.reg rT0 (.scalar 3)) rAr (.ptr gGone), s1.heap.insert gGone rowG⟩
    have hins3 : s2.heap.insert gGone rowG = s1.heap.insert gGone rowG := by
      apply Finmap.ext_lookup; intro i; by_cases eq : i = gGone
      · subst eq; simp
      · simp [s2, Finmap.lookup_insert_of_ne _ eq]
    have hs2C : s2.reg rCell = .ptr gGone := Function.update_self ..
    have hs2PTk : s2.reg rPTk = .ptr (tkAddr (tag p)) := by
      simp [s2, s1, Store.put, Function.update_of_ne hP_C, Function.update_of_ne (Ne.symm hCP_P)]
    have hs2Nil : s2.reg rNil = .nil := by
      simp [s2, s1, Store.put, Function.update_of_ne hZ_C, Function.update_of_ne (Ne.symm hCP_Z),
        Function.update_of_ne hZ_P, hnil]
    have hs2Ar : s2.reg rAr = s.reg rAr := by
      simp [s2, s1, Store.put, Function.update_of_ne hA_C, Function.update_of_ne (Ne.symm hCP_A),
        Function.update_of_ne hA_P]
    have hs2Lk : s2.heap.lookup gGone = some (fun _ => .nil) := Finmap.lookup_insert _
    have ev3 : (ops [.write rCell 0 rPTk, .write rCell 1 rNil, .write rCell 10 rAr,
        .assignment (.constant 3 rT0), .write rCell 11 rT0,
        .assignment (.copy rCell rAr)] : Script R 12).exec s2 = some s3 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2C, hs2PTk, hs2Nil, hs2Ar,
        hs2Lk, Function.update_of_ne hC_0, s3, rowG, hins3]
    have step3 := ((ops [.write rCell 0 rPTk, .write rCell 1 rNil, .write rCell 10 rAr,
        .assignment (.constant 3 rT0), .write rCell 11 rT0,
        .assignment (.copy rCell rAr)] : Script R 12).sound rT0 ev3).1
    have hcost3 : (ops [.write rCell 0 rPTk, .write rCell 1 rNil, .write rCell 10 rAr,
        .assignment (.constant 3 rT0), .write rCell 11 rT0,
        .assignment (.copy rCell rAr)] : Script R 12).cost ≤ 12 := by simp [ops, Script.cost]
    let c3 := callRows.insert gGone rowG
    have hs3Heap : s3.heap = c3 ∪ frame := by
      change s.heap.insert gGone rowG = _
      rw [hheap, rows_insert_union (fun m => hgF (Finmap.mem_keys.mpr m))]
    have hdis3 : c3.Disjoint frame := rows_disjoint_insert_left hdis (fun m => hgF (Finmap.mem_keys.mpr m))
    have hpool3 : CallPool12 tickets c3 (.ptr gGone) (gGone :: order) := by
      refine hpool.pushFresh hgC (by simp [rowG]) fun f a hptr => ?_
      fin_cases f <;> simp [rowG] at hptr
      subst hptr; have ⟨_, rd, _⟩ := htkPts p hpIn
      exact Finset.mem_union_right _ (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
    have hs3Head : s3.reg rGoneHead = s.reg rGoneHead := by
      simp [s3, s2, s1, Store.put, Function.update_of_ne hGH_A, Function.update_of_ne hGH_0,
        Function.update_of_ne hGH_C, Function.update_of_ne (Ne.symm hCP_GH), Function.update_of_ne hGH_P]
    have hs3Tail : s3.reg rGoneTail = s.reg rGoneTail := by
      simp [s3, s2, s1, Store.put, Function.update_of_ne hGT_A, Function.update_of_ne hGT_0,
        Function.update_of_ne hGT_C, Function.update_of_ne (Ne.symm hCP_GT), Function.update_of_ne hGT_P]
    have hs3Cell : s3.reg rCell = .ptr gGone := by
      simp [s3, Function.update_of_ne (Ne.symm hA_C), Function.update_of_ne hC_0, hs2C]
    have hs3Nil : s3.reg rNil = .nil := by
      simp [s3, Function.update_of_ne (Ne.symm hA_Z), Function.update_of_ne hZ_0, hs2Nil]
    have hstep4 : ∃ s4 c4,
        (appendTail12 rGoneHead rGoneTail rCell rNil rT0 1).Runs s3 s4 6 s3.size ∧
        s4.heap = c4 ∪ frame ∧ c4.Disjoint frame ∧
        CallPool12 tickets c4 (.ptr gGone) (gGone :: order) ∧
        c4.keys.card = callRows.keys.card + 1 ∧
        frozen ⊆ c4.keys ∧ (∀ a ∈ addrs ++ [gGone], a ∉ frozen) ∧
        (∀ i ∈ frozen, c4.lookup i = callRows.lookup i) ∧
        TkChain12 tkAddr c4 (addrs ++ [gGone]) (s4.reg rGoneHead) (s4.reg rGoneTail) (acc ++ [tag p]) ∧
        (∀ reg : Fin R, reg ≠ rGoneHead → reg ≠ rGoneTail → s4.reg reg = s3.reg reg) := by
      have hc3Card : c3.keys.card = callRows.keys.card + 1 := by
        have hk : c3.keys = insert gGone callRows.keys := by ext x; simp [c3, Finmap.mem_keys]
        rw [hk, Finset.card_insert_of_notMem hgC]
      have hc3Sub : callRows.keys ⊆ c3.keys := fun x hx => by simp [c3, Finmap.mem_keys, Finmap.mem_keys.mp hx]
      have hgNotFrz : gGone ∉ frozen := fun m => hgC (hfrzSub m)
      have hfrzDis' : ∀ a ∈ addrs ++ [gGone], a ∉ frozen := fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact hfrzDis a h1
        · obtain rfl := List.mem_singleton.mp h2; exact hgNotFrz
      have hc3Pres : ∀ i ∈ frozen, c3.lookup i = callRows.lookup i := fun i hi =>
        Finmap.lookup_insert_of_ne _ (fun eq => hgC (eq ▸ hfrzSub hi))
      cases htw : s.reg rGoneTail with
      | nil =>
        have hch' : TkChain12 tkAddr callRows addrs (s.reg rGoneHead) .nil acc := htw ▸ hchain
        obtain ⟨rfl, rfl, _, _, hch⟩ := hch'.snoc hgC (row := rowG) (i := tag p)
          (by simp [rowG]) (by simp [rowG]) (by simp [rowG])
        have hrun4 := appendTail12_runs_nil rGoneHead rGoneTail rCell rNil rT0 hGH_GT hGH_C hGT_C 1 s3 (hs3Tail.trans htw) hs3Nil hs3Cell
        refine ⟨_, c3, hrun4, hs3Heap, hdis3, hpool3, hc3Card, hfrzSub.trans hc3Sub, hfrzDis', hc3Pres, ?_, ?_⟩
        · simpa [Store.put, Function.update_of_ne hGH_GT] using hch
        · intro reg h1 h2; simp [Store.put, Function.update_of_ne h1, Function.update_of_ne h2]
      | scalar x =>
        have hch' : TkChain12 tkAddr callRows addrs (s.reg rGoneHead) (.scalar x) acc := htw ▸ hchain
        have hbad := hch'.snoc hgC (row := rowG) (i := tag p)
          (by simp [rowG]) (by simp [rowG]) (by simp [rowG])
        exact False.elim (by cases hbad.2.2.2.1)
      | ptr tPtr =>
        have hch' : TkChain12 tkAddr callRows addrs (s.reg rGoneHead) (.ptr tPtr) acc := htw ▸ hchain
        obtain ⟨tRow, rdT, hch⟩ := hch'.snoc hgC (row := rowG) (i := tag p)
          (by simp [rowG]) (by simp [rowG]) (by simp [rowG])
        have htMemC3 : tPtr ∈ c3 := Finmap.mem_of_lookup_eq_some rdT
        have htNotF : tPtr ∉ frame := fun m => hdis3 tPtr htMemC3 m
        have hrdTS : s3.heap.lookup tPtr = some tRow := by rw [hs3Heap, Finmap.lookup_union_left htMemC3, rdT]
        have hrun4 := appendTail12_runs_ptr rGoneHead rGoneTail rCell rNil rT0 hGT_C 1 s3 (hs3Tail.trans htw) hs3Nil hs3Cell hrdTS
        let c4 := c3.insert tPtr (Function.update tRow 1 (.ptr gGone))
        have htMemAddrs : tPtr ∈ addrs := by
          rcases hchain.tail_info with ⟨_, _, _, htN⟩ | ⟨tP, _, htw', hmemA, _, _, _⟩
          · rw [htw] at htN; cases htN
          · rw [htw] at htw'; obtain rfl := Word.ptr.inj htw'; exact hmemA
        have hc4Keys : c4.keys = c3.keys := by ext x; simp [c4, Finmap.mem_keys]; intro eq; subst eq; exact htMemC3
        have hc4Card : c4.keys.card = callRows.keys.card + 1 := by rw [hc4Keys, hc3Card]
        have hpool4 : CallPool12 tickets c4 (.ptr gGone) (gGone :: order) := by
          have h1 : (1 : Fin 12) = Fin.castAdd 2 (1 : Fin 10) := rfl
          have hmemG : gGone ∈ c3.keys := by simp [c3, Finmap.mem_keys]
          simpa [c4, h1] using hpool3.updateLink rdT (f := (1 : Fin 10)) hmemG
        refine ⟨_, c4, hrun4, ?_, rows_disjoint_insert_left hdis3 htNotF, hpool4, hc4Card,
          hc4Keys.symm ▸ hfrzSub.trans hc3Sub, hfrzDis', ?_, ?_, ?_⟩
        · change s3.heap.insert tPtr _ = _; rw [hs3Heap, rows_insert_union htNotF]
        · intro i hi
          have hneIT : i ≠ tPtr := fun eq => hfrzDis tPtr htMemAddrs (eq ▸ hi)
          exact (Finmap.lookup_insert_of_ne _ hneIT).trans (hc3Pres i hi)
        · simpa [Function.update_of_ne hGH_GT, hs3Head] using hch
        · intro reg _ h2; exact Function.update_of_ne h2 ..
    obtain ⟨s4, c4, step4, hs4Heap, hdis4, hpool4, hc4Card, hfrzSub4, hfrzDis4, hc4Pres, hchain4, hs4Keep⟩ := hstep4
    let s5 := s4.put rFlag (if s4.reg rCurPt = s4.reg rNil then .scalar 1 else .nil)
    have step5 := setEqFlag12_runs rCurPt rNil rFlag rT0 s4
    have hstepBody : (pushGoneStep12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0).Runs s s5 _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2
        (Routine.seq_runs rT0 step3 (Routine.seq_runs rT0 step4 step5)))
    have hsz1 : s1.size = s.size := rfl
    have hsz2 : s2.size = s.size + 1 := by
      change (s1.heap.insert gGone (fun _ => .nil)).keys.card = s.heap.keys.card + 1
      have hk : (s1.heap.insert gGone (fun _ => .nil)).keys = insert gGone s1.heap.keys := by ext x; simp [Finmap.mem_keys]
      rw [hk, Finset.card_insert_of_notMem hgFresh]; rfl
    have hsz3 : s3.size = s.size + 1 := by
      unfold PointerMachine.Store.size
      rw [hs3Heap, rows_union_card hdis3, hheap, rows_union_card hdis]
      have hk : c3.keys = insert gGone callRows.keys := by ext x; simp [c3, Finmap.mem_keys]
      rw [hk, Finset.card_insert_of_notMem hgC]; omega
    have hsz4 : s4.size = s.size + 1 := by
      unfold PointerMachine.Store.size
      rw [hs4Heap, rows_union_card hdis4, hc4Card, hheap, rows_union_card hdis]; omega
    have hsz5 : s5.size = s.size + 1 := hsz4
    have hs5Keep : ∀ reg : Fin R, reg ≠ rCurPt → reg ≠ rGoneHead → reg ≠ rGoneTail → reg ≠ rAr →
        reg ≠ rPTk → reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → s5.reg reg = s.reg reg := by
      intro reg hCP hGH hGT hA hPT hC hFl h0
      simp only [s5, Store.put, Function.update_of_ne hFl]
      rw [hs4Keep reg hGH hGT]
      simp [s3, s2, s1, Store.put, Function.update_of_ne hA, Function.update_of_ne h0,
        Function.update_of_ne hC, Function.update_of_ne hCP, Function.update_of_ne hPT]
    have hs5Ar : s5.reg rAr = .ptr gGone := by
      simp [s5, Store.put, Function.update_of_ne hA_Fl,
        hs4Keep rAr (Ne.symm hGH_A) (Ne.symm hGT_A), s3]
    have hs5Nil : s5.reg rNil = .nil :=
      (hs5Keep rNil (Ne.symm hCP_Z) (Ne.symm hGH_Z) (Ne.symm hGT_Z) (Ne.symm hA_Z) hZ_P hZ_C hZ_Fl hZ_0).trans hnil
    have hs5Cur : s5.reg rCurPt = nextPtW := by
      simp [s5, Store.put, Function.update_of_ne hCP_Fl, hs4Keep rCurPt hCP_GH hCP_GT,
        s3, s2, s1, Function.update_of_ne hCP_A, Function.update_of_ne hCP_0, Function.update_of_ne hCP_C]
    have hs5Flag : s5.reg rFlag = if s5.reg rCurPt = .nil then .scalar 1 else .nil := by
      have h4n : s4.reg rNil = .nil := by simpa [s5, Store.put, Function.update_of_ne hZ_Fl] using hs5Nil
      have h4c : s4.reg rCurPt = nextPtW := by simpa [s5, Store.put, Function.update_of_ne hCP_Fl] using hs5Cur
      rw [hs5Cur]; simp only [s5, Store.put, Function.update_self, h4n, h4c]
    have hs5Head : s5.reg rGoneHead = s4.reg rGoneHead := by simp [s5, Store.put, Function.update_of_ne hGH_Fl]
    have hs5Tail : s5.reg rGoneTail = s4.reg rGoneTail := by simp [s5, Store.put, Function.update_of_ne hGT_Fl]
    obtain ⟨t, callRows', order', addrs', workTail, hrunTail, hworkTail, htHeap, hdis', hpool',
        hcard', hpresTail, hfrzDisTail, hchain', htKeep⟩ :=
      ih s5 c4 (gGone :: order) (addrs ++ [gGone]) (acc ++ [tag p])
        hs4Heap hdis4 (hs5Ar ▸ hpool4) hfrzSub4 hfrzDis4 hs5Nil hs5Flag (hs5Cur ▸ hrestPt) hpsIn'
        (hs5Head ▸ hs5Tail ▸ hchain4)
    have hstepBody' : (pushGoneStep12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0).Runs s s5 33 (s.size + 1) :=
      hstepBody.mono (by omega) (by rw [hsz1, hsz2, hsz3, hsz4]; omega)
    have hloop : (Routine.repeatWhile (.equal rFlag rNil) rT0
        (pushGoneStep12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0)).Runs s t _ _ :=
      Routine.while_step hbrLoop hstepBody' hrunTail
    refine ⟨t, callRows', order', addrs', _,
      hloop.mono le_rfl (by rw [hsz5]; simp only [List.length_cons]; omega),
      by simp only [List.length_cons] at *; omega, htHeap, hdis', hpool',
      by simp only [List.length_cons] at *; omega,
      fun i hi => (hpresTail i hi).trans (hc4Pres i hi), hfrzDisTail,
      by simpa [List.append_assoc] using hchain',
      fun reg hCP hGH hGT hA hPT hC hFl h0 =>
        (htKeep reg hCP hGH hGT hA hPT hC hFl h0).trans (hs5Keep reg hCP hGH hGT hA hPT hC hFl h0)⟩

theorem pushGonePtList12_runs {R : ℕ}
    {rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0 : Fin R}
    (hdist : [rCurPt, rGoneHead, rGoneTail, rAr, rNil, rPTk, rCell, rFlag, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets callRows frame : Rows 12} {order addrs : List ℕ} {acc : List ℕ} {ps : List Point}
    (frozen : Finset ℕ)
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (htkPts : ∀ q, tag q ∈ lineSet → PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hpool : CallPool12 tickets callRows (s.reg rAr) order)
    (hfrzSub : frozen ⊆ callRows.keys) (hfrzDis : ∀ a ∈ addrs, a ∉ frozen)
    (hnil : s.reg rNil = .nil)
    (hpt : PointList12 tkAddr tag frame (s.reg rCurPt) ps)
    (hpsIn : ∀ p ∈ ps, tag p ∈ lineSet)
    (hchain : TkChain12 tkAddr callRows addrs (s.reg rGoneHead) (s.reg rGoneTail) acc) :
    ∃ t callRows' order' addrs' work,
      (pushGonePtList12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0).Runs s t work
        (s.size + ps.length) ∧
      work ≤ 35 * ps.length + 6 ∧
      t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
      CallPool12 tickets callRows' (t.reg rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + ps.length ∧
      (∀ i ∈ frozen, callRows'.lookup i = callRows.lookup i) ∧
      (∀ a ∈ addrs', a ∉ frozen) ∧
      TkChain12 tkAddr callRows' addrs' (t.reg rGoneHead) (t.reg rGoneTail) (acc ++ ps.map tag) ∧
      (∀ reg : Fin R, reg ≠ rCurPt → reg ≠ rGoneHead → reg ≠ rGoneTail → reg ≠ rAr →
        reg ≠ rPTk → reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, _, _, _, _, hCP_Fl, _⟩, ⟨_, _, _, _, _, hGH_Fl, _⟩, ⟨_, _, _, _, hGT_Fl, _⟩,
    ⟨_, _, _, hA_Fl, _⟩, ⟨_, _, hZ_Fl, _⟩, _⟩ := hd
  let s1 := s.put rFlag (if s.reg rCurPt = s.reg rNil then .scalar 1 else .nil)
  have step1 := setEqFlag12_runs rCurPt rNil rFlag rT0 s
  have hs1Keep : ∀ reg : Fin R, reg ≠ rFlag → s1.reg reg = s.reg reg := fun reg h => Function.update_of_ne h ..
  obtain ⟨t, callRows', order', addrs', workL, hrunL, hworkL, htHeap, hdis', hpool', hcard',
      hpres, hfrzDis', hchain', htKeep⟩ :=
    pushGoneLoop_runs hdist frozen htkPts ps s1 callRows order addrs acc hheap hdis
      (hs1Keep rAr hA_Fl ▸ hpool) hfrzSub hfrzDis ((hs1Keep rNil hZ_Fl).trans hnil)
      (by simp [s1, Store.put, hnil, Function.update_of_ne hCP_Fl])
      (hs1Keep rCurPt hCP_Fl ▸ hpt) hpsIn
      (hs1Keep rGoneHead hGH_Fl ▸ hs1Keep rGoneTail hGT_Fl ▸ hchain)
  have hfull : (pushGonePtList12 rCurPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0).Runs s t _ _ :=
    Routine.seq_runs rT0 step1 hrunL
  exact ⟨t, callRows', order', addrs', _,
    hfull.mono le_rfl (by change max s.size (s.size + ps.length) ≤ _; omega),
    by omega, htHeap, hdis', hpool', hcard', hpres, hfrzDis', hchain',
    fun reg hCP hGH hGT hA hPT hC hFl h0 =>
      (htKeep reg hCP hGH hGT hA hPT hC hFl h0).trans (hs1Keep reg hFl)⟩

/-- Append an `.erase i` call cell (`[0] = .scalar 0`, `[1] = rTk`, `[2] = .nil`,
`[3] = .nil`, `[10] = rAr`, `[11] = .scalar 4`) onto `(rCallHead, rCallTail)`. -/
def appendEraseCall12 {R : ℕ} (rTk rCallHead rCallTail rAr rNil rCell rT0 : Fin R) : Routine R 12 :=
  let init : Script R 12 := ops [
    .assignment (.constant 0 rT0), .write rCell 0 rT0,
    .write rCell 1 rTk, .write rCell 2 rNil, .write rCell 3 rNil,
    .write rCell 10 rAr,
    .assignment (.constant 4 rT0), .write rCell 11 rT0,
    .assignment (.copy rCell rAr)]
  .seq rT0 (Barrier.allocReg rCell)
    (.seq rT0 (init.code rT0)
      (appendTail12 rCallHead rCallTail rCell rNil rT0 3))

theorem appendEraseCall12_runs {R : ℕ} {rTk rCallHead rCallTail rAr rNil rCell rT0 : Fin R}
    (hdist : [rTk, rCallHead, rCallTail, rAr, rNil, rCell, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets callRows frame : Rows 12} {order addrs : List ℕ} {cs : List RecordKeys.Call} {i : ℕ}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (hpool : CallPool12 tickets callRows (s.reg rAr) order)
    (hnil : s.reg rNil = .nil) (htk : s.reg rTk = .ptr (tkAddr i))
    (htkMem : tkAddr i ∈ tickets.keys) (hiIn : i ∈ lineSet)
    (hchain : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) (s.reg rCallTail) cs) :
    ∃ t callRows' order' addrs',
      (appendEraseCall12 rTk rCallHead rCallTail rAr rNil rCell rT0).Runs s t 30 (s.size + 1) ∧
      t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
      CallPool12 tickets callRows' (t.reg rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + 1 ∧
      CallChain12 tkAddr lineSet tag tickets callRows' addrs' (t.reg rCallHead) (t.reg rCallTail)
        (cs ++ [.erase i]) ∧
      (∀ reg : Fin R, reg ≠ rCallHead → reg ≠ rCallTail → reg ≠ rAr → reg ≠ rCell → reg ≠ rT0 →
        t.reg reg = s.reg reg) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨_, _, _, _, hTk_C, hTk_0⟩, ⟨hH_T, hH_A, _, hH_C, hH_0⟩, ⟨hT_A, _, hT_C, hT_0⟩,
    ⟨hA_Z, hA_C, hA_0⟩, ⟨hZ_C, hZ_0⟩, hC_0, _⟩ := hdist
  let gC := s.heap.keys.sup Nat.succ
  have hgFresh : gC ∉ s.heap.keys := fresh_notMem s.heap
  have hgC : gC ∉ callRows.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
  have hgF : gC ∉ frame.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let s1 : PointerMachine.Store R 12 := ⟨Function.update s.reg rCell (.ptr gC), s.heap.insert gC (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s rCell
  let rowC : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ => .nil)
        0 (.scalar 0)) 1 (.ptr (tkAddr i))) 2 .nil) 3 .nil) 10 (s.reg rAr)) 11 (.scalar 4)
  let s2 : PointerMachine.Store R 12 :=
    ⟨Function.update (Function.update (Function.update s1.reg rT0 (.scalar 0)) rT0 (.scalar 4)) rAr (.ptr gC),
      s.heap.insert gC rowC⟩
  have hins2 : s1.heap.insert gC rowC = s.heap.insert gC rowC := by
    apply Finmap.ext_lookup; intro x; by_cases eq : x = gC
    · subst eq; simp
    · simp [s1, Finmap.lookup_insert_of_ne _ eq]
  have hs1C : s1.reg rCell = .ptr gC := Function.update_self ..
  have hs1Tk : s1.reg rTk = .ptr (tkAddr i) := (Function.update_of_ne hTk_C ..).trans htk
  have hs1Nil : s1.reg rNil = .nil := (Function.update_of_ne hZ_C ..).trans hnil
  have hs1Ar : s1.reg rAr = s.reg rAr := Function.update_of_ne hA_C ..
  have hs1Lk : s1.heap.lookup gC = some (fun _ => .nil) := Finmap.lookup_insert _
  have ev2 : (ops [.assignment (.constant 0 rT0), .write rCell 0 rT0,
      .write rCell 1 rTk, .write rCell 2 rNil, .write rCell 3 rNil,
      .write rCell 10 rAr,
      .assignment (.constant 4 rT0), .write rCell 11 rT0,
      .assignment (.copy rCell rAr)] : Script R 12).exec s1 = some s2 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1C, hs1Tk, hs1Nil, hs1Ar, hs1Lk,
      Function.update_of_ne hC_0, Function.update_of_ne hTk_0, Function.update_of_ne hZ_0,
      Function.update_of_ne hA_0, s2, rowC, hins2]
  have step2 := ((ops [.assignment (.constant 0 rT0), .write rCell 0 rT0,
      .write rCell 1 rTk, .write rCell 2 rNil, .write rCell 3 rNil,
      .write rCell 10 rAr,
      .assignment (.constant 4 rT0), .write rCell 11 rT0,
      .assignment (.copy rCell rAr)] : Script R 12).sound rT0 ev2).1
  have hcost2 : (ops [.assignment (.constant 0 rT0), .write rCell 0 rT0,
      .write rCell 1 rTk, .write rCell 2 rNil, .write rCell 3 rNil,
      .write rCell 10 rAr,
      .assignment (.constant 4 rT0), .write rCell 11 rT0,
      .assignment (.copy rCell rAr)] : Script R 12).cost ≤ 18 := by simp [ops, Script.cost]
  let c2 := callRows.insert gC rowC
  have hs2Heap : s2.heap = c2 ∪ frame := by
    change s.heap.insert gC rowC = _
    rw [hheap, rows_insert_union (fun m => hgF (Finmap.mem_keys.mpr m))]
  have hdis2 : c2.Disjoint frame := rows_disjoint_insert_left hdis (fun m => hgF (Finmap.mem_keys.mpr m))
  have hpool2 : CallPool12 tickets c2 (.ptr gC) (gC :: order) := by
    refine hpool.pushFresh hgC (by simp [rowC]) fun f a hptr => ?_
    fin_cases f <;> simp [rowC] at hptr
    subst hptr; exact Finset.mem_union_right _ htkMem
  have hcell : CallCell12 tkAddr lineSet tag tickets callRows rowC (.erase i) :=
    ⟨by simp [rowC], by simp [rowC], hiIn, by simp [rowC]⟩
  have hsz1 : s1.size = s.size + 1 := by
    change (s.heap.insert gC (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert gC (fun _ => .nil)).keys = insert gC s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgFresh]
  have hsz2 : s2.size = s.size + 1 := by
    unfold PointerMachine.Store.size
    rw [hs2Heap, rows_union_card hdis2, hheap, rows_union_card hdis]
    have hk : c2.keys = insert gC callRows.keys := by ext x; simp [c2, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgC]; omega
  have hs2H : s2.reg rCallHead = s.reg rCallHead := by
    simp [s2, s1, Function.update_of_ne hH_A, Function.update_of_ne hH_0, Function.update_of_ne hH_C]
  have hs2T : s2.reg rCallTail = s.reg rCallTail := by
    simp [s2, s1, Function.update_of_ne hT_A, Function.update_of_ne hT_0, Function.update_of_ne hT_C]
  have hs2Cell : s2.reg rCell = .ptr gC := by
    simp [s2, Function.update_of_ne (Ne.symm hA_C), Function.update_of_ne hC_0, hs1C]
  have hs2Nil : s2.reg rNil = .nil := by
    simp [s2, Function.update_of_ne (Ne.symm hA_Z), Function.update_of_ne hZ_0, hs1Nil]
  have hc2Card : c2.keys.card = callRows.keys.card + 1 := by
    have hk : c2.keys = insert gC callRows.keys := by ext x; simp [c2, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgC]
  cases htw : s.reg rCallTail with
  | nil =>
    have hch' : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) .nil cs := htw ▸ hchain
    obtain ⟨rfl, rfl, _, _, hch⟩ := hch'.snoc hgC (row := rowC) (by simp [rowC]) hcell
    have step3 := appendTail12_runs_nil rCallHead rCallTail rCell rNil rT0 hH_T hH_C hT_C 3 s2 (hs2T.trans htw) hs2Nil hs2Cell
    have hfull : (appendEraseCall12 rTk rCallHead rCallTail rAr rNil rCell rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    refine ⟨_, c2, gC :: order, [gC],
      hfull.mono (by omega) (by rw [hsz1, hsz2]; omega),
      hs2Heap, hdis2, ?_, hc2Card, ?_, ?_⟩
    · simpa [Store.put, Function.update_of_ne (Ne.symm hT_A), Function.update_of_ne (Ne.symm hH_A), s2] using hpool2
    · simpa [Store.put, Function.update_of_ne hH_T] using hch
    · intro reg hH hT hA hC h0
      simp [s2, s1, Store.put, Function.update_of_ne hT, Function.update_of_ne hH,
        Function.update_of_ne hA, Function.update_of_ne h0, Function.update_of_ne hC]
  | scalar x =>
    have hch' : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) (.scalar x) cs := htw ▸ hchain
    have hbad := hch'.snoc hgC (row := rowC) (by simp [rowC]) hcell
    exact False.elim (by cases hbad.2.2.2.1)
  | ptr tPtr =>
    have hch' : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) (.ptr tPtr) cs := htw ▸ hchain
    obtain ⟨tRow, rdT, hch⟩ := hch'.snoc hgC (row := rowC) (by simp [rowC]) hcell
    have htMemC2 : tPtr ∈ c2 := Finmap.mem_of_lookup_eq_some rdT
    have htNotF : tPtr ∉ frame := fun m => hdis2 tPtr htMemC2 m
    have hrdTS : s2.heap.lookup tPtr = some tRow := by rw [hs2Heap, Finmap.lookup_union_left htMemC2, rdT]
    have step3 := appendTail12_runs_ptr rCallHead rCallTail rCell rNil rT0 hT_C 3 s2 (hs2T.trans htw) hs2Nil hs2Cell hrdTS
    have hfull : (appendEraseCall12 rTk rCallHead rCallTail rAr rNil rCell rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    let c3 := c2.insert tPtr (Function.update tRow 3 (.ptr gC))
    have hc3Card : c3.keys.card = callRows.keys.card + 1 := by
      have hk : c3.keys = c2.keys := by ext x; simp [c3, Finmap.mem_keys]; intro eq; subst eq; exact htMemC2
      rw [hk, hc2Card]
    have hpool3 : CallPool12 tickets c3 (.ptr gC) (gC :: order) := by
      have h3 : (3 : Fin 12) = Fin.castAdd 2 (3 : Fin 10) := rfl
      have hmemG : gC ∈ c2.keys := by simp [c2, Finmap.mem_keys]
      simpa [c3, h3] using hpool2.updateLink rdT (f := (3 : Fin 10)) hmemG
    refine ⟨_, c3, gC :: order, addrs ++ [gC],
      hfull.mono (by omega) (by rw [hsz1, hsz2]; omega),
      ?_, rows_disjoint_insert_left hdis2 htNotF, ?_, hc3Card, ?_, ?_⟩
    · change s2.heap.insert tPtr _ = _; rw [hs2Heap, rows_insert_union htNotF]
    · simpa [Function.update_of_ne (Ne.symm hT_A), s2] using hpool3
    · simpa [Function.update_of_ne hH_T, hs2H] using hch
    · intro reg _ hT hA hC h0
      simp [s2, s1, Function.update_of_ne hT, Function.update_of_ne hA,
        Function.update_of_ne h0, Function.update_of_ne hC]

/-- Append a `.publish gone rs` call cell onto `(rCallHead, rCallTail)`. -/
def appendPublishCall12 {R : ℕ} (rGone rReps rCallHead rCallTail rAr rNil rCell rT0 : Fin R) :
    Routine R 12 :=
  let init : Script R 12 := ops [
    .assignment (.constant 1 rT0), .write rCell 0 rT0,
    .write rCell 1 rGone, .write rCell 2 rReps, .write rCell 3 rNil,
    .write rCell 10 rAr,
    .assignment (.constant 4 rT0), .write rCell 11 rT0,
    .assignment (.copy rCell rAr)]
  .seq rT0 (Barrier.allocReg rCell)
    (.seq rT0 (init.code rT0)
      (appendTail12 rCallHead rCallTail rCell rNil rT0 3))

theorem appendPublishCall12_runs {R : ℕ} {rGone rReps rCallHead rCallTail rAr rNil rCell rT0 : Fin R}
    (hdist : [rGone, rReps, rCallHead, rCallTail, rAr, rNil, rCell, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets callRows frame : Rows 12} {order addrs : List ℕ}
    {cs : List RecordKeys.Call} {gone : List ℕ} {rs : List RecordKeys.Report}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (hpool : CallPool12 tickets callRows (s.reg rAr) order)
    (hnil : s.reg rNil = .nil)
    (hgoneIn : ∀ i ∈ gone, i ∈ lineSet)
    (hgone : TkList12 tkAddr callRows (s.reg rGone) gone)
    (hreps : ReportListOwned12 tkAddr lineSet tag tickets callRows (s.reg rReps) rs)
    (hchain : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) (s.reg rCallTail) cs) :
    ∃ t callRows' order' addrs',
      (appendPublishCall12 rGone rReps rCallHead rCallTail rAr rNil rCell rT0).Runs s t 30 (s.size + 1) ∧
      t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
      CallPool12 tickets callRows' (t.reg rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + 1 ∧
      CallChain12 tkAddr lineSet tag tickets callRows' addrs' (t.reg rCallHead) (t.reg rCallTail)
        (cs ++ [.publish gone rs]) ∧
      (∀ reg : Fin R, reg ≠ rCallHead → reg ≠ rCallTail → reg ≠ rAr → reg ≠ rCell → reg ≠ rT0 →
        t.reg reg = s.reg reg) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨_, _, _, _, _, hG_C, hG_0⟩, ⟨_, _, _, _, hR_C, hR_0⟩,
    ⟨hH_T, hH_A, _, hH_C, hH_0⟩, ⟨hT_A, _, hT_C, hT_0⟩,
    ⟨hA_Z, hA_C, hA_0⟩, ⟨hZ_C, hZ_0⟩, hC_0, _⟩ := hdist
  let gC := s.heap.keys.sup Nat.succ
  have hgFresh : gC ∉ s.heap.keys := fresh_notMem s.heap
  have hgC : gC ∉ callRows.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
  have hgF : gC ∉ frame.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let s1 : PointerMachine.Store R 12 := ⟨Function.update s.reg rCell (.ptr gC), s.heap.insert gC (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s rCell
  let rowC : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ => .nil)
        0 (.scalar 1)) 1 (s.reg rGone)) 2 (s.reg rReps)) 3 .nil) 10 (s.reg rAr)) 11 (.scalar 4)
  let s2 : PointerMachine.Store R 12 :=
    ⟨Function.update (Function.update (Function.update s1.reg rT0 (.scalar 1)) rT0 (.scalar 4)) rAr (.ptr gC),
      s.heap.insert gC rowC⟩
  have hins2 : s1.heap.insert gC rowC = s.heap.insert gC rowC := by
    apply Finmap.ext_lookup; intro x; by_cases eq : x = gC
    · subst eq; simp
    · simp [s1, Finmap.lookup_insert_of_ne _ eq]
  have hs1C : s1.reg rCell = .ptr gC := Function.update_self ..
  have hs1G : s1.reg rGone = s.reg rGone := Function.update_of_ne hG_C ..
  have hs1R : s1.reg rReps = s.reg rReps := Function.update_of_ne hR_C ..
  have hs1Nil : s1.reg rNil = .nil := (Function.update_of_ne hZ_C ..).trans hnil
  have hs1Ar : s1.reg rAr = s.reg rAr := Function.update_of_ne hA_C ..
  have hs1Lk : s1.heap.lookup gC = some (fun _ => .nil) := Finmap.lookup_insert _
  have ev2 : (ops [.assignment (.constant 1 rT0), .write rCell 0 rT0,
      .write rCell 1 rGone, .write rCell 2 rReps, .write rCell 3 rNil,
      .write rCell 10 rAr,
      .assignment (.constant 4 rT0), .write rCell 11 rT0,
      .assignment (.copy rCell rAr)] : Script R 12).exec s1 = some s2 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1C, hs1G, hs1R, hs1Nil, hs1Ar, hs1Lk,
      Function.update_of_ne hC_0, Function.update_of_ne hG_0, Function.update_of_ne hR_0,
      Function.update_of_ne hZ_0, Function.update_of_ne hA_0, s2, rowC, hins2]
  have step2 := ((ops [.assignment (.constant 1 rT0), .write rCell 0 rT0,
      .write rCell 1 rGone, .write rCell 2 rReps, .write rCell 3 rNil,
      .write rCell 10 rAr,
      .assignment (.constant 4 rT0), .write rCell 11 rT0,
      .assignment (.copy rCell rAr)] : Script R 12).sound rT0 ev2).1
  have hcost2 : (ops [.assignment (.constant 1 rT0), .write rCell 0 rT0,
      .write rCell 1 rGone, .write rCell 2 rReps, .write rCell 3 rNil,
      .write rCell 10 rAr,
      .assignment (.constant 4 rT0), .write rCell 11 rT0,
      .assignment (.copy rCell rAr)] : Script R 12).cost ≤ 18 := by simp [ops, Script.cost]
  let c2 := callRows.insert gC rowC
  have hs2Heap : s2.heap = c2 ∪ frame := by
    change s.heap.insert gC rowC = _
    rw [hheap, rows_insert_union (fun m => hgF (Finmap.mem_keys.mpr m))]
  have hdis2 : c2.Disjoint frame := rows_disjoint_insert_left hdis (fun m => hgF (Finmap.mem_keys.mpr m))
  have hgonePtr : ∀ a, s.reg rGone = .ptr a → a ∈ callRows.keys := fun a ha => by
    cases gone with
    | nil => rw [hgone] at ha; cases ha
    | cons _ _ =>
      obtain ⟨p, _, _, hp, rd, _⟩ := hgone
      rw [ha] at hp; obtain rfl := Word.ptr.inj hp; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have hrepsPtr : ∀ a, s.reg rReps = .ptr a → a ∈ callRows.keys := fun a ha => by
    cases rs with
    | nil => rw [hreps] at ha; cases ha
    | cons _ _ =>
      obtain ⟨p, _, _, _, _, _, hp, rd, _⟩ := hreps
      rw [ha] at hp; obtain rfl := Word.ptr.inj hp; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  have hpool2 : CallPool12 tickets c2 (.ptr gC) (gC :: order) := by
    refine hpool.pushFresh hgC (by simp [rowC]) fun f a hptr => ?_
    fin_cases f <;> simp [rowC] at hptr
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hgonePtr a hptr))
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hrepsPtr a hptr))
  have hcell : CallCell12 tkAddr lineSet tag tickets callRows rowC (.publish gone rs) :=
    ⟨s.reg rGone, s.reg rReps, by simp [rowC], by simp [rowC], by simp [rowC], by simp [rowC],
      hgoneIn, hgone, hreps⟩
  have hsz1 : s1.size = s.size + 1 := by
    change (s.heap.insert gC (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert gC (fun _ => .nil)).keys = insert gC s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgFresh]
  have hsz2 : s2.size = s.size + 1 := by
    unfold PointerMachine.Store.size
    rw [hs2Heap, rows_union_card hdis2, hheap, rows_union_card hdis]
    have hk : c2.keys = insert gC callRows.keys := by ext x; simp [c2, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgC]; omega
  have hs2H : s2.reg rCallHead = s.reg rCallHead := by
    simp [s2, s1, Function.update_of_ne hH_A, Function.update_of_ne hH_0, Function.update_of_ne hH_C]
  have hs2T : s2.reg rCallTail = s.reg rCallTail := by
    simp [s2, s1, Function.update_of_ne hT_A, Function.update_of_ne hT_0, Function.update_of_ne hT_C]
  have hs2Cell : s2.reg rCell = .ptr gC := by
    simp [s2, Function.update_of_ne (Ne.symm hA_C), Function.update_of_ne hC_0, hs1C]
  have hs2Nil : s2.reg rNil = .nil := by
    simp [s2, Function.update_of_ne (Ne.symm hA_Z), Function.update_of_ne hZ_0, hs1Nil]
  have hc2Card : c2.keys.card = callRows.keys.card + 1 := by
    have hk : c2.keys = insert gC callRows.keys := by ext x; simp [c2, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgC]
  cases htw : s.reg rCallTail with
  | nil =>
    have hch' : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) .nil cs := htw ▸ hchain
    obtain ⟨rfl, rfl, _, _, hch⟩ := hch'.snoc hgC (row := rowC) (by simp [rowC]) hcell
    have step3 := appendTail12_runs_nil rCallHead rCallTail rCell rNil rT0 hH_T hH_C hT_C 3 s2 (hs2T.trans htw) hs2Nil hs2Cell
    have hfull : (appendPublishCall12 rGone rReps rCallHead rCallTail rAr rNil rCell rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    refine ⟨_, c2, gC :: order, [gC],
      hfull.mono (by omega) (by rw [hsz1, hsz2]; omega),
      hs2Heap, hdis2, ?_, hc2Card, ?_, ?_⟩
    · simpa [Store.put, Function.update_of_ne (Ne.symm hT_A), Function.update_of_ne (Ne.symm hH_A), s2] using hpool2
    · simpa [Store.put, Function.update_of_ne hH_T] using hch
    · intro reg hH hT hA hC h0
      simp [s2, s1, Store.put, Function.update_of_ne hT, Function.update_of_ne hH,
        Function.update_of_ne hA, Function.update_of_ne h0, Function.update_of_ne hC]
  | scalar x =>
    have hch' : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) (.scalar x) cs := htw ▸ hchain
    have hbad := hch'.snoc hgC (row := rowC) (by simp [rowC]) hcell
    exact False.elim (by cases hbad.2.2.2.1)
  | ptr tPtr =>
    have hch' : CallChain12 tkAddr lineSet tag tickets callRows addrs (s.reg rCallHead) (.ptr tPtr) cs := htw ▸ hchain
    obtain ⟨tRow, rdT, hch⟩ := hch'.snoc hgC (row := rowC) (by simp [rowC]) hcell
    have htMemC2 : tPtr ∈ c2 := Finmap.mem_of_lookup_eq_some rdT
    have htNotF : tPtr ∉ frame := fun m => hdis2 tPtr htMemC2 m
    have hrdTS : s2.heap.lookup tPtr = some tRow := by rw [hs2Heap, Finmap.lookup_union_left htMemC2, rdT]
    have step3 := appendTail12_runs_ptr rCallHead rCallTail rCell rNil rT0 hT_C 3 s2 (hs2T.trans htw) hs2Nil hs2Cell hrdTS
    have hfull : (appendPublishCall12 rGone rReps rCallHead rCallTail rAr rNil rCell rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    let c3 := c2.insert tPtr (Function.update tRow 3 (.ptr gC))
    have hc3Card : c3.keys.card = callRows.keys.card + 1 := by
      have hk : c3.keys = c2.keys := by ext x; simp [c3, Finmap.mem_keys]; intro eq; subst eq; exact htMemC2
      rw [hk, hc2Card]
    have hpool3 : CallPool12 tickets c3 (.ptr gC) (gC :: order) := by
      have h3 : (3 : Fin 12) = Fin.castAdd 2 (3 : Fin 10) := rfl
      have hmemG : gC ∈ c2.keys := by simp [c2, Finmap.mem_keys]
      simpa [c3, h3] using hpool2.updateLink rdT (f := (3 : Fin 10)) hmemG
    refine ⟨_, c3, gC :: order, addrs ++ [gC],
      hfull.mono (by omega) (by rw [hsz1, hsz2]; omega),
      ?_, rows_disjoint_insert_left hdis2 htNotF, ?_, hc3Card, ?_, ?_⟩
    · change s2.heap.insert tPtr _ = _; rw [hs2Heap, rows_insert_union htNotF]
    · simpa [Function.update_of_ne (Ne.symm hT_A), s2] using hpool3
    · simpa [Function.update_of_ne hH_T, hs2H] using hch
    · intro reg _ hT hA hC h0
      simp [s2, s1, Function.update_of_ne hT, Function.update_of_ne hA,
        Function.update_of_ne h0, Function.update_of_ne hC]

end StreamBuilders

end DCH.Unified.Bootstrap.PrimaryCallList
