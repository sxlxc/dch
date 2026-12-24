module

public import DCH.Unified.Merger.FingerTree24Mut.Core
import Mathlib.Tactic

/-! Underflow repair invariant (`UnderInv`), root collapse, and right-sibling borrow/fuse steps (with real hardware `.release`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24Mut

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open DCH.Unified.Merger.FingerTree24
open scoped Classical

local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

/-! ### Section 4: Amortized `O(1)` Deletion (`deleteItemRoutine`) with Real Hardware `.release` -/

/-- Focus of an underflowing node at height `h`: 0 items, and either 0 children (`h = 0`)
or 1 surviving child `NTree k` (`h = k + 1`). -/
def UnderFocus : ℕ → Type
  | 0 => Unit
  | h + 1 => NTree h

def UnderFocus.inOrder : ∀ {h : ℕ}, UnderFocus h → List Item
  | 0, () => []
  | _ + 1, c => NTree.inOrder c

def UnderFocus.levelAt (uAddr d : ℕ) : ∀ {h : ℕ}, UnderFocus h → List ℕ
  | 0, () => if d = 0 then [uAddr] else []
  | h + 1, c => if d = h + 1 then [uAddr] else NTree.levelAt d c

def UnderFocus.credit : ∀ {h : ℕ}, UnderFocus h → ℕ
  | 0, () => 0
  | _ + 1, c => NTree.credit c

def UnderFocus.allAddrs (uAddr : ℕ) : ∀ {h : ℕ}, UnderFocus h → List ℕ
  | 0, () => [uAddr]
  | _ + 1, c => uAddr :: NTree.allAddrs c

def UnderFocus.NodesStored (owned : Rows) (uAddr par : ℕ) : ∀ {h : ℕ}, UnderFocus h → Prop
  | 0, () =>
      ∃ r, owned.lookup uAddr = some r ∧
        r parentField = .ptr par ∧
        r child0Field = .nil ∧ r child1Field = .nil ∧ r child2Field = .nil ∧ r child3Field = .nil ∧
        r item0Field = .nil ∧ r item1Field = .nil ∧ r item2Field = .nil
  | _ + 1, c =>
      (∃ r, owned.lookup uAddr = some r ∧
        r parentField = .ptr par ∧
        r child0Field = .ptr (NTree.rootAddr c) ∧ r child1Field = .nil ∧ r child2Field = .nil ∧ r child3Field = .nil ∧
        r item0Field = .nil ∧ r item1Field = .nil ∧ r item2Field = .nil) ∧
      NTree.NodesStored owned uAddr c

theorem UnderFocus.NodesStored.congr {h1 h2 : Rows} :
    ∀ {h : ℕ} {uAddr par : ℕ} {u : UnderFocus h},
      u.NodesStored h1 uAddr par →
      (∀ a ∈ u.allAddrs uAddr, AgreeStruct h1 h2 a) →
      u.NodesStored h2 uAddr par
  | 0, uAddr, par, (), ⟨r1, hl1, hp, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hag => by
      obtain ⟨r2, hl2, hf⟩ := hag uAddr (by simp [UnderFocus.allAddrs]) r1 hl1
      exact ⟨r2, hl2, (hf parentField (by decide)).trans hp,
        (hf child0Field (by decide)).trans hc0, (hf child1Field (by decide)).trans hc1,
        (hf child2Field (by decide)).trans hc2, (hf child3Field (by decide)).trans hc3,
        (hf item0Field (by decide)).trans hi0, (hf item1Field (by decide)).trans hi1,
        (hf item2Field (by decide)).trans hi2⟩
  | _ + 1, uAddr, par, c, ⟨⟨r1, hl1, hp, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hcSt⟩, hag => by
      obtain ⟨r2, hl2, hf⟩ := hag uAddr (by simp [UnderFocus.allAddrs]) r1 hl1
      refine ⟨⟨r2, hl2, (hf parentField (by decide)).trans hp,
        (hf child0Field (by decide)).trans hc0, (hf child1Field (by decide)).trans hc1,
        (hf child2Field (by decide)).trans hc2, (hf child3Field (by decide)).trans hc3,
        (hf item0Field (by decide)).trans hi0, (hf item1Field (by decide)).trans hi1,
        (hf item2Field (by decide)).trans hi2⟩,
        hcSt.congr (fun a ha => hag a (by simp [UnderFocus.allAddrs, ha]))⟩

def NPath.underItems {h H : ℕ} (ctx : NPath h H) (u : UnderFocus h) : List Item :=
  ctx.leftInOrder ++ u.inOrder ++ ctx.rightInOrder

def NPath.underLevel {h H : ℕ} (ctx : NPath h H) (d uAddr : ℕ) (u : UnderFocus h) : List ℕ :=
  if d ≤ h then ctx.leftLevel d ++ u.levelAt uAddr d ++ ctx.rightLevel d else ctx.upperLevel d

def NPath.underAllAddrs {h H : ℕ} (ctx : NPath h H) (uAddr : ℕ) (u : UnderFocus h) : List ℕ :=
  (ctx.underItems u).map Item.addr ++
    ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr u)).flatten

def underCredit {h H : ℕ} (ctx : NPath h H) (u : UnderFocus h) : ℕ :=
  ctx.credit + u.credit

theorem NPath.ctxAddrs_under_perm {h H : ℕ} (ctx : NPath h H) (uAddr : ℕ) (u : UnderFocus h) :
    (ctx.underAllAddrs uAddr u).Perm (ctx.ctxAddrs ++ u.allAddrs uAddr) := by
  have hH : h ≤ H := ctx.height_le
  cases h with
  | zero =>
      cases u
      have hI : ((ctx.underItems ()).map Item.addr).Perm
          (ctx.leftInOrder.map Item.addr ++ ctx.rightInOrder.map Item.addr) := by
        simp [NPath.underItems, UnderFocus.inOrder]
      let base := fun d => if d ≤ 0 then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d
      have hmap : ∀ d, (ctx.underLevel d uAddr ()).Perm (if d = 0 then [uAddr] ++ base d else base d) := by
        intro d
        by_cases hd : d = 0
        · subst hd
          simp only [NPath.underLevel, base, UnderFocus.levelAt, le_rfl, ↓reduceIte]
          rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
        · have hnle : ¬ d ≤ 0 := by omega
          simp only [NPath.underLevel, base, hd, hnle, ↓reduceIte]
          exact List.Perm.refl _
      have hfl : ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr ())).flatten.Perm
          ([uAddr] ++ ((List.range (H + 1)).map base).flatten) := by
        have haux : ∀ ds : List ℕ, (ds.map (fun d => ctx.underLevel d uAddr ())).flatten.Perm
            (ds.map (fun d => if d = 0 then [uAddr] ++ base d else base d)).flatten := by
          intro ds; induction ds with
          | nil => simp
          | cons d ds ih => exact (hmap d).append ih
        exact (haux _).trans (perm_flatten_map_ite_eq H 0 hH base [uAddr])
      refine (hI.append hfl).trans ?_
      simp only [NPath.ctxAddrs, UnderFocus.allAddrs, base]
      rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
  | succ k =>
      change (ctx.underAllAddrs uAddr (u : NTree k)).Perm _
      have hI : ((ctx.underItems (u : NTree k)).map Item.addr).Perm
          ((ctx.leftInOrder.map Item.addr ++ ctx.rightInOrder.map Item.addr) ++ NTree.allItemAddrs u) := by
        simp only [NPath.underItems, UnderFocus.inOrder, NTree.allItemAddrs, List.map_append]
        rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
      let base := fun d => if d ≤ k + 1 then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d
      have hmap : ∀ d, (ctx.underLevel d uAddr (u : NTree k)).Perm
          ((if d = k + 1 then [uAddr] ++ base d else base d) ++ NTree.levelAt d u) := by
        intro d
        by_cases hle : d ≤ k + 1
        · by_cases heq : d = k + 1
          · subst heq
            have hgt : k < k + 1 := Nat.lt_succ_self k
            simp only [NPath.underLevel, base, UnderFocus.levelAt, hle, ↓reduceIte, NTree.levelAt_gt u hgt, List.append_nil]
            rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
          · simp only [NPath.underLevel, base, UnderFocus.levelAt, hle, heq, ↓reduceIte]
            rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
        · have hgt : k < d := by omega
          have hne : d ≠ k + 1 := by omega
          simp only [NPath.underLevel, base, hle, hne, ↓reduceIte, NTree.levelAt_gt u hgt, List.append_nil]
          exact List.Perm.refl _
      have hfl : ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr (u : NTree k))).flatten.Perm
          ([uAddr] ++ ((List.range (H + 1)).map base).flatten ++ NTree.allNodeAddrs u) := by
        have haux : ∀ ds : List ℕ, (ds.map (fun d => ctx.underLevel d uAddr (u : NTree k))).flatten.Perm
            (ds.map (fun d => (if d = k + 1 then [uAddr] ++ base d else base d) ++ NTree.levelAt d u)).flatten := by
          intro ds; induction ds with
          | nil => simp
          | cons d ds ih => exact (hmap d).append ih
        refine (haux _).trans ?_
        refine (perm_flatten_map_append (List.range (H + 1)) _ (fun d => NTree.levelAt d u)).trans ?_
        rw [NTree.range_levelAt_eq_allNodeAddrs u (by omega)]
        exact (perm_flatten_map_ite_eq H (k + 1) hH base [uAddr]).append_right _
      refine (hI.append hfl).trans ?_
      simp only [NPath.ctxAddrs, UnderFocus.allAddrs, NTree.allAddrs, base]
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega

theorem NPath.ctxAddrs_comp_perm : ∀ {a b c : ℕ} (p : NPath a b) (q : NPath b c),
    (p.comp q).ctxAddrs.Perm (p.ctxAddrs ++ q.ctxAddrs)
  | _, _, _, .top, q => by simp [NPath.comp, NPath.ctxAddrs, NPath.leftInOrder, NPath.rightInOrder,
      NPath.leftLevel, NPath.rightLevel, NPath.upperLevel]
  | _, _, _, .up addr lIts rIts lCs rCs hl hr hlo hhi out, q => by
      simp only [NPath.comp]
      have h1 := NPath.ctxAddrs_up_perm addr lIts rIts lCs rCs hl hr hlo hhi (out.comp q)
      have h2 := NPath.ctxAddrs_up_perm addr lIts rIts lCs rCs hl hr hlo hhi out
      have ih := NPath.ctxAddrs_comp_perm out q
      refine h1.trans ?_
      have h3 := (ih.append_right ([addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
        lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs))
      have h4 : (out.ctxAddrs ++ q.ctxAddrs ++ ([addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
          lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs)).Perm
          ((out.ctxAddrs ++ [addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
            lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs) ++ q.ctxAddrs) := by
        rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
      have h1' : ((out.comp q).ctxAddrs ++ [addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
          lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs).Perm
          ((out.comp q).ctxAddrs ++ ([addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
            lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs)) := by
        rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
      exact (h1'.trans (h3.trans h4)).trans (h2.symm.append_right q.ctxAddrs)

theorem NPath.NodesStored_comp_swap {owned1 owned2 : Rows} :
    ∀ {a b c : ℕ} (p : NPath a b) (q1 q2 : NPath b c) (focusAddr : ℕ),
      (p.comp q1).NodesStored owned1 focusAddr →
      (∀ x ∈ p.ctxAddrs, AgreeStruct owned1 owned2 x) →
      (∀ r, q2.parentOf r = q1.parentOf r) →
      q2.NodesStored owned2 (p.rootOf focusAddr) →
      (p.comp q2).NodesStored owned2 focusAddr
  | _, _, _, .top, _, _, _, _, _, _, hq2 => hq2
  | h, _, _, .up addr lIts rIts lCs rCs hl hr hlo hhi out, q1, q2, focusAddr, hs, hag, hparEq, hq2 => by
      obtain ⟨⟨r1, hl1, hp, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hits, hlc, hrc, hout⟩ := hs
      have hperm := NPath.ctxAddrs_up_perm addr lIts rIts lCs rCs hl hr hlo hhi out
      have hagUp : ∀ x ∈ out.ctxAddrs ++ [addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
          lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs, AgreeStruct owned1 owned2 x :=
        fun x hx => hag x (hperm.mem_iff.mpr hx)
      have hagAddr : AgreeStruct owned1 owned2 addr := hagUp addr (by simp)
      obtain ⟨r2, hl2, hf⟩ := hagAddr r1 hl1
      have hparSame : (out.comp q2).parentOf addr = (out.comp q1).parentOf addr := by
        cases out with
        | top => exact hparEq addr
        | up _ _ _ _ _ _ _ _ _ _ => rfl
      refine ⟨⟨r2, hl2, (hf parentField (by decide)).trans (hp.trans (by rw [hparSame])),
        (hf child0Field (by decide)).trans hc0, (hf child1Field (by decide)).trans hc1,
        (hf child2Field (by decide)).trans hc2, (hf child3Field (by decide)).trans hc3,
        (hf item0Field (by decide)).trans hi0, (hf item1Field (by decide)).trans hi1,
        (hf item2Field (by decide)).trans hi2⟩, ?_, ?_, ?_, ?_⟩
      · intro it hit
        have hmem : it.addr ∈ lIts.map Item.addr ∨ it.addr ∈ rIts.map Item.addr := by
          rcases List.mem_append.mp hit with hL | hR
          · exact .inl (List.mem_map.mpr ⟨it, hL, rfl⟩)
          · exact .inr (List.mem_map.mpr ⟨it, hR, rfl⟩)
        exact (hits it hit).congr (hagUp it.addr (by rcases hmem with hm | hm <;> simp [hm]))
      · intro ch hch
        exact (hlc ch hch).congr (fun a ha => hagUp a (by
          simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨ch, hch, ha⟩)))
      · intro ch hch
        exact (hrc ch hch).congr (fun a ha => hagUp a (by
          simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨ch, hch, ha⟩))
      · exact NPath.NodesStored_comp_swap out q1 q2 addr hout
          (fun x hx => hagUp x (by simp [hx])) hparEq hq2

theorem NPath.credit_comp : ∀ {a b c : ℕ} (p : NPath a b) (q : NPath b c),
    (p.comp q).credit = p.credit + q.credit
  | _, _, _, .top, _ => by simp [NPath.comp, NPath.credit]
  | _, _, _, .up _ _ _ _ _ _ _ _ _ out, q => by
      simp only [NPath.comp, NPath.credit, NPath.credit_comp out q]; omega

theorem exec_free_owned {p : Fin R} {reg : Fin R → Word} {owned frame : Rows} {a : ℕ}
    (hp : reg p = .ptr a) (hmem : a ∈ owned) (hdisj : owned.Disjoint frame) :
    (Step.free p).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg, owned.erase a ∪ frame⟩ ∧
    (owned.erase a).Disjoint frame := by
  have hnotF : a ∉ frame := fun hf => hdisj a hmem hf
  refine ⟨?_, rows_disjoint_erase_left hdisj⟩
  simpa [rows_erase_union hnotF] using
    Step.exec_free p (s := ⟨reg, owned ∪ frame⟩) hp (Finmap.mem_union.mpr (.inl hmem))

/-- Underflow-repair loop invariant at height `h` inside `ctx : NPath h H`. -/
structure UnderInv {h H : ℕ} (ctx : NPath h H) (uAddr : ℕ) (u : UnderFocus h)
    (items : List Item) (owned : Rows) (s : Store24) (frame : Rows) : Prop where
  hheap : s.heap = owned ∪ frame
  hdisj : owned.Disjoint frame
  hregRoot : s.reg rRoot = .ptr (ctx.rootOf uAddr)
  hregNull : s.reg rNull = .nil
  hregUnder : s.reg reg4 = .ptr uAddr
  hnonempty : items ≠ []
  hitems : ctx.underItems u = items
  hnodup : (ctx.underAllAddrs uAddr u).Nodup
  hsorted : List.Pairwise (· < ·) (items.map Item.key)
  hkeys : owned.keys = (ctx.underAllAddrs uAddr u).toFinset
  hctxNodes : ctx.NodesStored owned uAddr
  huNodes : u.NodesStored owned uAddr (ctx.parentOf uAddr)
  hdllI : DLLAt owned (items.map Item.addr)
  hdllN : ∀ d ≤ H, DLLAt owned (ctx.underLevel d uAddr u)

/-- Postcondition of one `repairStep`: either the repair terminated with a valid `Tree24Model`
(credit increased by at most 2), or we fused and moved one level upward with credit strictly
decreasing by 2. -/
def RepairStepPost (H : ℕ) (items : List Item) (oldCredit : ℕ) (t : Store24) (frame : Rows) : Prop :=
  (∃ root' phi' owned',
    t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
    t.reg rRoot = .ptr root' ∧ t.reg rNull = .nil ∧ t.reg reg4 = .nil ∧
    Tree24Model root' items phi' owned' ∧ phi' ≤ oldCredit + 2) ∨
  (∃ (h' : ℕ) (ctx' : NPath h' H) (uAddr' : ℕ) (u' : UnderFocus h') (owned' : Rows),
    UnderInv ctx' uAddr' u' items owned' t frame ∧
    underCredit ctx' u' + 2 = oldCredit)

/-- Root collapse step: when the root drops to 0 items and 1 child, promote its sole child to
root and execute real hardware `.release` (`Step.free`) on the old root. -/
def rootCollapseStep : Step R 10 :=
  Step.seqList [
    .read reg4 child0Field reg6,
    .write reg6 parentField reg6,
    .free reg4,
    .copy reg6 rRoot,
    .clear reg4
  ]

theorem rootCollapseStep_exec {h : ℕ} {uAddr : ℕ} {u : UnderFocus h}
    {items : List Item} {owned frame : Rows} {reg : Fin R → Word}
    (hinv : UnderInv (.top : NPath h h) uAddr u items owned ⟨reg, owned ∪ frame⟩ frame) :
    ∃ t, rootCollapseStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost h items (underCredit (.top : NPath h h) u) t frame := by
  cases h with
  | zero =>
      cases u
      have hEq : [] = items := by simpa [NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder] using hinv.hitems
      exact (hinv.hnonempty hEq.symm).elim
  | succ k =>
      have hcreditEq : underCredit (.top : NPath (k + 1) (k + 1)) u = NTree.credit (u : NTree k) := by
        simp [underCredit, NPath.credit, UnderFocus.credit]
      let c : NTree k := u
      obtain ⟨⟨rU, hlU, _, hc0U, _⟩, hcSt⟩ := hinv.huNodes
      have hndPerm : (uAddr :: c.allAddrs).Nodup := by
        have hp := (NPath.ctxAddrs_under_perm (.top : NPath (k + 1) (k + 1)) uAddr c)
        have htop : (NPath.top : NPath (k + 1) (k + 1)).ctxAddrs = [] := by
          simp [NPath.ctxAddrs, NPath.leftInOrder, NPath.rightInOrder, NPath.leftLevel, NPath.rightLevel, NPath.upperLevel]
        rw [htop, List.nil_append] at hp
        exact (hp.nodup_iff).mp hinv.hnodup
      have hndC : c.allAddrs.Nodup := (List.nodup_cons.mp hndPerm).2
      have huNotC : uAddr ∉ c.allAddrs := (List.nodup_cons.mp hndPerm).1
      have hcRootInC : c.rootAddr ∈ c.allAddrs := by
        refine List.mem_append_right _ ((c.mem_allNodeAddrs_iff c.rootAddr).mpr ⟨k, le_rfl, by simp [NTree.levelAt_self]⟩)
      have hcNeU : c.rootAddr ≠ uAddr := fun eq => huNotC (eq ▸ hcRootInC)
      obtain ⟨rC, hlC⟩ : ∃ rC, owned.lookup c.rootAddr = some rC := by
        cases k with
        | zero => obtain ⟨⟨rC, hlC, _⟩, _⟩ := hcSt; exact ⟨rC, hlC⟩
        | succ _ => obtain ⟨⟨rC, hlC, _⟩, _, _⟩ := hcSt; exact ⟨rC, hlC⟩
      have hst1 : (Step.read reg4 child0Field reg6).exec ⟨reg, owned ∪ frame⟩ =
          some ⟨Function.update reg reg6 (.ptr c.rootAddr), owned ∪ frame⟩ := by
        have h := Step.exec_read reg4 child0Field reg6 (s := ⟨reg, owned ∪ frame⟩) hinv.hregUnder (lookup_union_owned hlU)
        rw [Store.put, hc0U] at h; exact h
      let reg1 := Function.update reg reg6 (.ptr c.rootAddr)
      let o1 := owned.insert c.rootAddr (Function.update rC parentField (.ptr c.rootAddr))
      have hd1 : o1.Disjoint frame :=
        rows_disjoint_insert_left hinv.hdisj (fun hf => hinv.hdisj c.rootAddr (Finmap.mem_of_lookup_eq_some hlC) hf)
      have hst2 : (Step.write reg6 parentField reg6).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg1, o1 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := parentField) (v := reg6) (reg := reg1)
          (by dsimp only [reg1]; eval_upd) hlC hinv.hdisj
        have hv : reg1 reg6 = .ptr c.rootAddr := by dsimp only [reg1]; eval_upd
        rw [hv] at h; exact h
      have huMem1 : uAddr ∈ o1 := Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some hlU))
      obtain ⟨hst3, hd2⟩ := exec_free_owned (p := reg4) (reg := reg1) (a := uAddr)
        (by dsimp only [reg1]; eval_upd; exact hinv.hregUnder) huMem1 hd1
      let o2 := o1.erase uAddr
      let reg2 := Function.update reg1 rRoot (.ptr c.rootAddr)
      let reg3 := Function.update reg2 reg4 .nil
      have hst4 : (Step.copy reg6 rRoot).exec ⟨reg1, o2 ∪ frame⟩ = some ⟨reg2, o2 ∪ frame⟩ := by
        simp [Step.exec, Store.put, reg2, reg1]
      have hst5 : (Step.clear reg4).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg3, o2 ∪ frame⟩ := by
        simp [Step.exec, Store.put, reg3]
      refine ⟨⟨reg3, o2 ∪ frame⟩, ?_, .inl ⟨c.rootAddr, c.credit, o2, rfl, hd2,
        by dsimp only [reg3, reg2]; eval_upd,
        by dsimp only [reg3, reg2, reg1]; eval_upd; exact hinv.hregNull,
        by dsimp only [reg3]; eval_upd, ?_, by rw [hcreditEq]; exact Nat.le_add_right _ 2⟩⟩
      · exact Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 (Step.exec_seq hst4 hst5)))
      · have hitemsEq : c.inOrder = items := by
          simpa [c, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder] using hinv.hitems
        have hkeys2 : o2.keys = c.allAddrs.toFinset := by
          have hk1 : o1.keys = owned.keys := keys_insert_of_lookup hlC
          have hp := (NPath.ctxAddrs_under_perm (.top : NPath (k + 1) (k + 1)) uAddr c)
          have htop : (NPath.top : NPath (k + 1) (k + 1)).ctxAddrs = [] := by
            simp [NPath.ctxAddrs, NPath.leftInOrder, NPath.rightInOrder, NPath.leftLevel, NPath.rightLevel, NPath.upperLevel]
          rw [htop, List.nil_append] at hp
          ext x
          simp only [o2, Finmap.keys_erase, Finset.mem_erase, hk1, hinv.hkeys, List.mem_toFinset]
          rw [hp.mem_iff]
          simp only [UnderFocus.allAddrs, List.mem_cons]
          constructor
          · rintro ⟨hne, rfl | hx⟩
            · exact (hne rfl).elim
            · exact hx
          · intro hx
            exact ⟨fun eq => huNotC (eq ▸ hx), .inr hx⟩
        have hcSt2 : c.NodesStored o2 c.rootAddr :=
          (hcSt.reparent hndC hlC).congr (fun a ha => agreeStruct_erase_ne (fun eq => huNotC (eq ▸ ha)))
        have hdllI2 : DLLAt o2 (c.inOrder.map Item.addr) := by
          have h1 : DLLAt o1 (c.inOrder.map Item.addr) :=
            (hitemsEq ▸ hinv.hdllI).congr_insert_struct hlC (by decide)
          refine h1.congr_erase_notMem (fun hm => huNotC (List.mem_append_left _ hm))
        have hdllN2 : ∀ d ≤ k, DLLAt o2 (c.levelAt d) := by
          intro d hd
          have h0 := hinv.hdllN d (by omega)
          have hne : d ≠ k + 1 := by omega
          have hlev : (NPath.top : NPath (k + 1) (k + 1)).underLevel d uAddr c = c.levelAt d := by
            simp [NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt, show d ≤ k + 1 by omega, hne]
          rw [hlev] at h0
          have h1 : DLLAt o1 (c.levelAt d) := h0.congr_insert_struct hlC (by decide)
          exact h1.congr_erase_notMem (fun hm => huNotC (List.mem_append_right _ ((c.mem_allNodeAddrs_iff uAddr).mpr ⟨d, hd, hm⟩)))
        exact ⟨k, c, rfl, hitemsEq, hndC, hinv.hsorted, hkeys2, hcSt2, hdllI2, hdllN2, rfl⟩

/-- Borrow from right sibling (`reg11`, which has ≥ 2 items): pull `sep` (`reg15`) down into `u`
(`reg4`), promote `sib.item0` (`reg18`) into `par.item0`, move `sib.child0` if `h > 0`, and shift
`sib` left by 1. Handles both `h = 0` and `h > 0` uniformly with zero allocations! -/
def borrowRightStep : Step R 10 :=
  Step.seqList [
    .read reg11 item2Field reg20,
    .read reg11 child0Field reg6,
    .read reg11 child1Field reg7,
    .read reg11 child2Field reg8,
    .read reg11 child3Field reg9,
    .write reg4 item0Field reg15,
    .write reg4 child1Field reg6,
    .write reg15 parentField reg4,
    .ifEq reg6 rNull .skip (.write reg6 parentField reg4),
    .write reg5 item0Field reg18,
    .write reg18 parentField reg5,
    writeNodeFieldsStep reg11 reg7 reg8 reg9 rNull reg19 reg20 rNull,
    .clear reg4
  ]

/-- Fuse underflowing `u` (`reg4`) with 1-item right sibling `sib` (`reg11`): move `sep` (`reg15`),
`sib.item0` (`reg18`), and `sib`'s children (if `h > 0`) into `u`, unlink and physically `.free`
`sib`, compact `par` (`reg5`), and continue upward iff `par` now has 0 items (`reg16 == rNull`). -/
def fuseRightStep : Step R 10 :=
  Step.seqList [
    .read reg11 child0Field reg6,
    .read reg11 child1Field reg7,
    .write reg4 child1Field reg6,
    .write reg4 child2Field reg7,
    .write reg4 item0Field reg15,
    .write reg4 item1Field reg18,
    .write reg15 parentField reg4,
    .write reg18 parentField reg4,
    .ifEq reg6 rNull .skip (Step.seqList [.write reg6 parentField reg4, .write reg7 parentField reg4]),
    dllUnlinkFreeStep reg11 reg19 reg20,
    writeNodeFieldsStep reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull,
    .ifEq reg16 rNull (.copy reg5 reg4) (.clear reg4)
  ]

theorem NPath.NodesStored.congr_ctxAddrs {h1 h2 : Rows} {h H : ℕ} {ctx : NPath h H} {focusAddr : ℕ}
    (hs : ctx.NodesStored h1 focusAddr)
    (hag : ∀ a ∈ ctx.ctxAddrs, AgreeStruct h1 h2 a) :
    ctx.NodesStored h2 focusAddr :=
  hs.congr (fun a ha => hag a ((ctx.mem_ctxAddrs_iff a).mpr ha))

theorem dllAt_of_lookup_eq_on {h1 h2 : Rows} {L : List ℕ}
    (hd : DLLAt h1 L) (heq : ∀ a ∈ L, h2.lookup a = h1.lookup a) : DLLAt h2 L :=
  hd.congr (fun a ha r hr => ⟨r, (heq a ha).trans hr, rfl, rfl⟩)

theorem nodup_ne_of_mem_lr {α : Type*} {L R : List α} (h : (L ++ R).Nodup)
    {a b : α} (ha : a ∈ L) (hb : b ∈ R) : a ≠ b :=
  (List.nodup_append.mp h).2.2 a ha b hb

theorem degreeCredit_le_two (d : ℕ) : degreeCredit d ≤ 2 := by
  unfold degreeCredit; split_ifs <;> omega

theorem underAllAddrs_disjoint_levels {h H : ℕ} {ctx : NPath h H} {uAddr : ℕ} {u : UnderFocus h}
    (hnd : (ctx.underAllAddrs uAddr u).Nodup) :
    (∀ a ∈ (ctx.underItems u).map Item.addr, ∀ d ≤ H, a ∉ ctx.underLevel d uAddr u) ∧
    (∀ d1 ≤ H, ∀ d2 ≤ H, d1 ≠ d2 → ∀ a ∈ ctx.underLevel d1 uAddr u, a ∉ ctx.underLevel d2 uAddr u) := by
  have h1 := List.nodup_append.mp hnd
  have hfl := List.nodup_flatten.mp h1.2.1
  constructor
  · intro a ha d hd ham
    have hmFl : a ∈ ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr u)).flatten :=
      List.mem_flatten.mpr ⟨ctx.underLevel d uAddr u, List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩, ham⟩
    exact h1.2.2 a ha a hmFl rfl
  · intro d1 hd1 d2 hd2 hne a ha1 ha2
    have hpw := List.pairwise_iff_getElem.mp hfl.2
    have hlt1 : d1 < ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr u)).length := by simp; omega
    have hlt2 : d2 < ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr u)).length := by simp; omega
    have hg1 : ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr u))[d1]'hlt1 = ctx.underLevel d1 uAddr u := by simp
    have hg2 : ((List.range (H + 1)).map (fun d => ctx.underLevel d uAddr u))[d2]'hlt2 = ctx.underLevel d2 uAddr u := by simp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpw d1 d2 hlt1 hlt2 hlt (hg1 ▸ ha1) (hg2 ▸ ha2)
    · exact hpw d2 d1 hlt2 hlt1 hgt (hg2 ▸ ha2) (hg1 ▸ ha1)

theorem borrowRightStep_exec_zero {H parAddr uAddr : ℕ}
    {sep : Item} {rIts' : List Item} {sib : NTree 0} {rCs' : List (NTree 0)}
    {hlenR : (sib :: rCs').length = (sep :: rIts').length}
    {hlo : 1 ≤ ([] : List Item).length + (sep :: rIts').length}
    {hhi : ([] : List Item).length + (sep :: rIts').length ≤ 3}
    {outer : NPath 1 H}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {s0 s1 : Item} {sRest : List Item}
    (hinv : UnderInv (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer)
      uAddr () items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = s0 :: s1 :: sRest)
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg11 : reg reg11 = .ptr sib.addr)
    (hreg15 : reg reg15 = .ptr sep.addr)
    (hreg18 : reg reg18 = .ptr s0.addr)
    (hreg19 : reg reg19 = .ptr s1.addr) :
    ∃ t, borrowRightStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer) ())
        t frame := by
  let ctx : NPath 0 H := NPath.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer
  have hctxPerm : (ctx.underAllAddrs uAddr ()).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ [uAddr]) := by
    refine (ctx.ctxAddrs_under_perm uAddr ()).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_nil, List.flatMap_nil, List.map_cons, List.flatMap_cons, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
      sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ [uAddr]).Nodup :=
    (hctxPerm.nodup_iff).mp hinv.hnodup
  obtain ⟨⟨rPar, hlPar, hpPar, hc0Par, hc1Par, hc2Par, hc3Par, hi0Par, hi1Par, hi2Par⟩,
    hitsPar, _, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hrchPar sib (by simp)
  have hsibPerm : sib.allAddrs.Perm (sib.addr :: s0.addr :: s1.addr :: sRest.map Item.addr) := by
    simpa [hsibItems] using NTree.allAddrs_leaf_perm sib
  have hndFlat : ([uAddr, sep.addr, parAddr, s0.addr, sib.addr] ++
      (outer.ctxAddrs ++ rIts'.map Item.addr ++ (s1.addr :: sRest.map Item.addr) ++
        rCs'.flatMap NTree.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ [uAddr]).Perm
        ([uAddr, sep.addr, parAddr, s0.addr, sib.addr] ++
          (outer.ctxAddrs ++ rIts'.map Item.addr ++ (s1.addr :: sRest.map Item.addr) ++
            rCs'.flatMap NTree.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 : ([uAddr, sep.addr, parAddr, s0.addr, sib.addr] : List ℕ).Nodup := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have huNeSep : uAddr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h5.1 (by simp [e])
  have huNeS0 : uAddr ≠ s0.addr := fun e => h5.1 (by simp [e])
  have huNeSib : uAddr ≠ sib.addr := fun e => h5.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h4.1 (by simp [e])
  have hsepNeS0 : sep.addr ≠ s0.addr := fun e => h4.1 (by simp [e])
  have hsepNeSib : sep.addr ≠ sib.addr := fun e => h4.1 (by simp [e])
  have hparNeS0 : parAddr ≠ s0.addr := fun e => h3.1 (by simp [e])
  have hparNeSib : parAddr ≠ sib.addr := fun e => h3.1 (by simp [e])
  have hs0NeSib : s0.addr ≠ sib.addr := fun e => h2.1 (by simp [e])
  obtain ⟨rU, hlU, hpU, hc0U, _, hc2U, hc3U, _, hi1U, hi2U⟩ := hinv.huNodes
  obtain ⟨⟨rSib, hlSib, hpSib, hc0Sib, hc1Sib, hc2Sib, hc3Sib, _, _, hi2Sib⟩, hitsSib⟩ := hsibSt
  have hs0St : ItemStored owned sib.addr s0 := hitsSib s0 (by rw [hsibItems]; simp)
  have ⟨rS0, hlS0, _, _⟩ := hs0St
  let reg1 := Function.update reg reg20 (optPtr (sRest[0]?.map Item.addr))
  let reg2 := Function.update reg1 reg6 .nil
  let reg3 := Function.update reg2 reg7 .nil
  let reg4' := Function.update reg3 reg8 .nil
  let reg5' := Function.update reg4' reg9 .nil
  have hstR1 : (Step.read reg11 item2Field reg20).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 item2Field reg20 (s := ⟨reg, owned ∪ frame⟩) hreg11 (lookup_union_owned hlSib)
    rw [Store.put, hi2Sib, hsibItems] at h; simpa [reg1] using h
  have hstR2 : (Step.read reg11 child0Field reg6).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child0Field reg6 (s := ⟨reg1, owned ∪ frame⟩) (by dsimp only [reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc0Sib] at h; exact h
  have hstR3 : (Step.read reg11 child1Field reg7).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child1Field reg7 (s := ⟨reg2, owned ∪ frame⟩) (by dsimp only [reg2, reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc1Sib] at h; exact h
  have hstR4 : (Step.read reg11 child2Field reg8).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child2Field reg8 (s := ⟨reg3, owned ∪ frame⟩) (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc2Sib] at h; exact h
  have hstR5 : (Step.read reg11 child3Field reg9).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child3Field reg9 (s := ⟨reg4', owned ∪ frame⟩) (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc3Sib] at h; exact h
  let rU1 := Function.update rU item0Field (.ptr sep.addr)
  let rU2 := Function.update rU1 child1Field .nil
  let o1 := owned.insert uAddr rU1
  let o2 := owned.insert uAddr rU2
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hinv.hdisj (fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf)
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hinv.hdisj (fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf)
  have hstW1 : (Step.write reg4 item0Field reg15).exec ⟨reg5', owned ∪ frame⟩ = some ⟨reg5', o1 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := item0Field) (v := reg15) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg4) hlU hinv.hdisj
    have hv : reg5' reg15 = .ptr sep.addr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg15
    rw [hv] at h; exact h
  have hstW2 : (Step.write reg4 child1Field reg6).exec ⟨reg5', o1 ∪ frame⟩ = some ⟨reg5', o2 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := child1Field) (v := reg6) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd1
    have hv : reg5' reg6 = .nil := by dsimp only [reg5', reg4', reg3, reg2]; eval_upd
    rw [hv, rows_insert_same] at h; exact h
  have hlSep2 : o2.lookup sep.addr = some rSep := by rw [Finmap.lookup_insert_of_ne _ huNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr uAddr)
  let o3 := o2.insert sep.addr rSep'
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstW3 : (Step.write reg15 parentField reg4).exec ⟨reg5', o2 ∪ frame⟩ = some ⟨reg5', o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg15) (f := parentField) (v := reg4) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg15) hlSep2 hd2
    have hv : reg5' reg4 = .ptr uAddr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg4
    rw [hv] at h; exact h
  have hstIf : (Step.ifEq reg6 rNull .skip (.write reg6 parentField reg4)).exec ⟨reg5', o3 ∪ frame⟩ = some ⟨reg5', o3 ∪ frame⟩ :=
    Step.exec_ifEq_true (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hregNull.symm) (Step.exec_skip _)
  have hlPar3 : o3.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ hsepNePar.symm, Finmap.lookup_insert_of_ne _ huNePar.symm]; exact hlPar
  let rPar' := Function.update rPar item0Field (.ptr s0.addr)
  let o4 := o3.insert parAddr rPar'
  have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hd3 (fun hf => hinv.hdisj parAddr (Finmap.mem_of_lookup_eq_some hlPar) hf)
  have hstW4 : (Step.write reg5 item0Field reg18).exec ⟨reg5', o3 ∪ frame⟩ = some ⟨reg5', o4 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg5) (f := item0Field) (v := reg18) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg5) hlPar3 hd3
    have hv : reg5' reg18 = .ptr s0.addr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg18
    rw [hv] at h; exact h
  have hlS04 : o4.lookup s0.addr = some rS0 := by
    rw [Finmap.lookup_insert_of_ne _ hparNeS0.symm, Finmap.lookup_insert_of_ne _ hsepNeS0.symm,
      Finmap.lookup_insert_of_ne _ huNeS0.symm]; exact hlS0
  let rS0' := Function.update rS0 parentField (.ptr parAddr)
  let o5 := o4.insert s0.addr rS0'
  have hd5 : o5.Disjoint frame := rows_disjoint_insert_left hd4 (fun hf => hinv.hdisj s0.addr (Finmap.mem_of_lookup_eq_some hlS0) hf)
  have hstW5 : (Step.write reg18 parentField reg5).exec ⟨reg5', o4 ∪ frame⟩ = some ⟨reg5', o5 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg18) (f := parentField) (v := reg5) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg18) hlS04 hd4
    have hv : reg5' reg5 = .ptr parAddr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg5
    rw [hv] at h; exact h
  have hlSib5 : o5.lookup sib.addr = some rSib := by
    rw [Finmap.lookup_insert_of_ne _ hs0NeSib.symm, Finmap.lookup_insert_of_ne _ hparNeSib.symm,
      Finmap.lookup_insert_of_ne _ hsepNeSib.symm, Finmap.lookup_insert_of_ne _ huNeSib.symm]; exact hlSib
  have hr5Sib : reg5' reg11 = .ptr sib.addr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg11
  obtain ⟨rSib', hstW6, hd6, hk6, _, _, hpSib', hc0Sib', hc1Sib', hc2Sib', hc3Sib', hi0Sib', hi1Sib', hi2Sib', hdllSib', hagSib'⟩ :=
    writeNodeFieldsStep_exec reg11 reg7 reg8 reg9 rNull reg19 reg20 rNull hr5Sib hlSib5 hd5
  let o6 := o5.insert sib.addr rSib'
  let regF := Function.update reg5' reg4 .nil
  have hstClr : (Step.clear reg4).exec ⟨reg5', o6 ∪ frame⟩ = some ⟨regF, o6 ∪ frame⟩ := by
    simp [Step.exec, Store.put, regF]
  let uNew : NTree 0 := ⟨uAddr, [sep], by simp, by simp⟩
  let sibNew : NTree 0 := ⟨sib.addr, s1 :: sRest, by simp,
    by have := sib.hhi; rw [hsibItems] at this; simp at this ⊢; omega⟩
  let parNew : NTree 1 := ⟨parAddr, s0 :: rIts', uNew :: sibNew :: rCs',
    by simp, by simp at hhi ⊢; omega, by simp at hlenR ⊢; omega⟩
  let newTree : NTree H := outer.plug parNew
  have hcreditLe : newTree.credit ≤ underCredit ctx () + 2 := by
    rw [outer.plug_credit parNew]
    have hsRestLe : sRest.length ≤ 1 := by have := sib.hhi; rw [hsibItems] at this; simp at this; omega
    have hsibNewCr : degreeCredit (sRest.length + 2) ≤ 1 := by
      unfold degreeCredit; split_ifs <;> omega
    have hparCr : degreeCredit ((s0 :: rIts').length + 1) = degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) := by
      simp
    change outer.credit + (degreeCredit ((s0 :: rIts').length + 1) +
      ((uNew.credit) + (sibNew.credit + (rCs'.map NTree.credit).sum))) ≤
      (degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) +
        0 + ((sib : NTree 0).credit + (rCs'.map NTree.credit).sum) + outer.credit) + 0 + 2
    rw [hparCr]
    have huCr : uNew.credit = 1 := rfl
    have hsCr : sibNew.credit = degreeCredit (sRest.length + 2) := rfl
    rw [huCr, hsCr]; omega
  refine ⟨⟨regF, o6 ∪ frame⟩, ?_, .inl ⟨newTree.rootAddr, newTree.credit, o6, rfl, hd6,
    by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregRoot, outer.plug_rootAddr parNew]; rfl,
    by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hregNull,
    by dsimp only [regF]; eval_upd, ?_, hcreditLe⟩⟩
  · exact Step.exec_seq hstR1 (Step.exec_seq hstR2 (Step.exec_seq hstR3 (Step.exec_seq hstR4
      (Step.exec_seq hstR5 (Step.exec_seq hstW1 (Step.exec_seq hstW2 (Step.exec_seq hstW3
        (Step.exec_seq hstIf (Step.exec_seq hstW4 (Step.exec_seq hstW5 (Step.exec_seq hstW6 hstClr)))))))))))
  · have hinOrd : newTree.inOrder = items := by
      rw [← hinv.hitems, outer.plug_inOrder parNew]
      have hparIn : parNew.inOrder = [sep, s0] ++ (s1 :: sRest) ++ interleaveSuffix rIts' (rCs'.map NTree.inOrder) := by
        change interleave ([sep] :: (s1 :: sRest) :: rCs'.map NTree.inOrder) (s0 :: rIts') = _
        simp only [interleave, List.cons_append, List.nil_append]
        have htail : interleave ((s1 :: sRest) :: rCs'.map NTree.inOrder) rIts' =
            (s1 :: sRest) ++ interleaveSuffix rIts' (rCs'.map NTree.inOrder) := by
          have := interleave_split [] [] (s1 :: sRest) rIts' (rCs'.map NTree.inOrder) rfl (by simp at hlenR ⊢; omega)
          simpa [interleavePrefix] using this
        rw [htail]; simp
      rw [hparIn]
      simp [NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        interleavePrefix, interleaveSuffix, NTree.inOrder, hsibItems, List.append_assoc]
    have hlevEq : ∀ d ≤ H, newTree.levelAt d = ctx.underLevel d uAddr () := by
      intro d _
      by_cases hd0 : d = 0
      · subst hd0
        rw [outer.plug_levelAt_le parNew (by omega)]
        have hparLv : parNew.levelAt 0 = [uAddr, sib.addr] ++ rCs'.flatMap (NTree.levelAt 0) := by
          change (uNew :: sibNew :: rCs').flatMap (NTree.levelAt 0) = _
          simp only [List.flatMap_cons]; rfl
        rw [hparLv]
        simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt, NTree.levelAt, List.append_assoc]
      · by_cases hd1 : d = 1
        · subst hd1
          rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
          simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
        · rw [outer.plug_levelAt_gt parNew (by omega)]
          simp [ctx, NPath.underLevel, NPath.upperLevel, hd0, hd1]
    have hallPerm : newTree.allAddrs.Perm (ctx.underAllAddrs uAddr ()) := by
      have h1 : newTree.allAddrs = newTree.inOrder.map Item.addr ++
          ((List.range (H + 1)).map (fun d => newTree.levelAt d)).flatten := by
        simp [NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels]
      rw [h1, hinOrd, ← hinv.hitems]
      have hmapEq : (List.range (H + 1)).map (fun d => newTree.levelAt d) =
          (List.range (H + 1)).map (fun d => ctx.underLevel d uAddr ()) :=
        List.map_congr_left (fun d hd => hlevEq d (Nat.lt_succ_iff.mp (List.mem_range.mp hd)))
      rw [hmapEq]; exact List.Perm.refl _
    have hkeys6 : o6.keys = newTree.allAddrs.toFinset := by
      rw [hk6, keys_insert_of_lookup hlS04, keys_insert_of_lookup hlPar3, keys_insert_of_lookup hlSep2,
        keys_insert_of_lookup hlU, hinv.hkeys]
      ext x; simp only [List.mem_toFinset]; exact hallPerm.mem_iff.symm
    have hagAll : ∀ a, a ≠ uAddr → a ≠ sep.addr → a ≠ parAddr → a ≠ s0.addr → a ≠ sib.addr →
        AgreeStruct owned o6 a := fun a hau hasep hapar has0 hasib =>
      agreeStruct_trans (agreeStruct_insert_ne hau)
        (agreeStruct_trans (agreeStruct_insert_ne hasep)
          (agreeStruct_trans (agreeStruct_insert_ne hapar)
            (agreeStruct_trans (agreeStruct_insert_ne has0) (hagSib' a hasib))))
    have hparChEq : ∀ j : ℕ,
        (List.map NTree.rootAddr ([] : List (NTree 0)) ++ [uAddr] ++ List.map NTree.rootAddr ((sib : NTree 0) :: rCs'))[j]? =
          parNew.children[j]?.map NTree.rootAddr := fun j => by
      rw [← List.getElem?_map]; rfl
    have hnodes6 : newTree.NodesStored o6 newTree.rootAddr := by
      rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
      refine ⟨houtSt.congr_ctxAddrs (fun a ha => hagAll a
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm), ?_⟩
      refine ⟨⟨rPar', by
          rw [Finmap.lookup_insert_of_ne _ hparNeSib, Finmap.lookup_insert_of_ne _ hparNeS0]; exact Finmap.lookup_insert _,
        by simp only [rPar', Function.update_of_ne (by decide : parentField ≠ item0Field), hpPar]; rfl,
        by simp only [rPar', Function.update_of_ne (by decide : child0Field ≠ item0Field), hc0Par, hparChEq 0],
        by simp only [rPar', Function.update_of_ne (by decide : child1Field ≠ item0Field), hc1Par, hparChEq 1],
        by simp only [rPar', Function.update_of_ne (by decide : child2Field ≠ item0Field), hc2Par, hparChEq 2],
        by simp only [rPar', Function.update_of_ne (by decide : child3Field ≠ item0Field), hc3Par, hparChEq 3],
        by simp [rPar', parNew, optPtr],
        by simp only [rPar', Function.update_of_ne (by decide : item1Field ≠ item0Field), hi1Par]; rfl,
        by simp only [rPar', Function.update_of_ne (by decide : item2Field ≠ item0Field), hi2Par]; rfl⟩, ?_, ?_⟩
      · intro it hit
        rcases List.mem_cons.mp hit with hEq | hit'
        · subst it
          have hs0St4 : ItemStored o4 sib.addr s0 := hs0St.congr
            (agreeStruct_trans (agreeStruct_insert_ne huNeS0.symm)
              (agreeStruct_trans (agreeStruct_insert_ne hsepNeS0.symm) (agreeStruct_insert_ne hparNeS0.symm)))
          exact (hs0St4.reparent hlS04).congr (hagSib' s0.addr hs0NeSib)
        · have hitMem : it.addr ∈ rIts'.map Item.addr := List.mem_map.mpr ⟨it, hit', rfl⟩
          exact (hitsPar it (by simp [hit'])).congr (hagAll it.addr
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · intro ch hch
        rcases List.mem_cons.mp hch with hEq | hch1
        · subst ch
          refine ⟨⟨rU2, by
              rw [Finmap.lookup_insert_of_ne _ huNeSib, Finmap.lookup_insert_of_ne _ huNeS0,
                Finmap.lookup_insert_of_ne _ huNePar, Finmap.lookup_insert_of_ne _ huNeSep]; exact Finmap.lookup_insert _,
            by dsimp only [rU2, rU1]; eval_upd; exact hpU,
            by dsimp only [rU2, rU1]; eval_upd; exact hc0U,
            by dsimp only [rU2]; eval_upd,
            by dsimp only [rU2, rU1]; eval_upd; exact hc2U,
            by dsimp only [rU2, rU1]; eval_upd; exact hc3U,
            by dsimp only [rU2, rU1]; eval_upd; rfl,
            by dsimp only [rU2, rU1]; eval_upd; exact hi1U,
            by dsimp only [rU2, rU1]; eval_upd; exact hi2U⟩, ?_⟩
          intro it hit
          have hEqI : it = sep := by simpa [uNew] using hit
          subst it
          have hsepSt2 : ItemStored o2 parAddr sep := hsepSt.congr (agreeStruct_insert_ne huNeSep.symm)
          exact (hsepSt2.reparent hlSep2).congr
            (agreeStruct_trans (agreeStruct_insert_ne hsepNePar)
              (agreeStruct_trans (agreeStruct_insert_ne hsepNeS0) (hagSib' sep.addr hsepNeSib)))
        · rcases List.mem_cons.mp hch1 with hEq | hch2
          · subst ch
            refine ⟨⟨rSib', Finmap.lookup_insert _, hpSib'.trans hpSib,
              by rw [hc0Sib']; dsimp only [reg5', reg4', reg3]; eval_upd,
              by rw [hc1Sib']; dsimp only [reg5', reg4']; eval_upd,
              by rw [hc2Sib']; dsimp only [reg5']; eval_upd,
              by rw [hc3Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hregNull,
              by rw [hi0Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg19,
              by rw [hi1Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rfl,
              by rw [hi2Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregNull]
                 have hlen : sRest.length ≤ 1 := by have := sib.hhi; rw [hsibItems] at this; simp at this; omega
                 cases sRest with | nil => rfl | cons _ sr => cases sr with | nil => rfl | cons _ _ => simp at hlen⟩, ?_⟩
            intro it hit
            have hitMem : it.addr ∈ s1.addr :: sRest.map Item.addr := by
              rcases List.mem_cons.mp hit with rfl | hr
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨it, hr, rfl⟩)
            have hmemR : it.addr ∈ outer.ctxAddrs ++ rIts'.map Item.addr ++ (s1.addr :: sRest.map Item.addr) ++
                rCs'.flatMap NTree.allAddrs := by
              simp only [List.mem_append]; exact .inl (.inr hitMem)
            exact (hitsSib it (by rw [hsibItems]; exact List.mem_cons_of_mem _ hit)).congr (hagAll it.addr
              (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm)
          · exact (hrchPar ch (by simp [hch2])).congr (fun a ha =>
              have haMem : a ∈ rCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hch2, ha⟩
              hagAll a
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
    have hdllKeep : ∀ L, DLLAt owned L → DLLAt o6 L := fun L hL => by
      have h1 : DLLAt o1 L := hL.congr_insert_struct hlU (by decide)
      have h2 : DLLAt o2 L := by
        have h2' := h1.congr_insert_struct (a := uAddr) (f := child1Field) (w := .nil) (Finmap.lookup_insert _) (by decide)
        rw [rows_insert_same] at h2'; exact h2'
      have h3 : DLLAt o3 L := h2.congr_insert_struct hlSep2 (by decide)
      have h4 : DLLAt o4 L := h3.congr_insert_struct hlPar3 (by decide)
      have h5 : DLLAt o5 L := h4.congr_insert_struct hlS04 (by decide)
      exact hdllSib' L h5
    exact ⟨H, newTree, rfl, hinOrd, (hallPerm.nodup_iff).mpr hinv.hnodup, hinv.hsorted, hkeys6,
      hnodes6, hdllKeep _ (hinOrd ▸ hinv.hdllI), fun d hd => hlevEq d hd ▸ hdllKeep _ (hinv.hdllN d hd), rfl⟩

theorem borrowRightStep_exec_succ {k H parAddr uAddr : ℕ}
    {sep : Item} {rIts' : List Item} {sib : NTree (k + 1)} {rCs' : List (NTree (k + 1))}
    {hlenR : (sib :: rCs').length = (sep :: rIts').length}
    {hlo : 1 ≤ ([] : List Item).length + (sep :: rIts').length}
    {hhi : ([] : List Item).length + (sep :: rIts').length ≤ 3}
    {outer : NPath (k + 2) H} {c : NTree k}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {s0 s1 : Item} {sRest : List Item}
    (hinv : UnderInv (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer)
      uAddr c items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = s0 :: s1 :: sRest)
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg11 : reg reg11 = .ptr sib.addr)
    (hreg15 : reg reg15 = .ptr sep.addr)
    (hreg18 : reg reg18 = .ptr s0.addr)
    (hreg19 : reg reg19 = .ptr s1.addr) :
    ∃ t, borrowRightStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer) c)
        t frame := by
  let ctx : NPath (k + 1) H := NPath.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer
  have hctxPerm : (ctx.underAllAddrs uAddr c).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)) := by
    refine (ctx.ctxAddrs_under_perm uAddr c).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_nil, List.flatMap_nil, List.map_cons, List.flatMap_cons, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
      sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)).Nodup :=
    (hctxPerm.nodup_iff).mp hinv.hnodup
  obtain ⟨⟨rPar, hlPar, hpPar, hc0Par, hc1Par, hc2Par, hc3Par, hi0Par, hi1Par, hi2Par⟩,
    hitsPar, _, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hrchPar sib (by simp)
  have hscLen : sib.children.length = sRest.length + 3 := by
    have := sib.hlen; rw [hsibItems] at this; simp at this; omega
  cases hsc0 : sib.children with
  | nil => simp [hsc0] at hscLen
  | cons sc0 scTail1 =>
  cases hsc1 : scTail1 with
  | nil => simp [hsc0, hsc1] at hscLen
  | cons sc1 scTail2 =>
  cases hsc2 : scTail2 with
  | nil => simp [hsc0, hsc1, hsc2] at hscLen
  | cons sc2 scRest =>
  have hscEq : sib.children = sc0 :: sc1 :: sc2 :: scRest := by rw [hsc0, hsc1, hsc2]
  have hsibPerm : sib.allAddrs.Perm
      (sib.addr :: s0.addr :: s1.addr :: sRest.map Item.addr ++
        sc0.allAddrs ++ sc1.allAddrs ++ sc2.allAddrs ++ scRest.flatMap NTree.allAddrs) := by
    refine (NTree.allAddrs_branch_perm sib).trans ?_
    simp only [hsibItems, hscEq, List.map_cons, List.flatMap_cons]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons]; omega
  have hsc0In : sc0.rootAddr ∈ sc0.allAddrs :=
    List.mem_append_right _ ((sc0.mem_allNodeAddrs_iff sc0.rootAddr).mpr ⟨k, le_rfl, by simp [NTree.levelAt_self]⟩)
  have hndFlat : ([uAddr, sep.addr, parAddr, s0.addr, sib.addr] ++
      (outer.ctxAddrs ++ rIts'.map Item.addr ++ (s1.addr :: sRest.map Item.addr) ++
        sc0.allAddrs ++ (sc1.allAddrs ++ sc2.allAddrs ++ scRest.flatMap NTree.allAddrs) ++
        rCs'.flatMap NTree.allAddrs ++ c.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)).Perm
        ([uAddr, sep.addr, parAddr, s0.addr, sib.addr] ++
          (outer.ctxAddrs ++ rIts'.map Item.addr ++ (s1.addr :: sRest.map Item.addr) ++
            sc0.allAddrs ++ (sc1.allAddrs ++ sc2.allAddrs ++ scRest.flatMap NTree.allAddrs) ++
            rCs'.flatMap NTree.allAddrs ++ c.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 : ([uAddr, sep.addr, parAddr, s0.addr, sib.addr] : List ℕ).Nodup := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have huNeSep : uAddr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h5.1 (by simp [e])
  have huNeS0 : uAddr ≠ s0.addr := fun e => h5.1 (by simp [e])
  have huNeSib : uAddr ≠ sib.addr := fun e => h5.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h4.1 (by simp [e])
  have hsepNeS0 : sep.addr ≠ s0.addr := fun e => h4.1 (by simp [e])
  have hsepNeSib : sep.addr ≠ sib.addr := fun e => h4.1 (by simp [e])
  have hparNeS0 : parAddr ≠ s0.addr := fun e => h3.1 (by simp [e])
  have hparNeSib : parAddr ≠ sib.addr := fun e => h3.1 (by simp [e])
  have hs0NeSib : s0.addr ≠ sib.addr := fun e => h2.1 (by simp [e])
  have hsc0Ne5 : ∀ x ∈ ([uAddr, sep.addr, parAddr, s0.addr, sib.addr] : List ℕ), x ≠ sc0.rootAddr := fun x hx =>
    nodup_ne_of_mem_lr hndFlat hx (by simp [hsc0In])
  have hndRest := (List.nodup_append.mp hndFlat).2.1
  have hndSc0 : sc0.allAddrs.Nodup := by
    have h1 := (List.nodup_append.mp hndRest).1
    have h2' := (List.nodup_append.mp h1).1
    have h3' := (List.nodup_append.mp h2').1
    exact (List.nodup_append.mp h3').2.1
  obtain ⟨⟨rU, hlU, hpU, hc0U, _, hc2U, hc3U, _, hi1U, hi2U⟩, hcSt⟩ := hinv.huNodes
  obtain ⟨⟨rSib, hlSib, hpSib, hc0Sib, hc1Sib, hc2Sib, hc3Sib, _, _, hi2Sib⟩, hitsSib, hchSib⟩ := hsibSt
  have hs0St : ItemStored owned sib.addr s0 := hitsSib s0 (by rw [hsibItems]; simp)
  have ⟨rS0, hlS0, _, _⟩ := hs0St
  have hsc0St : sc0.NodesStored owned sib.addr := hchSib sc0 (by rw [hscEq]; simp)
  obtain ⟨rSc0, hlSc0⟩ : ∃ rSc0, owned.lookup sc0.rootAddr = some rSc0 := by
    cases k with
    | zero => obtain ⟨⟨r, hl, _⟩, _⟩ := hsc0St; exact ⟨r, hl⟩
    | succ _ => obtain ⟨⟨r, hl, _⟩, _, _⟩ := hsc0St; exact ⟨r, hl⟩
  let reg1 := Function.update reg reg20 (optPtr (sRest[0]?.map Item.addr))
  let reg2 := Function.update reg1 reg6 (.ptr sc0.rootAddr)
  let reg3 := Function.update reg2 reg7 (.ptr sc1.rootAddr)
  let reg4' := Function.update reg3 reg8 (.ptr sc2.rootAddr)
  let reg5' := Function.update reg4' reg9 (optPtr (scRest[0]?.map NTree.rootAddr))
  have hstR1 : (Step.read reg11 item2Field reg20).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 item2Field reg20 (s := ⟨reg, owned ∪ frame⟩) hreg11 (lookup_union_owned hlSib)
    rw [Store.put, hi2Sib, hsibItems] at h; simpa [reg1] using h
  have hstR2 : (Step.read reg11 child0Field reg6).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child0Field reg6 (s := ⟨reg1, owned ∪ frame⟩) (by dsimp only [reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc0Sib, hscEq] at h; simpa [reg2, optPtr] using h
  have hstR3 : (Step.read reg11 child1Field reg7).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child1Field reg7 (s := ⟨reg2, owned ∪ frame⟩) (by dsimp only [reg2, reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc1Sib, hscEq] at h; simpa [reg3, optPtr] using h
  have hstR4 : (Step.read reg11 child2Field reg8).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child2Field reg8 (s := ⟨reg3, owned ∪ frame⟩) (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc2Sib, hscEq] at h; simpa [reg4', optPtr] using h
  have hstR5 : (Step.read reg11 child3Field reg9).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child3Field reg9 (s := ⟨reg4', owned ∪ frame⟩) (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc3Sib, hscEq] at h; simpa [reg5'] using h
  let rU1 := Function.update rU item0Field (.ptr sep.addr)
  let rU2 := Function.update rU1 child1Field (.ptr sc0.rootAddr)
  let o1 := owned.insert uAddr rU1
  let o2 := owned.insert uAddr rU2
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hinv.hdisj (fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf)
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hinv.hdisj (fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf)
  have hstW1 : (Step.write reg4 item0Field reg15).exec ⟨reg5', owned ∪ frame⟩ = some ⟨reg5', o1 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := item0Field) (v := reg15) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg4) hlU hinv.hdisj
    have hv : reg5' reg15 = .ptr sep.addr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg15
    rw [hv] at h; exact h
  have hstW2 : (Step.write reg4 child1Field reg6).exec ⟨reg5', o1 ∪ frame⟩ = some ⟨reg5', o2 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := child1Field) (v := reg6) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd1
    have hv : reg5' reg6 = .ptr sc0.rootAddr := by dsimp only [reg5', reg4', reg3, reg2]; eval_upd
    rw [hv, rows_insert_same] at h; exact h
  have hlSep2 : o2.lookup sep.addr = some rSep := by rw [Finmap.lookup_insert_of_ne _ huNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr uAddr)
  let o3 := o2.insert sep.addr rSep'
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstW3 : (Step.write reg15 parentField reg4).exec ⟨reg5', o2 ∪ frame⟩ = some ⟨reg5', o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg15) (f := parentField) (v := reg4) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg15) hlSep2 hd2
    have hv : reg5' reg4 = .ptr uAddr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg4
    rw [hv] at h; exact h
  have hlSc03 : o3.lookup sc0.rootAddr = some rSc0 := by
    rw [Finmap.lookup_insert_of_ne _ (hsc0Ne5 sep.addr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hsc0Ne5 uAddr (by simp)).symm]; exact hlSc0
  let rSc0' := Function.update rSc0 parentField (.ptr uAddr)
  let o3b := o3.insert sc0.rootAddr rSc0'
  have hd3b : o3b.Disjoint frame := rows_disjoint_insert_left hd3 (fun hf => hinv.hdisj sc0.rootAddr (Finmap.mem_of_lookup_eq_some hlSc0) hf)
  have hstIf : (Step.ifEq reg6 rNull .skip (.write reg6 parentField reg4)).exec ⟨reg5', o3 ∪ frame⟩ = some ⟨reg5', o3b ∪ frame⟩ := by
    apply Step.exec_ifEq_false (by
      change reg5' reg6 ≠ reg5' rNull
      have h6 : reg5' reg6 = .ptr sc0.rootAddr := by dsimp only [reg5', reg4', reg3, reg2]; eval_upd
      have hN : reg5' rNull = .nil := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hregNull
      rw [h6, hN]; simp)
    have h := exec_write_owned (b := reg6) (f := parentField) (v := reg4) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2]; eval_upd) hlSc03 hd3
    have hv : reg5' reg4 = .ptr uAddr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg4
    rw [hv] at h; exact h
  have hlPar3b : o3b.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ (hsc0Ne5 parAddr (by simp)),
      Finmap.lookup_insert_of_ne _ hsepNePar.symm, Finmap.lookup_insert_of_ne _ huNePar.symm]; exact hlPar
  let rPar' := Function.update rPar item0Field (.ptr s0.addr)
  let o4 := o3b.insert parAddr rPar'
  have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hd3b (fun hf => hinv.hdisj parAddr (Finmap.mem_of_lookup_eq_some hlPar) hf)
  have hstW4 : (Step.write reg5 item0Field reg18).exec ⟨reg5', o3b ∪ frame⟩ = some ⟨reg5', o4 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg5) (f := item0Field) (v := reg18) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg5) hlPar3b hd3b
    have hv : reg5' reg18 = .ptr s0.addr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg18
    rw [hv] at h; exact h
  have hlS04 : o4.lookup s0.addr = some rS0 := by
    rw [Finmap.lookup_insert_of_ne _ hparNeS0.symm, Finmap.lookup_insert_of_ne _ (hsc0Ne5 s0.addr (by simp)),
      Finmap.lookup_insert_of_ne _ hsepNeS0.symm, Finmap.lookup_insert_of_ne _ huNeS0.symm]; exact hlS0
  let rS0' := Function.update rS0 parentField (.ptr parAddr)
  let o5 := o4.insert s0.addr rS0'
  have hd5 : o5.Disjoint frame := rows_disjoint_insert_left hd4 (fun hf => hinv.hdisj s0.addr (Finmap.mem_of_lookup_eq_some hlS0) hf)
  have hstW5 : (Step.write reg18 parentField reg5).exec ⟨reg5', o4 ∪ frame⟩ = some ⟨reg5', o5 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg18) (f := parentField) (v := reg5) (reg := reg5')
      (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg18) hlS04 hd4
    have hv : reg5' reg5 = .ptr parAddr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg5
    rw [hv] at h; exact h
  have hlSib5 : o5.lookup sib.addr = some rSib := by
    rw [Finmap.lookup_insert_of_ne _ hs0NeSib.symm, Finmap.lookup_insert_of_ne _ hparNeSib.symm,
      Finmap.lookup_insert_of_ne _ (hsc0Ne5 sib.addr (by simp)),
      Finmap.lookup_insert_of_ne _ hsepNeSib.symm, Finmap.lookup_insert_of_ne _ huNeSib.symm]; exact hlSib
  have hr5Sib : reg5' reg11 = .ptr sib.addr := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg11
  obtain ⟨rSib', hstW6, hd6, hk6, _, _, hpSib', hc0Sib', hc1Sib', hc2Sib', hc3Sib', hi0Sib', hi1Sib', hi2Sib', hdllSib', hagSib'⟩ :=
    writeNodeFieldsStep_exec reg11 reg7 reg8 reg9 rNull reg19 reg20 rNull hr5Sib hlSib5 hd5
  let o6 := o5.insert sib.addr rSib'
  let regF := Function.update reg5' reg4 .nil
  have hstClr : (Step.clear reg4).exec ⟨reg5', o6 ∪ frame⟩ = some ⟨regF, o6 ∪ frame⟩ := by
    simp [Step.exec, Store.put, regF]
  let uNew : NTree (k + 1) := ⟨uAddr, [sep], [c, sc0], by simp, by simp, by simp⟩
  let sibNew : NTree (k + 1) := ⟨sib.addr, s1 :: sRest, sc1 :: sc2 :: scRest, by simp,
    by have := sib.hhi; rw [hsibItems] at this; simp at this ⊢; omega,
    by rw [hscEq] at hscLen; simp at hscLen ⊢; omega⟩
  let parNew : NTree (k + 2) := ⟨parAddr, s0 :: rIts', uNew :: sibNew :: rCs',
    by simp, by simp at hhi ⊢; omega, by simp at hlenR ⊢; omega⟩
  let newTree : NTree H := outer.plug parNew
  have hcreditLe : newTree.credit ≤ underCredit ctx c + 2 := by
    rw [outer.plug_credit parNew]
    have hsRestLe : sRest.length ≤ 1 := by have := sib.hhi; rw [hsibItems] at this; simp at this; omega
    have hsibNewCr : degreeCredit (sRest.length + 2) ≤ 1 := by unfold degreeCredit; split_ifs <;> omega
    have hparCr : degreeCredit ((s0 :: rIts').length + 1) = degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) := by
      simp
    change outer.credit + (degreeCredit ((s0 :: rIts').length + 1) +
      ((degreeCredit 2 + (c.credit + (sc0.credit + 0))) +
      ((degreeCredit (sRest.length + 2) + (sc1.credit + (sc2.credit + (scRest.map NTree.credit).sum))) +
      (rCs'.map NTree.credit).sum))) ≤
      (degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) +
        0 + ((degreeCredit (sib.items.length + 1) + (sib.children.map NTree.credit).sum) +
        (rCs'.map NTree.credit).sum) + outer.credit) + c.credit + 2
    rw [hparCr, hscEq]
    have hd2' : degreeCredit 2 = 1 := rfl
    simp only [List.map_cons, List.sum_cons, hd2']
    omega
  refine ⟨⟨regF, o6 ∪ frame⟩, ?_, .inl ⟨newTree.rootAddr, newTree.credit, o6, rfl, hd6,
    by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregRoot, outer.plug_rootAddr parNew]; rfl,
    by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hregNull,
    by dsimp only [regF]; eval_upd, ?_, hcreditLe⟩⟩
  · exact Step.exec_seq hstR1 (Step.exec_seq hstR2 (Step.exec_seq hstR3 (Step.exec_seq hstR4
      (Step.exec_seq hstR5 (Step.exec_seq hstW1 (Step.exec_seq hstW2 (Step.exec_seq hstW3
        (Step.exec_seq hstIf (Step.exec_seq hstW4 (Step.exec_seq hstW5 (Step.exec_seq hstW6 hstClr)))))))))))
  · have hinOrd : newTree.inOrder = items := by
      rw [← hinv.hitems, outer.plug_inOrder parNew]
      have hsibIn : (sib : NTree (k + 1)).inOrder = sc0.inOrder ++ [s0] ++ sibNew.inOrder := by
        change interleave (sib.children.map NTree.inOrder) sib.items = _
        rw [hsibItems, hscEq]
        simp [sibNew, NTree.inOrder, interleave, List.append_assoc]
      have hparIn : parNew.inOrder = (c.inOrder ++ [sep] ++ sc0.inOrder) ++ [s0] ++ sibNew.inOrder ++
          interleaveSuffix rIts' (rCs'.map NTree.inOrder) := by
        change interleave (uNew.inOrder :: sibNew.inOrder :: rCs'.map NTree.inOrder) (s0 :: rIts') = _
        have huIn : uNew.inOrder = c.inOrder ++ [sep] ++ sc0.inOrder := by
          simp [uNew, NTree.inOrder, interleave, List.append_assoc]
        simp only [interleave, huIn]
        have htail : interleave (sibNew.inOrder :: rCs'.map NTree.inOrder) rIts' =
            sibNew.inOrder ++ interleaveSuffix rIts' (rCs'.map NTree.inOrder) := by
          have := interleave_split [] [] sibNew.inOrder rIts' (rCs'.map NTree.inOrder) rfl (by simp at hlenR ⊢; omega)
          simpa [interleavePrefix] using this
        rw [htail]; simp [List.append_assoc]
      have hctxIn : ctx.underItems c = outer.leftInOrder ++ c.inOrder ++
          ([sep] ++ (sib : NTree (k + 1)).inOrder ++ interleaveSuffix rIts' (rCs'.map NTree.inOrder)) ++ outer.rightInOrder := by
        simp [ctx, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
          interleavePrefix, interleaveSuffix, List.append_assoc]
      rw [hctxIn, hparIn, hsibIn]; simp [List.append_assoc]
    have hlevEq : ∀ d ≤ H, newTree.levelAt d = ctx.underLevel d uAddr c := by
      intro d _
      by_cases hle : d ≤ k + 1
      · rw [outer.plug_levelAt_le parNew (by omega)]
        by_cases heq : d = k + 1
        · subst heq
          have hparLv : parNew.levelAt (k + 1) = [uAddr, sib.addr] ++ rCs'.flatMap (NTree.levelAt (k + 1)) := by
            change (if k + 1 = k + 2 then _ else (uNew :: sibNew :: rCs').flatMap (NTree.levelAt (k + 1))) = _
            simp only [show k + 1 ≠ k + 2 by omega, ↓reduceIte, List.flatMap_cons, NTree.levelAt_self]
            rfl
          rw [hparLv]
          simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt, NTree.levelAt_self,
            NTree.rootAddr, List.append_assoc]
        · have hne1 : d ≠ k + 2 := by omega
          have hparLv : parNew.levelAt d = c.levelAt d ++ sc0.levelAt d ++ sc1.levelAt d ++ sc2.levelAt d ++
              scRest.flatMap (NTree.levelAt d) ++ rCs'.flatMap (NTree.levelAt d) := by
            change (if d = k + 2 then _ else (uNew :: sibNew :: rCs').flatMap (NTree.levelAt d)) = _
            simp only [hne1, ↓reduceIte, List.flatMap_cons]
            have huLv : uNew.levelAt d = c.levelAt d ++ sc0.levelAt d := by
              change (if d = k + 1 then _ else [c, sc0].flatMap (NTree.levelAt d)) = _
              simp [heq]
            have hsLv : sibNew.levelAt d = sc1.levelAt d ++ sc2.levelAt d ++ scRest.flatMap (NTree.levelAt d) := by
              change (if d = k + 1 then _ else (sc1 :: sc2 :: scRest).flatMap (NTree.levelAt d)) = _
              simp [heq, List.append_assoc]
            rw [huLv, hsLv]; simp [List.append_assoc]
          have hsibLv : sib.levelAt d = sc0.levelAt d ++ sc1.levelAt d ++ sc2.levelAt d ++ scRest.flatMap (NTree.levelAt d) := by
            change (if d = k + 1 then _ else sib.children.flatMap (NTree.levelAt d)) = _
            rw [hscEq]; simp [heq, List.append_assoc]
          rw [hparLv]
          simp only [ctx, NPath.underLevel, hle, ↓reduceIte, NPath.leftLevel, NPath.rightLevel,
            UnderFocus.levelAt, heq, List.flatMap_nil, List.append_nil, List.flatMap_cons, hsibLv, List.append_assoc]
      · by_cases heq : d = k + 2
        · subst heq
          rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
          simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
        · rw [outer.plug_levelAt_gt parNew (by omega)]
          simp [ctx, NPath.underLevel, NPath.upperLevel, hle, heq]
    have hallPerm : newTree.allAddrs.Perm (ctx.underAllAddrs uAddr c) := by
      have h1 : newTree.allAddrs = newTree.inOrder.map Item.addr ++
          ((List.range (H + 1)).map (fun d => newTree.levelAt d)).flatten := by
        simp [NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels]
      rw [h1, hinOrd, ← hinv.hitems]
      have hmapEq : (List.range (H + 1)).map (fun d => newTree.levelAt d) =
          (List.range (H + 1)).map (fun d => ctx.underLevel d uAddr c) :=
        List.map_congr_left (fun d hd => hlevEq d (Nat.lt_succ_iff.mp (List.mem_range.mp hd)))
      rw [hmapEq]; exact List.Perm.refl _
    have hkeys6 : o6.keys = newTree.allAddrs.toFinset := by
      rw [hk6, keys_insert_of_lookup hlS04, keys_insert_of_lookup hlPar3b, keys_insert_of_lookup hlSc03,
        keys_insert_of_lookup hlSep2, keys_insert_of_lookup hlU, hinv.hkeys]
      ext x; simp only [List.mem_toFinset]; exact hallPerm.mem_iff.symm
    have hagAll : ∀ a, a ≠ uAddr → a ≠ sep.addr → a ≠ sc0.rootAddr → a ≠ parAddr → a ≠ s0.addr → a ≠ sib.addr →
        AgreeStruct owned o6 a := fun a hau hasep hasc0 hapar has0 hasib =>
      agreeStruct_trans (agreeStruct_insert_ne hau)
        (agreeStruct_trans (agreeStruct_insert_ne hasep)
          (agreeStruct_trans (agreeStruct_insert_ne hasc0)
            (agreeStruct_trans (agreeStruct_insert_ne hapar)
              (agreeStruct_trans (agreeStruct_insert_ne has0) (hagSib' a hasib)))))
    have hnotSc0 : ∀ {a : ℕ},
        a ∈ outer.ctxAddrs ∨ a ∈ rIts'.map Item.addr ∨ a ∈ s1.addr :: sRest.map Item.addr ∨
          a ∈ sc1.allAddrs ++ sc2.allAddrs ++ scRest.flatMap NTree.allAddrs ∨
          a ∈ rCs'.flatMap NTree.allAddrs ∨ a ∈ c.allAddrs →
        a ≠ sc0.rootAddr := by
      intro a ha
      have h1 := List.nodup_append.mp hndRest
      have h2' := List.nodup_append.mp h1.1
      have h3' := List.nodup_append.mp h2'.1
      have h4' := List.nodup_append.mp h3'.1
      rcases ha with hA | hB | hC | hD | hE | hF
      · exact h4'.2.2 a (by simp [hA]) sc0.rootAddr hsc0In
      · exact h4'.2.2 a (by simp [hB]) sc0.rootAddr hsc0In
      · exact h4'.2.2 a (by simp [hC]) sc0.rootAddr hsc0In
      · exact (h3'.2.2 sc0.rootAddr (by simp [hsc0In]) a hD).symm
      · exact (h2'.2.2 sc0.rootAddr (by simp [hsc0In]) a hE).symm
      · exact (h1.2.2 sc0.rootAddr (by simp [hsc0In]) a hF).symm
    have hparChEq : ∀ j : ℕ,
        (List.map NTree.rootAddr ([] : List (NTree (k + 1))) ++ [uAddr] ++
          List.map NTree.rootAddr ((sib : NTree (k + 1)) :: rCs'))[j]? =
          parNew.children[j]?.map NTree.rootAddr := fun j => by
      rw [← List.getElem?_map]; rfl
    have hnodes6 : newTree.NodesStored o6 newTree.rootAddr := by
      rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
      refine ⟨houtSt.congr_ctxAddrs (fun a ha => hagAll a
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (hnotSc0 (.inl ha))
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
        (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm), ?_⟩
      refine ⟨⟨rPar', by
          rw [Finmap.lookup_insert_of_ne _ hparNeSib, Finmap.lookup_insert_of_ne _ hparNeS0]; exact Finmap.lookup_insert _,
        by simp only [rPar', Function.update_of_ne (by decide : parentField ≠ item0Field), hpPar]; rfl,
        by simp only [rPar', Function.update_of_ne (by decide : child0Field ≠ item0Field), hc0Par, hparChEq 0],
        by simp only [rPar', Function.update_of_ne (by decide : child1Field ≠ item0Field), hc1Par, hparChEq 1],
        by simp only [rPar', Function.update_of_ne (by decide : child2Field ≠ item0Field), hc2Par, hparChEq 2],
        by simp only [rPar', Function.update_of_ne (by decide : child3Field ≠ item0Field), hc3Par, hparChEq 3],
        by simp [rPar', parNew, optPtr],
        by simp only [rPar', Function.update_of_ne (by decide : item1Field ≠ item0Field), hi1Par]; rfl,
        by simp only [rPar', Function.update_of_ne (by decide : item2Field ≠ item0Field), hi2Par]; rfl⟩, ?_, ?_⟩
      · intro it hit
        rcases List.mem_cons.mp hit with hEq | hit'
        · subst it
          have hs0St4 : ItemStored o4 sib.addr s0 := hs0St.congr
            (agreeStruct_trans (agreeStruct_insert_ne huNeS0.symm)
              (agreeStruct_trans (agreeStruct_insert_ne hsepNeS0.symm)
                (agreeStruct_trans (agreeStruct_insert_ne (hsc0Ne5 s0.addr (by simp))) (agreeStruct_insert_ne hparNeS0.symm))))
          exact (hs0St4.reparent hlS04).congr (hagSib' s0.addr hs0NeSib)
        · have hitMem : it.addr ∈ rIts'.map Item.addr := List.mem_map.mpr ⟨it, hit', rfl⟩
          exact (hitsPar it (by simp [hit'])).congr (hagAll it.addr
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (hnotSc0 (.inr (.inl hitMem)))
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · intro ch hch
        rcases List.mem_cons.mp hch with hEq | hch1
        · subst ch
          refine ⟨⟨rU2, by
              rw [Finmap.lookup_insert_of_ne _ huNeSib, Finmap.lookup_insert_of_ne _ huNeS0,
                Finmap.lookup_insert_of_ne _ huNePar, Finmap.lookup_insert_of_ne _ (hsc0Ne5 uAddr (by simp)),
                Finmap.lookup_insert_of_ne _ huNeSep]; exact Finmap.lookup_insert _,
            by dsimp only [rU2, rU1]; eval_upd; exact hpU,
            by dsimp only [rU2, rU1]; eval_upd; exact hc0U,
            by dsimp only [rU2]; eval_upd; rfl,
            by dsimp only [rU2, rU1]; eval_upd; exact hc2U,
            by dsimp only [rU2, rU1]; eval_upd; exact hc3U,
            by dsimp only [rU2, rU1]; eval_upd; rfl,
            by dsimp only [rU2, rU1]; eval_upd; exact hi1U,
            by dsimp only [rU2, rU1]; eval_upd; exact hi2U⟩, ?_, ?_⟩
          · intro it hit
            have hEqI : it = sep := by simpa [uNew] using hit
            subst it
            have hsepSt2 : ItemStored o2 parAddr sep := hsepSt.congr (agreeStruct_insert_ne huNeSep.symm)
            exact (hsepSt2.reparent hlSep2).congr
              (agreeStruct_trans (agreeStruct_insert_ne (hsc0Ne5 sep.addr (by simp)))
                (agreeStruct_trans (agreeStruct_insert_ne hsepNePar)
                  (agreeStruct_trans (agreeStruct_insert_ne hsepNeS0) (hagSib' sep.addr hsepNeSib))))
          · intro ch' hch'
            rcases List.mem_cons.mp hch' with hEq' | hch''
            · subst ch'
              exact hcSt.congr (fun a ha => hagAll a
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
                (hnotSc0 (.inr (.inr (.inr (.inr (.inr ha))))))
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
            · have hEq' : ch' = sc0 := by simpa using hch''
              subst ch'
              have hsc0St3 : sc0.NodesStored o3 sib.addr := hsc0St.congr (fun a ha =>
                agreeStruct_trans
                  (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                  (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm))
              exact (hsc0St3.reparent hndSc0 hlSc03).congr (fun a ha =>
                agreeStruct_trans
                  (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                  (agreeStruct_trans
                    (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                    (hagSib' a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)))
        · rcases List.mem_cons.mp hch1 with hEq | hch2
          · subst ch
            refine ⟨⟨rSib', Finmap.lookup_insert _, hpSib'.trans hpSib,
              by rw [hc0Sib']; dsimp only [reg5', reg4', reg3]; eval_upd; rfl,
              by rw [hc1Sib']; dsimp only [reg5', reg4']; eval_upd; rfl,
              by rw [hc2Sib']; dsimp only [reg5']; eval_upd; rfl,
              by rw [hc3Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregNull]
                 have hlen : scRest.length ≤ 1 := by rw [hscEq] at hscLen; have := sib.hhi; rw [hsibItems] at this; simp at this hscLen; omega
                 cases scRest with | nil => rfl | cons _ sr => cases sr with | nil => rfl | cons _ _ => simp at hlen,
              by rw [hi0Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hreg19,
              by rw [hi1Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rfl,
              by rw [hi2Sib']; dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregNull]
                 have hlen : sRest.length ≤ 1 := by have := sib.hhi; rw [hsibItems] at this; simp at this; omega
                 cases sRest with | nil => rfl | cons _ sr => cases sr with | nil => rfl | cons _ _ => simp at hlen⟩, ?_, ?_⟩
            · intro it hit
              have hitMem : it.addr ∈ s1.addr :: sRest.map Item.addr := by
                rcases List.mem_cons.mp hit with rfl | hr
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨it, hr, rfl⟩)
              have hmemR : it.addr ∈ outer.ctxAddrs ++ rIts'.map Item.addr ++ (s1.addr :: sRest.map Item.addr) ++
                  sc0.allAddrs ++ (sc1.allAddrs ++ sc2.allAddrs ++ scRest.flatMap NTree.allAddrs) ++
                  rCs'.flatMap NTree.allAddrs ++ c.allAddrs := by
                simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inr hitMem))))
              exact (hitsSib it (by rw [hsibItems]; exact List.mem_cons_of_mem _ hit)).congr (hagAll it.addr
                (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                (hnotSc0 (.inr (.inr (.inl hitMem))))
                (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm)
            · intro ch' hch'
              have hchMem : ch' ∈ sc1 :: sc2 :: scRest := hch'
              exact (hchSib ch' (by rw [hscEq]; exact List.mem_cons_of_mem _ hchMem)).congr (fun a ha =>
                have haMem : a ∈ sc1.allAddrs ++ sc2.allAddrs ++ scRest.flatMap NTree.allAddrs := by
                  rcases List.mem_cons.mp hchMem with rfl | h1
                  · simp [ha]
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · simp [ha]
                    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ch', h2, ha⟩)
                have hmemR : a ∈ outer.ctxAddrs ++ rIts'.map Item.addr ++ (s1.addr :: sRest.map Item.addr) ++
                    sc0.allAddrs ++ (sc1.allAddrs ++ sc2.allAddrs ++ scRest.flatMap NTree.allAddrs) ++
                    rCs'.flatMap NTree.allAddrs ++ c.allAddrs :=
                  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ haMem))
                hagAll a
                  (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                  (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                  (hnotSc0 (.inr (.inr (.inr (.inl haMem)))))
                  (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                  (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm
                  (nodup_ne_of_mem_lr hndFlat (by simp) hmemR).symm)
          · exact (hrchPar ch (by simp [hch2])).congr (fun a ha =>
              have haMem : a ∈ rCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hch2, ha⟩
              hagAll a
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (hnotSc0 (.inr (.inr (.inr (.inr (.inl haMem))))))
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
                (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
    have hdllKeep : ∀ L, DLLAt owned L → DLLAt o6 L := fun L hL => by
      have h1 : DLLAt o1 L := hL.congr_insert_struct hlU (by decide)
      have h2 : DLLAt o2 L := by
        have h2' := h1.congr_insert_struct (a := uAddr) (f := child1Field) (w := .ptr sc0.rootAddr) (Finmap.lookup_insert _) (by decide)
        rw [rows_insert_same] at h2'; exact h2'
      have h3 : DLLAt o3 L := h2.congr_insert_struct hlSep2 (by decide)
      have h3b : DLLAt o3b L := h3.congr_insert_struct hlSc03 (by decide)
      have h4 : DLLAt o4 L := h3b.congr_insert_struct hlPar3b (by decide)
      have h5 : DLLAt o5 L := h4.congr_insert_struct hlS04 (by decide)
      exact hdllSib' L h5
    exact ⟨H, newTree, rfl, hinOrd, (hallPerm.nodup_iff).mpr hinv.hnodup, hinv.hsorted, hkeys6,
      hnodes6, hdllKeep _ (hinOrd ▸ hinv.hdllI), fun d hd => hlevEq d hd ▸ hdllKeep _ (hinv.hdllN d hd), rfl⟩

theorem fuseRightStep_exec_zero {H parAddr uAddr : ℕ}
    {sep : Item} {rIts' : List Item} {sib : NTree 0} {rCs' : List (NTree 0)}
    {hlenR : (sib :: rCs').length = (sep :: rIts').length}
    {hlo : 1 ≤ ([] : List Item).length + (sep :: rIts').length}
    {hhi : ([] : List Item).length + (sep :: rIts').length ≤ 3}
    {outer : NPath 1 H}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {s0 : Item}
    (hinv : UnderInv (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer)
      uAddr () items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = [s0])
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg10 : reg reg10 = .ptr uAddr)
    (hreg11 : reg reg11 = .ptr sib.addr)
    (hreg12 : reg reg12 = optPtr (rCs'[0]?.map NTree.rootAddr))
    (hreg13 : reg reg13 = optPtr (rCs'[1]?.map NTree.rootAddr))
    (hreg15 : reg reg15 = .ptr sep.addr)
    (hreg16 : reg reg16 = optPtr (rIts'[0]?.map Item.addr))
    (hreg17 : reg reg17 = optPtr (rIts'[1]?.map Item.addr))
    (hreg18 : reg reg18 = .ptr s0.addr) :
    ∃ t, fuseRightStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer) ())
        t frame := by
  let ctx : NPath 0 H := NPath.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer
  have hctxPerm : (ctx.underAllAddrs uAddr ()).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ [uAddr]) := by
    refine (ctx.ctxAddrs_under_perm uAddr ()).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_nil, List.flatMap_nil, List.map_cons, List.flatMap_cons, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
      sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ [uAddr]).Nodup :=
    (hctxPerm.nodup_iff).mp hinv.hnodup
  have hsibPerm : sib.allAddrs.Perm [sib.addr, s0.addr] := by
    simpa [hsibItems] using NTree.allAddrs_leaf_perm sib
  have hndFlat : ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] ++
      (outer.ctxAddrs ++ rIts'.map Item.addr ++ rCs'.flatMap NTree.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ [uAddr]).Perm
        ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] ++
          (outer.ctxAddrs ++ rIts'.map Item.addr ++ rCs'.flatMap NTree.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 : ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] : List ℕ).Nodup := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have huNeSep : uAddr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have huNeS0 : uAddr ≠ s0.addr := fun e => h5.1 (by simp [e])
  have huNeSib : uAddr ≠ sib.addr := fun e => h5.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h5.1 (by simp [e])
  have hsepNeS0 : sep.addr ≠ s0.addr := fun e => h4.1 (by simp [e])
  have hsepNeSib : sep.addr ≠ sib.addr := fun e => h4.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h4.1 (by simp [e])
  have hs0NeSib : s0.addr ≠ sib.addr := fun e => h3.1 (by simp [e])
  have hs0NePar : s0.addr ≠ parAddr := fun e => h3.1 (by simp [e])
  have hsibNePar : sib.addr ≠ parAddr := fun e => h2.1 (by simp [e])
  obtain ⟨⟨rPar, hlPar, hpPar, _⟩, hitsPar, _, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hrchPar sib (by simp)
  obtain ⟨rU, hlU, hpU, hc0U, _, _, hc3U, _, _, hi2U⟩ := hinv.huNodes
  obtain ⟨⟨rSib, hlSib, _, hc0Sib, hc1Sib, _⟩, hitsSib⟩ := hsibSt
  have hs0St : ItemStored owned sib.addr s0 := hitsSib s0 (by rw [hsibItems]; simp)
  have ⟨rS0, hlS0, _, _⟩ := hs0St
  -- Reads from `sib`
  let reg1 := Function.update reg reg6 .nil
  let reg2 := Function.update reg1 reg7 .nil
  have hstR1 : (Step.read reg11 child0Field reg6).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child0Field reg6 (s := ⟨reg, owned ∪ frame⟩) hreg11 (lookup_union_owned hlSib)
    rw [Store.put, hc0Sib] at h; exact h
  have hstR2 : (Step.read reg11 child1Field reg7).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child1Field reg7 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc1Sib] at h; exact h
  -- 4 writes to `u`
  let rU1 := Function.update rU child1Field .nil
  let rU2 := Function.update rU1 child2Field .nil
  let rU3 := Function.update rU2 item0Field (.ptr sep.addr)
  let rU4 := Function.update rU3 item1Field (.ptr s0.addr)
  let o1 := owned.insert uAddr rU1
  let o2 := owned.insert uAddr rU2
  let o3 := owned.insert uAddr rU3
  let o4 := owned.insert uAddr rU4
  have huNotF : uAddr ∉ frame := fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hstW1 : (Step.write reg4 child1Field reg6).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, o1 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := child1Field) (v := reg6) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) hlU hinv.hdisj
    have hv : reg2 reg6 = .nil := by dsimp only [reg2, reg1]; eval_upd
    rw [hv] at h; exact h
  have hstW2 : (Step.write reg4 child2Field reg7).exec ⟨reg2, o1 ∪ frame⟩ = some ⟨reg2, o2 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := child2Field) (v := reg7) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd1
    have hv : reg2 reg7 = .nil := by dsimp only [reg2]; eval_upd
    rw [hv, rows_insert_same] at h; exact h
  have hstW3 : (Step.write reg4 item0Field reg15).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg2, o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := item0Field) (v := reg15) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd2
    have hv : reg2 reg15 = .ptr sep.addr := by dsimp only [reg2, reg1]; eval_upd; exact hreg15
    rw [hv, rows_insert_same] at h; exact h
  have hstW4 : (Step.write reg4 item1Field reg18).exec ⟨reg2, o3 ∪ frame⟩ = some ⟨reg2, o4 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := item1Field) (v := reg18) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd3
    have hv : reg2 reg18 = .ptr s0.addr := by dsimp only [reg2, reg1]; eval_upd; exact hreg18
    rw [hv, rows_insert_same] at h; exact h
  -- Reparent `sep` and `s0` to `u`
  have hlSep4 : o4.lookup sep.addr = some rSep := by rw [Finmap.lookup_insert_of_ne _ huNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr uAddr)
  let o5 := o4.insert sep.addr rSep'
  have hd5 : o5.Disjoint frame := rows_disjoint_insert_left hd4 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstW5 : (Step.write reg15 parentField reg4).exec ⟨reg2, o4 ∪ frame⟩ = some ⟨reg2, o5 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg15) (f := parentField) (v := reg4) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg15) hlSep4 hd4
    have hv : reg2 reg4 = .ptr uAddr := by dsimp only [reg2, reg1]; eval_upd; exact hreg4
    rw [hv] at h; exact h
  have hlS05 : o5.lookup s0.addr = some rS0 := by
    rw [Finmap.lookup_insert_of_ne _ hsepNeS0.symm, Finmap.lookup_insert_of_ne _ huNeS0.symm]; exact hlS0
  let rS0' := Function.update rS0 parentField (.ptr uAddr)
  let o6 := o5.insert s0.addr rS0'
  have hd6 : o6.Disjoint frame := rows_disjoint_insert_left hd5 (fun hf => hinv.hdisj s0.addr (Finmap.mem_of_lookup_eq_some hlS0) hf)
  have hstW6 : (Step.write reg18 parentField reg4).exec ⟨reg2, o5 ∪ frame⟩ = some ⟨reg2, o6 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg18) (f := parentField) (v := reg4) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg18) hlS05 hd5
    have hv : reg2 reg4 = .ptr uAddr := by dsimp only [reg2, reg1]; eval_upd; exact hreg4
    rw [hv] at h; exact h
  have hstIf : (Step.ifEq reg6 rNull .skip (Step.seqList [.write reg6 parentField reg4, .write reg7 parentField reg4])).exec
      ⟨reg2, o6 ∪ frame⟩ = some ⟨reg2, o6 ∪ frame⟩ :=
    Step.exec_ifEq_true (by dsimp only [reg2, reg1]; eval_upd; exact hregNull.symm) (Step.exec_skip _)
  -- Preserve DLLs up to `o6`
  have hdll6 : ∀ L, DLLAt owned L → DLLAt o6 L := fun L hL => by
    have h1 : DLLAt o1 L := hL.congr_insert_struct hlU (by decide)
    have h2 : DLLAt o2 L := by
      have h := h1.congr_insert_struct (a := uAddr) (f := child2Field) (w := .nil) (Finmap.lookup_insert _) (by decide)
      rw [rows_insert_same] at h; exact h
    have h3 : DLLAt o3 L := by
      have h := h2.congr_insert_struct (a := uAddr) (f := item0Field) (w := .ptr sep.addr) (Finmap.lookup_insert _) (by decide)
      rw [rows_insert_same] at h; exact h
    have h4 : DLLAt o4 L := by
      have h := h3.congr_insert_struct (a := uAddr) (f := item1Field) (w := .ptr s0.addr) (Finmap.lookup_insert _) (by decide)
      rw [rows_insert_same] at h; exact h
    have h5 : DLLAt o5 L := h4.congr_insert_struct hlSep4 (by decide)
    exact h5.congr_insert_struct hlS05 (by decide)
  -- Unlink and `.free` `sib` from level 0!
  let pre0 := outer.leftLevel 0 ++ [uAddr]
  let suf0 := rCs'.flatMap (NTree.levelAt 0) ++ outer.rightLevel 0
  have hlev0Eq : ctx.underLevel 0 uAddr () = pre0 ++ [sib.addr] ++ suf0 := by
    simp [ctx, pre0, suf0, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt,
      NTree.levelAt, List.flatMap_cons, List.append_assoc]
  have hndLev0 : (pre0 ++ [sib.addr] ++ suf0).Nodup := by
    rw [← hlev0Eq]
    have h1 := (List.nodup_append.mp hinv.hnodup).2.1
    exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
  have hdllLev0_6 : DLLAt o6 (pre0 ++ [sib.addr] ++ suf0) :=
    hlev0Eq ▸ hdll6 _ (hinv.hdllN 0 (by omega))
  obtain ⟨oFree, hstFree, hdFree, hkFree, hdllLev0F, hagFree, hlkFree⟩ :=
    dllUnlinkFreeStep_exec (rD := reg11) (rP := reg19) (rN := reg20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨reg2, o6 ∪ frame⟩ o6 frame pre0 suf0 sib.addr rfl hd6
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg11)
      (by dsimp only [reg2, reg1]; eval_upd; exact hregNull)
      hdllLev0_6 hndLev0
  let reg3 := Function.update (Function.update reg2 reg19
    (optPtr (if pre0 = [] then some sib.addr else pre0.getLast?))) reg20 (optPtr suf0.head?)
  -- Show `parAddr ∉ ctx.underLevel 0 uAddr ()` so `oFree.lookup parAddr = some rPar`!
  have hdisjLv := underAllAddrs_disjoint_levels hinv.hnodup
  have hHge1 : 1 ≤ H := outer.height_le
  have hparInL1 : parAddr ∈ ctx.underLevel 1 uAddr () := by
    simp [ctx, NPath.underLevel, NPath.upperLevel]
  have hparNotL0 : parAddr ∉ pre0 ++ [sib.addr] ++ suf0 :=
    hlev0Eq ▸ hdisjLv.2 1 hHge1 0 (by omega) (by decide) parAddr hparInL1
  have hlPar6 : o6.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ hs0NePar.symm, Finmap.lookup_insert_of_ne _ hsepNePar.symm,
      Finmap.lookup_insert_of_ne _ huNePar.symm]; exact hlPar
  have hlParFree : oFree.lookup parAddr = some rPar := by
    rw [hlkFree parAddr hsibNePar.symm
      (fun p ps hp => fun eq => hparNotL0 (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => hparNotL0 (by rw [eq, hx]; simp))]
    exact hlPar6
  have hr3Par : reg3 reg5 = .ptr parAddr := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg5
  obtain ⟨rPar', hstPar, hdPar, hkPar, _, _, hpPar', hc0Par', hc1Par', hc2Par', hc3Par', hi0Par', hi1Par', hi2Par', hdllPar', hagPar'⟩ :=
    writeNodeFieldsStep_exec reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull hr3Par hlParFree hdFree
  let oFinal := oFree.insert parAddr rPar'
  -- Helper: preserve `DLLAt` for `items` and every level `d` (`1 ≤ d ≤ H`)
  have hdllItemsF : DLLAt oFinal (items.map Item.addr) := by
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll6 _ hinv.hdllI) (fun a ha => ?_)
    have haNot0 : a ∉ pre0 ++ [sib.addr] ++ suf0 :=
      hlev0Eq ▸ hdisjLv.1 a (hinv.hitems.symm ▸ ha) 0 (by omega)
    exact hlkFree a (fun eq => haNot0 (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNot0 (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNot0 (by rw [eq, hx]; simp))
  have hdllPosF : ∀ d, 1 ≤ d → d ≤ H → DLLAt oFinal (ctx.underLevel d uAddr ()) := by
    intro d hd1 hdH
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll6 _ (hinv.hdllN d hdH)) (fun a ha => ?_)
    have haNot0 : a ∉ pre0 ++ [sib.addr] ++ suf0 :=
      hlev0Eq ▸ hdisjLv.2 d hdH 0 (by omega) (by omega) a ha
    exact hlkFree a (fun eq => haNot0 (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNot0 (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNot0 (by rw [eq, hx]; simp))
  have hkeysFinal : oFinal.keys = owned.keys.erase sib.addr := by
    rw [hkPar, hkFree, keys_insert_of_lookup hlS05, keys_insert_of_lookup hlSep4, keys_insert_of_lookup hlU]
  have hagFinal : ∀ a, a ≠ uAddr → a ≠ sep.addr → a ≠ s0.addr → a ≠ sib.addr → a ≠ parAddr →
      AgreeStruct owned oFinal a := fun a hau hasep has0 hasib hapar =>
    agreeStruct_trans (agreeStruct_insert_ne hau)
      (agreeStruct_trans (agreeStruct_insert_ne hasep)
        (agreeStruct_trans (agreeStruct_insert_ne has0)
          (agreeStruct_trans (hagFree a hasib) (hagPar' a hapar))))
  -- Build `uNew : NTree 0` and verify its `NodesStored`!
  let uNew : NTree 0 := ⟨uAddr, [sep, s0], by simp, by simp⟩
  have huNewSt : uNew.NodesStored oFinal parAddr := by
    have huAg : AgreeStruct o6 oFinal uAddr := agreeStruct_trans (hagFree uAddr huNeSib) (hagPar' uAddr huNePar)
    have hlU6 : o6.lookup uAddr = some rU4 := by
      rw [Finmap.lookup_insert_of_ne _ huNeS0, Finmap.lookup_insert_of_ne _ huNeSep]; exact Finmap.lookup_insert _
    obtain ⟨rUF, hlUF, hfUF⟩ := huAg rU4 hlU6
    refine ⟨⟨rUF, hlUF,
      (hfUF parentField (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hpU),
      (hfUF child0Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hc0U),
      (hfUF child1Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd),
      (hfUF child2Field (by decide)).trans (by dsimp only [rU4, rU3, rU2]; eval_upd),
      (hfUF child3Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hc3U),
      (hfUF item0Field (by decide)).trans (by dsimp only [rU4, rU3]; eval_upd; rfl),
      (hfUF item1Field (by decide)).trans (by dsimp only [rU4]; eval_upd; rfl),
      (hfUF item2Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hi2U)⟩, ?_⟩
    intro it hit
    rcases List.mem_cons.mp hit with hEq | hit1
    · subst it
      have hsepSt4 : ItemStored o4 parAddr sep := hsepSt.congr (agreeStruct_insert_ne huNeSep.symm)
      exact (hsepSt4.reparent hlSep4).congr
        (agreeStruct_trans (agreeStruct_insert_ne hsepNeS0)
          (agreeStruct_trans (hagFree sep.addr hsepNeSib) (hagPar' sep.addr hsepNePar)))
    · have hEq : it = s0 := by simpa using hit1
      subst it
      have hs0St5 : ItemStored o5 sib.addr s0 := hs0St.congr
        (agreeStruct_trans (agreeStruct_insert_ne huNeS0.symm) (agreeStruct_insert_ne hsepNeS0.symm))
      exact (hs0St5.reparent hlS05).congr
        (agreeStruct_trans (hagFree s0.addr hs0NeSib) (hagPar' s0.addr hs0NePar))
  have houtFinal : outer.NodesStored oFinal parAddr := houtSt.congr_ctxAddrs (fun a ha => hagFinal a
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
  have hpreSeq : ∀ st u,
      st.exec ⟨reg3, oFinal ∪ frame⟩ = some u →
      (Step.seqList [
        .read reg11 child0Field reg6, .read reg11 child1Field reg7,
        .write reg4 child1Field reg6, .write reg4 child2Field reg7,
        .write reg4 item0Field reg15, .write reg4 item1Field reg18,
        .write reg15 parentField reg4, .write reg18 parentField reg4,
        .ifEq reg6 rNull .skip (Step.seqList [.write reg6 parentField reg4, .write reg7 parentField reg4]),
        dllUnlinkFreeStep reg11 reg19 reg20,
        writeNodeFieldsStep reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull,
        st]).exec ⟨reg, owned ∪ frame⟩ = some u := fun st u hu =>
    Step.exec_seq hstR1 (Step.exec_seq hstR2 (Step.exec_seq hstW1 (Step.exec_seq hstW2
      (Step.exec_seq hstW3 (Step.exec_seq hstW4 (Step.exec_seq hstW5 (Step.exec_seq hstW6
        (Step.exec_seq hstIf (Step.exec_seq hstFree (Step.exec_seq hstPar hu))))))))))
  -- Branch on whether `par` now underflows (`rIts' = []` vs `rIts' = r0 :: rIts2`)!
  by_cases hrNil : rIts' = []
  · have hrcNil : rCs' = [] := by have := hlenR; rw [hrNil] at this; simpa using this
    have h16Nil : reg3 reg16 = reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hregNull, hrNil]; rfl
    let regF := Function.update reg3 reg4 (.ptr parAddr)
    have hstEnd : (Step.ifEq reg16 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_true h16Nil
      simp only [Step.exec, Store.put, hr3Par]; rfl
    have hitemsNew : outer.underItems (uNew : UnderFocus 1) = items := by
      rw [← hinv.hitems]
      simp [uNew, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        NTree.inOrder, interleavePrefix, interleaveSuffix, hsibItems, hrNil, hrcNil, List.append_assoc]
    have hpermNew : (ctx.underAllAddrs uAddr ()).Perm (sib.addr :: outer.underAllAddrs parAddr (uNew : UnderFocus 1)) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_under_perm parAddr (uNew : UnderFocus 1)
      refine (List.Perm.trans ?_ (hp2.symm.cons sib.addr))
      have huPerm : (uNew : NTree 0).allAddrs.Perm [uAddr, sep.addr, s0.addr] := by
        simpa [uNew] using NTree.allAddrs_leaf_perm uNew
      rw [hrNil, hrcNil]
      simp only [List.map_nil, List.flatMap_nil, UnderFocus.allAddrs]
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hux := List.perm_iff_count.mp huPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx hux ⊢; omega
    have hndNew : (outer.underAllAddrs parAddr (uNew : UnderFocus 1)).Nodup :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have hsibNotNew : sib.addr ∉ outer.underAllAddrs parAddr (uNew : UnderFocus 1) :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = (outer.underAllAddrs parAddr (uNew : UnderFocus 1)).toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x
      simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => hsibNotNew (e ▸ hx), .inr hx⟩⟩
    have hparUnderSt : UnderFocus.NodesStored (h := 1) oFinal parAddr (outer.parentOf parAddr) uNew := by
      refine ⟨⟨rPar', Finmap.lookup_insert _, hpPar'.trans hpPar,
        by rw [hc0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg10,
        by rw [hc1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg12, hrcNil]; rfl,
        by rw [hc2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg13, hrcNil]; rfl,
        by rw [hc3Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull,
        by rw [hi0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hrNil]; rfl,
        by rw [hi1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg17, hrNil]; rfl,
        by rw [hi2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull⟩, huNewSt⟩
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (outer.underLevel d parAddr (uNew : UnderFocus 1)) := by
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0
        have hEq : outer.underLevel 0 parAddr (uNew : UnderFocus 1) = pre0 ++ suf0 := by
          simp [pre0, suf0, hrcNil, NPath.underLevel, UnderFocus.levelAt, uNew, NTree.levelAt, List.append_assoc]
        rw [hEq]; exact hdllPar' _ hdllLev0F
      · have hEq : outer.underLevel d parAddr (uNew : UnderFocus 1) = ctx.underLevel d uAddr () := by
          by_cases hd1 : d = 1
          · subst hd1; simp [ctx, NPath.underLevel, NPath.upperLevel, UnderFocus.levelAt]
          · simp [ctx, NPath.underLevel, NPath.upperLevel, show ¬ d ≤ 0 by omega, show ¬ d ≤ 1 by omega, hd1]
        rw [hEq]; exact hdllPosF d (by omega) hd
    have hcreditDrop : underCredit outer (uNew : UnderFocus 1) + 2 = underCredit ctx () := by
      have huCr : (uNew : NTree 0).credit = 0 := rfl
      have hsCr : sib.credit = 1 := by simp [NTree.credit, hsibItems, degreeCredit]
      change outer.credit + (uNew : NTree 0).credit + 2 =
        (degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) +
          0 + (sib.credit + (rCs'.map NTree.credit).sum) + outer.credit) + 0
      rw [huCr, hsCr, hrNil, hrcNil]
      have hd2' : degreeCredit 2 = 1 := rfl
      simp [hd2']; omega
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inr ⟨1, outer, parAddr, uNew, oFinal,
        ⟨rfl, hdPar,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregRoot,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
          by dsimp only [regF]; eval_upd,
          hinv.hnonempty, hitemsNew, hndNew, hinv.hsorted, hkeysNew, houtFinal, hparUnderSt,
          hdllItemsF, hdllNew⟩, hcreditDrop⟩⟩
  · obtain ⟨r0, rIts2, hrIts⟩ := List.exists_cons_of_ne_nil hrNil
    have hrcNe : rCs' ≠ [] := by intro h; rw [hrIts, h] at hlenR; simp at hlenR
    obtain ⟨rc0, rCs2, hrCs⟩ := List.exists_cons_of_ne_nil hrcNe
    have h16Ne : reg3 reg16 ≠ reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hregNull, hrIts]; simp [optPtr]
    let regF := Function.update reg3 reg4 .nil
    have hstEnd : (Step.ifEq reg16 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_false h16Ne
      simp [Step.exec, Store.put, regF]
    let parNew : NTree 1 := ⟨parAddr, r0 :: rIts2, uNew :: rc0 :: rCs2,
      by simp, by rw [hrIts] at hhi; simp at hhi ⊢; omega,
      by rw [hrIts, hrCs] at hlenR; simp at hlenR ⊢; omega⟩
    let newTree : NTree H := outer.plug parNew
    have hinOrd : newTree.inOrder = items := by
      rw [← hinv.hitems, outer.plug_inOrder parNew]
      have hparIn : parNew.inOrder = [sep, s0] ++ interleaveSuffix (r0 :: rIts2) ((rc0 :: rCs2).map NTree.inOrder) := by
        change interleave (uNew.inOrder :: (rc0 :: rCs2).map NTree.inOrder) (r0 :: rIts2) = _
        have := interleave_split [] [] uNew.inOrder (r0 :: rIts2) ((rc0 :: rCs2).map NTree.inOrder)
          rfl (by rw [hrIts, hrCs] at hlenR; simp at hlenR ⊢; omega)
        simpa [interleavePrefix, uNew, NTree.inOrder] using this
      rw [hparIn]
      simp [NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        interleavePrefix, interleaveSuffix, NTree.inOrder, hsibItems, hrIts, hrCs, List.append_assoc]
    have hlevEq0 : newTree.levelAt 0 = pre0 ++ suf0 := by
      rw [outer.plug_levelAt_le parNew (by omega)]
      have hparLv : parNew.levelAt 0 = [uAddr] ++ (rc0 :: rCs2).flatMap (NTree.levelAt 0) := by
        change (uNew :: rc0 :: rCs2).flatMap (NTree.levelAt 0) = _
        simp only [List.flatMap_cons]; rfl
      rw [hparLv, ← hrCs]
      simp [pre0, suf0, List.append_assoc]
    have hlevEqPos : ∀ d, 1 ≤ d → d ≤ H → newTree.levelAt d = ctx.underLevel d uAddr () := by
      intro d hd1 _
      by_cases heq : d = 1
      · subst heq
        rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
        simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
      · rw [outer.plug_levelAt_gt parNew (by omega)]
        simp [ctx, NPath.underLevel, NPath.upperLevel, heq, show ¬ d ≤ 0 by omega]
    have hpermNew : (ctx.underAllAddrs uAddr ()).Perm (sib.addr :: newTree.allAddrs) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_plug_perm parNew
      refine (List.Perm.trans ?_ (hp2.symm.cons sib.addr))
      have hparP := NTree.allAddrs_branch_perm parNew
      have huP : uNew.allAddrs.Perm [uAddr, sep.addr, s0.addr] := by
        simpa [uNew] using NTree.allAddrs_leaf_perm uNew
      rw [hrIts, hrCs]
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hpx := List.perm_iff_count.mp hparP x
      have hux := List.perm_iff_count.mp huP x
      simp only [parNew, List.map_cons, List.flatMap_cons, List.count_append, List.count_cons, List.count_nil] at hsx hpx hux ⊢
      omega
    have hndNew : newTree.allAddrs.Nodup :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have hsibNotNew : sib.addr ∉ newTree.allAddrs :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = newTree.allAddrs.toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x
      simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => hsibNotNew (e ▸ hx), .inr hx⟩⟩
    have hcreditLe : newTree.credit ≤ underCredit ctx () + 2 := by
      rw [outer.plug_credit parNew]
      have hparCr : degreeCredit ((r0 :: rIts2).length + 1) ≤ 2 := degreeCredit_le_two _
      have huCr : uNew.credit = 0 := rfl
      change outer.credit + (degreeCredit ((r0 :: rIts2).length + 1) +
        (uNew.credit + (rc0.credit + (rCs2.map NTree.credit).sum))) ≤
        (degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) +
          0 + (sib.credit + (rCs'.map NTree.credit).sum) + outer.credit) + 0 + 2
      rw [huCr, hrCs]
      simp only [List.map_cons, List.sum_cons]
      omega
    have hnodesNew : newTree.NodesStored oFinal newTree.rootAddr := by
      rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
      refine ⟨houtFinal, ?_⟩
      have hrLen2 : rIts2.length ≤ 1 := by rw [hrIts] at hhi; simp at hhi; omega
      have hrcLen2 : rCs2.length ≤ 1 := by rw [hrIts, hrCs] at hlenR; simp at hlenR; omega
      refine ⟨⟨rPar', Finmap.lookup_insert _, (hpPar'.trans hpPar).trans rfl,
        by rw [hc0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg10,
        by rw [hc1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg12, hrCs]; rfl,
        by rw [hc2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg13, hrCs]; rfl,
        by rw [hc3Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull]
           cases rCs2 with | nil => rfl | cons _ sr => cases sr with | nil => rfl | cons _ _ => simp at hrcLen2,
        by rw [hi0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hrIts],
        by rw [hi1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg17, hrIts],
        by rw [hi2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull]
           cases rIts2 with | nil => rfl | cons _ sr => cases sr with | nil => rfl | cons _ _ => simp at hrLen2⟩, ?_, ?_⟩
      · intro it hit
        have hitMem : it.addr ∈ rIts'.map Item.addr := List.mem_map.mpr ⟨it, hrIts ▸ hit, rfl⟩
        exact (hitsPar it (by rw [List.nil_append, hrIts]; exact List.mem_cons_of_mem _ hit)).congr (hagFinal it.addr
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · intro ch hch
        rcases List.mem_cons.mp hch with hEq | hch1
        · subst ch; exact huNewSt
        · have hchR : ch ∈ rCs' := hrCs ▸ hch1
          exact (hrchPar ch (by simp [hchR])).congr (fun a ha =>
            have haMem : a ∈ rCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hchR, ha⟩
            hagFinal a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (newTree.levelAt d) := by
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0; rw [hlevEq0]; exact hdllPar' _ hdllLev0F
      · rw [hlevEqPos d (by omega) hd]; exact hdllPosF d (by omega) hd
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inl ⟨newTree.rootAddr, newTree.credit, oFinal, rfl, hdPar,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; rw [hregRoot, outer.plug_rootAddr parNew]; rfl,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
        by dsimp only [regF]; eval_upd,
        ⟨H, newTree, rfl, hinOrd, hndNew, hinv.hsorted, hkeysNew, hnodesNew, hinOrd ▸ hdllItemsF, hdllNew, rfl⟩,
        hcreditLe⟩⟩

theorem fuseRightStep_exec_succ {k H parAddr uAddr : ℕ}
    {sep : Item} {rIts' : List Item} {sib : NTree (k + 1)} {rCs' : List (NTree (k + 1))}
    {hlenR : (sib :: rCs').length = (sep :: rIts').length}
    {hlo : 1 ≤ ([] : List Item).length + (sep :: rIts').length}
    {hhi : ([] : List Item).length + (sep :: rIts').length ≤ 3}
    {outer : NPath (k + 2) H} {c : NTree k}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {s0 : Item}
    (hinv : UnderInv (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer)
      uAddr c items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = [s0])
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg10 : reg reg10 = .ptr uAddr)
    (hreg11 : reg reg11 = .ptr sib.addr)
    (hreg12 : reg reg12 = optPtr (rCs'[0]?.map NTree.rootAddr))
    (hreg13 : reg reg13 = optPtr (rCs'[1]?.map NTree.rootAddr))
    (hreg15 : reg reg15 = .ptr sep.addr)
    (hreg16 : reg reg16 = optPtr (rIts'[0]?.map Item.addr))
    (hreg17 : reg reg17 = optPtr (rIts'[1]?.map Item.addr))
    (hreg18 : reg reg18 = .ptr s0.addr) :
    ∃ t, fuseRightStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer) c)
        t frame := by
  let ctx : NPath (k + 1) H := NPath.up parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer
  have hscLen : sib.children.length = 2 := by have := sib.hlen; rw [hsibItems] at this; simp at this; exact this
  obtain ⟨sc0, sc1, hscEq⟩ := List.length_eq_two.mp hscLen
  have hctxPerm : (ctx.underAllAddrs uAddr c).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)) := by
    refine (ctx.ctxAddrs_under_perm uAddr c).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr [] (sep :: rIts') [] (sib :: rCs') rfl hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_nil, List.flatMap_nil, List.map_cons, List.flatMap_cons, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
      sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)).Nodup :=
    (hctxPerm.nodup_iff).mp hinv.hnodup
  have hsibPerm : sib.allAddrs.Perm (sib.addr :: s0.addr :: (sc0.allAddrs ++ sc1.allAddrs)) := by
    refine (NTree.allAddrs_branch_perm sib).trans ?_
    simp only [hsibItems, hscEq, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hsc0In : sc0.rootAddr ∈ sc0.allAddrs :=
    List.mem_append_right _ ((sc0.mem_allNodeAddrs_iff sc0.rootAddr).mpr ⟨k, le_rfl, by simp [NTree.levelAt_self]⟩)
  have hsc1In : sc1.rootAddr ∈ sc1.allAddrs :=
    List.mem_append_right _ ((sc1.mem_allNodeAddrs_iff sc1.rootAddr).mpr ⟨k, le_rfl, by simp [NTree.levelAt_self]⟩)
  have hndFlat : ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] ++
      (outer.ctxAddrs ++ rIts'.map Item.addr ++ rCs'.flatMap NTree.allAddrs ++
        c.allAddrs ++ sc0.allAddrs ++ sc1.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ rIts'.map Item.addr ++
        sib.allAddrs ++ rCs'.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)).Perm
        ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] ++
          (outer.ctxAddrs ++ rIts'.map Item.addr ++ rCs'.flatMap NTree.allAddrs ++
            c.allAddrs ++ sc0.allAddrs ++ sc1.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 : ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] : List ℕ).Nodup := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have huNeSep : uAddr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have huNeS0 : uAddr ≠ s0.addr := fun e => h5.1 (by simp [e])
  have huNeSib : uAddr ≠ sib.addr := fun e => h5.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h5.1 (by simp [e])
  have hsepNeS0 : sep.addr ≠ s0.addr := fun e => h4.1 (by simp [e])
  have hsepNeSib : sep.addr ≠ sib.addr := fun e => h4.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h4.1 (by simp [e])
  have hs0NeSib : s0.addr ≠ sib.addr := fun e => h3.1 (by simp [e])
  have hs0NePar : s0.addr ≠ parAddr := fun e => h3.1 (by simp [e])
  have hsibNePar : sib.addr ≠ parAddr := fun e => h2.1 (by simp [e])
  have hndRest := (List.nodup_append.mp hndFlat).2.1
  have hndSc1 : sc1.allAddrs.Nodup := (List.nodup_append.mp hndRest).2.1
  have hndPre1 := (List.nodup_append.mp hndRest).1
  have hndSc0 : sc0.allAddrs.Nodup := (List.nodup_append.mp hndPre1).2.1
  have hsc0NeSc1 : sc0.rootAddr ≠ sc1.rootAddr :=
    (List.nodup_append.mp hndRest).2.2 sc0.rootAddr (by simp [hsc0In]) sc1.rootAddr hsc1In
  have hsc0Ne5 : ∀ x ∈ ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] : List ℕ), x ≠ sc0.rootAddr :=
    fun x hx => nodup_ne_of_mem_lr hndFlat hx (by simp [hsc0In])
  have hsc1Ne5 : ∀ x ∈ ([uAddr, sep.addr, s0.addr, sib.addr, parAddr] : List ℕ), x ≠ sc1.rootAddr :=
    fun x hx => nodup_ne_of_mem_lr hndFlat hx (by simp [hsc1In])
  have hnotSc01 : ∀ {a : ℕ},
      a ∈ outer.ctxAddrs ∨ a ∈ rIts'.map Item.addr ∨ a ∈ rCs'.flatMap NTree.allAddrs ∨ a ∈ c.allAddrs →
      a ≠ sc0.rootAddr ∧ a ≠ sc1.rootAddr := by
    intro a ha
    have haPre : a ∈ outer.ctxAddrs ++ rIts'.map Item.addr ++ rCs'.flatMap NTree.allAddrs ++ c.allAddrs := by
      rcases ha with hm | hm | hm | hm <;> simp [hm]
    exact ⟨(List.nodup_append.mp hndPre1).2.2 a haPre sc0.rootAddr hsc0In,
      (List.nodup_append.mp hndRest).2.2 a (List.mem_append_left _ haPre) sc1.rootAddr hsc1In⟩
  obtain ⟨⟨rPar, hlPar, hpPar, _⟩, hitsPar, _, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hrchPar sib (by simp)
  obtain ⟨⟨rU, hlU, hpU, hc0U, _, _, hc3U, _, _, hi2U⟩, hcSt⟩ := hinv.huNodes
  obtain ⟨⟨rSib, hlSib, _, hc0Sib, hc1Sib, _⟩, hitsSib, hchSib⟩ := hsibSt
  have hs0St : ItemStored owned sib.addr s0 := hitsSib s0 (by rw [hsibItems]; simp)
  have ⟨rS0, hlS0, _, _⟩ := hs0St
  have hsc0St : sc0.NodesStored owned sib.addr := hchSib sc0 (by rw [hscEq]; simp)
  have hsc1St : sc1.NodesStored owned sib.addr := hchSib sc1 (by rw [hscEq]; simp)
  obtain ⟨rSc0, hlSc0⟩ : ∃ r, owned.lookup sc0.rootAddr = some r := by
    cases k with | zero => obtain ⟨⟨r, hl, _⟩, _⟩ := hsc0St; exact ⟨r, hl⟩ | succ _ => obtain ⟨⟨r, hl, _⟩, _, _⟩ := hsc0St; exact ⟨r, hl⟩
  obtain ⟨rSc1, hlSc1⟩ : ∃ r, owned.lookup sc1.rootAddr = some r := by
    cases k with | zero => obtain ⟨⟨r, hl, _⟩, _⟩ := hsc1St; exact ⟨r, hl⟩ | succ _ => obtain ⟨⟨r, hl, _⟩, _, _⟩ := hsc1St; exact ⟨r, hl⟩
  -- Reads from `sib`
  let reg1 := Function.update reg reg6 (.ptr sc0.rootAddr)
  let reg2 := Function.update reg1 reg7 (.ptr sc1.rootAddr)
  have hstR1 : (Step.read reg11 child0Field reg6).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child0Field reg6 (s := ⟨reg, owned ∪ frame⟩) hreg11 (lookup_union_owned hlSib)
    rw [Store.put, hc0Sib, hscEq] at h; simpa [reg1, optPtr] using h
  have hstR2 : (Step.read reg11 child1Field reg7).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read reg11 child1Field reg7 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd; exact hreg11) (lookup_union_owned hlSib)
    rw [Store.put, hc1Sib, hscEq] at h; simpa [reg2, optPtr] using h
  -- 4 writes to `u`
  let rU1 := Function.update rU child1Field (.ptr sc0.rootAddr)
  let rU2 := Function.update rU1 child2Field (.ptr sc1.rootAddr)
  let rU3 := Function.update rU2 item0Field (.ptr sep.addr)
  let rU4 := Function.update rU3 item1Field (.ptr s0.addr)
  let o1 := owned.insert uAddr rU1
  let o2 := owned.insert uAddr rU2
  let o3 := owned.insert uAddr rU3
  let o4 := owned.insert uAddr rU4
  have huNotF : uAddr ∉ frame := fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hinv.hdisj huNotF
  have hstW1 : (Step.write reg4 child1Field reg6).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, o1 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := child1Field) (v := reg6) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) hlU hinv.hdisj
    have hv : reg2 reg6 = .ptr sc0.rootAddr := by dsimp only [reg2, reg1]; eval_upd
    rw [hv] at h; exact h
  have hstW2 : (Step.write reg4 child2Field reg7).exec ⟨reg2, o1 ∪ frame⟩ = some ⟨reg2, o2 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := child2Field) (v := reg7) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd1
    have hv : reg2 reg7 = .ptr sc1.rootAddr := by dsimp only [reg2]; eval_upd
    rw [hv, rows_insert_same] at h; exact h
  have hstW3 : (Step.write reg4 item0Field reg15).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg2, o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := item0Field) (v := reg15) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd2
    have hv : reg2 reg15 = .ptr sep.addr := by dsimp only [reg2, reg1]; eval_upd; exact hreg15
    rw [hv, rows_insert_same] at h; exact h
  have hstW4 : (Step.write reg4 item1Field reg18).exec ⟨reg2, o3 ∪ frame⟩ = some ⟨reg2, o4 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg4) (f := item1Field) (v := reg18) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4) (Finmap.lookup_insert _) hd3
    have hv : reg2 reg18 = .ptr s0.addr := by dsimp only [reg2, reg1]; eval_upd; exact hreg18
    rw [hv, rows_insert_same] at h; exact h
  -- Reparent `sep`, `s0`, `sc0`, `sc1` to `u`
  have hlSep4 : o4.lookup sep.addr = some rSep := by rw [Finmap.lookup_insert_of_ne _ huNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr uAddr)
  let o5 := o4.insert sep.addr rSep'
  have hd5 : o5.Disjoint frame := rows_disjoint_insert_left hd4 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstW5 : (Step.write reg15 parentField reg4).exec ⟨reg2, o4 ∪ frame⟩ = some ⟨reg2, o5 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg15) (f := parentField) (v := reg4) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg15) hlSep4 hd4
    have hv : reg2 reg4 = .ptr uAddr := by dsimp only [reg2, reg1]; eval_upd; exact hreg4
    rw [hv] at h; exact h
  have hlS05 : o5.lookup s0.addr = some rS0 := by
    rw [Finmap.lookup_insert_of_ne _ hsepNeS0.symm, Finmap.lookup_insert_of_ne _ huNeS0.symm]; exact hlS0
  let rS0' := Function.update rS0 parentField (.ptr uAddr)
  let o6 := o5.insert s0.addr rS0'
  have hd6 : o6.Disjoint frame := rows_disjoint_insert_left hd5 (fun hf => hinv.hdisj s0.addr (Finmap.mem_of_lookup_eq_some hlS0) hf)
  have hstW6 : (Step.write reg18 parentField reg4).exec ⟨reg2, o5 ∪ frame⟩ = some ⟨reg2, o6 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg18) (f := parentField) (v := reg4) (reg := reg2)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg18) hlS05 hd5
    have hv : reg2 reg4 = .ptr uAddr := by dsimp only [reg2, reg1]; eval_upd; exact hreg4
    rw [hv] at h; exact h
  have hlSc06 : o6.lookup sc0.rootAddr = some rSc0 := by
    rw [Finmap.lookup_insert_of_ne _ (hsc0Ne5 s0.addr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hsc0Ne5 sep.addr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hsc0Ne5 uAddr (by simp)).symm]; exact hlSc0
  let rSc0' := Function.update rSc0 parentField (.ptr uAddr)
  let o7 := o6.insert sc0.rootAddr rSc0'
  have hd7 : o7.Disjoint frame := rows_disjoint_insert_left hd6 (fun hf => hinv.hdisj sc0.rootAddr (Finmap.mem_of_lookup_eq_some hlSc0) hf)
  have hlSc17 : o7.lookup sc1.rootAddr = some rSc1 := by
    rw [Finmap.lookup_insert_of_ne _ hsc0NeSc1.symm,
      Finmap.lookup_insert_of_ne _ (hsc1Ne5 s0.addr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hsc1Ne5 sep.addr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hsc1Ne5 uAddr (by simp)).symm]; exact hlSc1
  let rSc1' := Function.update rSc1 parentField (.ptr uAddr)
  let o8 := o7.insert sc1.rootAddr rSc1'
  have hd8 : o8.Disjoint frame := rows_disjoint_insert_left hd7 (fun hf => hinv.hdisj sc1.rootAddr (Finmap.mem_of_lookup_eq_some hlSc1) hf)
  have hstIf : (Step.ifEq reg6 rNull .skip (Step.seqList [.write reg6 parentField reg4, .write reg7 parentField reg4])).exec
      ⟨reg2, o6 ∪ frame⟩ = some ⟨reg2, o8 ∪ frame⟩ := by
    apply Step.exec_ifEq_false (by
      change reg2 reg6 ≠ reg2 rNull
      have h6 : reg2 reg6 = .ptr sc0.rootAddr := by dsimp only [reg2, reg1]; eval_upd
      have hN : reg2 rNull = .nil := by dsimp only [reg2, reg1]; eval_upd; exact hregNull
      rw [h6, hN]; simp)
    refine Step.exec_seq (u := ⟨reg2, o7 ∪ frame⟩) ?_ ?_
    · have h := exec_write_owned (b := reg6) (f := parentField) (v := reg4) (reg := reg2)
        (by dsimp only [reg2, reg1]; eval_upd) hlSc06 hd6
      have hv : reg2 reg4 = .ptr uAddr := by dsimp only [reg2, reg1]; eval_upd; exact hreg4
      rw [hv] at h; exact h
    · have h := exec_write_owned (b := reg7) (f := parentField) (v := reg4) (reg := reg2)
        (by dsimp only [reg2]; eval_upd) hlSc17 hd7
      have hv : reg2 reg4 = .ptr uAddr := by dsimp only [reg2, reg1]; eval_upd; exact hreg4
      rw [hv] at h; exact h
  have hdll8 : ∀ L, DLLAt owned L → DLLAt o8 L := fun L hL => by
    have h1 : DLLAt o1 L := hL.congr_insert_struct hlU (by decide)
    have h2 : DLLAt o2 L := by
      have h := h1.congr_insert_struct (a := uAddr) (f := child2Field) (w := .ptr sc1.rootAddr) (Finmap.lookup_insert _) (by decide)
      rw [rows_insert_same] at h; exact h
    have h3 : DLLAt o3 L := by
      have h := h2.congr_insert_struct (a := uAddr) (f := item0Field) (w := .ptr sep.addr) (Finmap.lookup_insert _) (by decide)
      rw [rows_insert_same] at h; exact h
    have h4 : DLLAt o4 L := by
      have h := h3.congr_insert_struct (a := uAddr) (f := item1Field) (w := .ptr s0.addr) (Finmap.lookup_insert _) (by decide)
      rw [rows_insert_same] at h; exact h
    have h5 : DLLAt o5 L := h4.congr_insert_struct hlSep4 (by decide)
    have h6 : DLLAt o6 L := h5.congr_insert_struct hlS05 (by decide)
    have h7 : DLLAt o7 L := h6.congr_insert_struct hlSc06 (by decide)
    exact h7.congr_insert_struct hlSc17 (by decide)
  -- Unlink and `.free` `sib` from level `k + 1`!
  let preK := outer.leftLevel (k + 1) ++ [uAddr]
  let sufK := rCs'.flatMap (NTree.levelAt (k + 1)) ++ outer.rightLevel (k + 1)
  have hHge : k + 2 ≤ H := outer.height_le
  have hlevKEq : ctx.underLevel (k + 1) uAddr c = preK ++ [sib.addr] ++ sufK := by
    simp [ctx, preK, sufK, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt,
      NTree.levelAt_self, NTree.rootAddr, List.flatMap_cons, List.append_assoc]
  have hndLevK : (preK ++ [sib.addr] ++ sufK).Nodup := by
    rw [← hlevKEq]
    have h1 := (List.nodup_append.mp hinv.hnodup).2.1
    exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩)
  have hdllLevK_8 : DLLAt o8 (preK ++ [sib.addr] ++ sufK) :=
    hlevKEq ▸ hdll8 _ (hinv.hdllN (k + 1) (by omega))
  obtain ⟨oFree, hstFree, hdFree, hkFree, hdllLevKF, hagFree, hlkFree⟩ :=
    dllUnlinkFreeStep_exec (rD := reg11) (rP := reg19) (rN := reg20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨reg2, o8 ∪ frame⟩ o8 frame preK sufK sib.addr rfl hd8
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg11)
      (by dsimp only [reg2, reg1]; eval_upd; exact hregNull)
      hdllLevK_8 hndLevK
  let reg3 := Function.update (Function.update reg2 reg19
    (optPtr (if preK = [] then some sib.addr else preK.getLast?))) reg20 (optPtr sufK.head?)
  have hdisjLv := underAllAddrs_disjoint_levels hinv.hnodup
  have hparInLK2 : parAddr ∈ ctx.underLevel (k + 2) uAddr c := by
    simp [ctx, NPath.underLevel, NPath.upperLevel]
  have hparNotLK : parAddr ∉ preK ++ [sib.addr] ++ sufK :=
    hlevKEq ▸ hdisjLv.2 (k + 2) hHge (k + 1) (by omega) (by omega) parAddr hparInLK2
  have hlPar8 : o8.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ (hsc1Ne5 parAddr (by simp)),
      Finmap.lookup_insert_of_ne _ (hsc0Ne5 parAddr (by simp)),
      Finmap.lookup_insert_of_ne _ hs0NePar.symm, Finmap.lookup_insert_of_ne _ hsepNePar.symm,
      Finmap.lookup_insert_of_ne _ huNePar.symm]; exact hlPar
  have hlParFree : oFree.lookup parAddr = some rPar := by
    rw [hlkFree parAddr hsibNePar.symm
      (fun p ps hp => fun eq => hparNotLK (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => hparNotLK (by rw [eq, hx]; simp))]
    exact hlPar8
  have hr3Par : reg3 reg5 = .ptr parAddr := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg5
  obtain ⟨rPar', hstPar, hdPar, hkPar, _, _, hpPar', hc0Par', hc1Par', hc2Par', hc3Par', hi0Par', hi1Par', hi2Par', hdllPar', hagPar'⟩ :=
    writeNodeFieldsStep_exec reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull hr3Par hlParFree hdFree
  let oFinal := oFree.insert parAddr rPar'
  have hdllItemsF : DLLAt oFinal (items.map Item.addr) := by
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll8 _ hinv.hdllI) (fun a ha => ?_)
    have haNotK : a ∉ preK ++ [sib.addr] ++ sufK :=
      hlevKEq ▸ hdisjLv.1 a (hinv.hitems.symm ▸ ha) (k + 1) (by omega)
    exact hlkFree a (fun eq => haNotK (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNotK (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNotK (by rw [eq, hx]; simp))
  have hdllNeKF : ∀ d, d ≤ H → d ≠ k + 1 → DLLAt oFinal (ctx.underLevel d uAddr c) := by
    intro d hdH hne
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll8 _ (hinv.hdllN d hdH)) (fun a ha => ?_)
    have haNotK : a ∉ preK ++ [sib.addr] ++ sufK :=
      hlevKEq ▸ hdisjLv.2 d hdH (k + 1) (by omega) hne a ha
    exact hlkFree a (fun eq => haNotK (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNotK (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNotK (by rw [eq, hx]; simp))
  have hkeysFinal : oFinal.keys = owned.keys.erase sib.addr := by
    rw [hkPar, hkFree, keys_insert_of_lookup hlSc17, keys_insert_of_lookup hlSc06,
      keys_insert_of_lookup hlS05, keys_insert_of_lookup hlSep4, keys_insert_of_lookup hlU]
  have hagFinal : ∀ a, a ≠ uAddr → a ≠ sep.addr → a ≠ s0.addr → a ≠ sc0.rootAddr → a ≠ sc1.rootAddr →
      a ≠ sib.addr → a ≠ parAddr → AgreeStruct owned oFinal a := fun a hau hasep has0 hasc0 hasc1 hasib hapar =>
    agreeStruct_trans (agreeStruct_insert_ne hau)
      (agreeStruct_trans (agreeStruct_insert_ne hasep)
        (agreeStruct_trans (agreeStruct_insert_ne has0)
          (agreeStruct_trans (agreeStruct_insert_ne hasc0)
            (agreeStruct_trans (agreeStruct_insert_ne hasc1)
              (agreeStruct_trans (hagFree a hasib) (hagPar' a hapar))))))
  let uNew : NTree (k + 1) := ⟨uAddr, [sep, s0], [c, sc0, sc1], by simp, by simp, by simp⟩
  have huNewSt : uNew.NodesStored oFinal parAddr := by
    have huAg : AgreeStruct o8 oFinal uAddr := agreeStruct_trans (hagFree uAddr huNeSib) (hagPar' uAddr huNePar)
    have hlU8 : o8.lookup uAddr = some rU4 := by
      rw [Finmap.lookup_insert_of_ne _ (hsc1Ne5 uAddr (by simp)),
        Finmap.lookup_insert_of_ne _ (hsc0Ne5 uAddr (by simp)),
        Finmap.lookup_insert_of_ne _ huNeS0, Finmap.lookup_insert_of_ne _ huNeSep]; exact Finmap.lookup_insert _
    obtain ⟨rUF, hlUF, hfUF⟩ := huAg rU4 hlU8
    refine ⟨⟨rUF, hlUF,
      (hfUF parentField (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hpU),
      (hfUF child0Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hc0U),
      (hfUF child1Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; rfl),
      (hfUF child2Field (by decide)).trans (by dsimp only [rU4, rU3, rU2]; eval_upd; rfl),
      (hfUF child3Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hc3U),
      (hfUF item0Field (by decide)).trans (by dsimp only [rU4, rU3]; eval_upd; rfl),
      (hfUF item1Field (by decide)).trans (by dsimp only [rU4]; eval_upd; rfl),
      (hfUF item2Field (by decide)).trans (by dsimp only [rU4, rU3, rU2, rU1]; eval_upd; exact hi2U)⟩, ?_, ?_⟩
    · intro it hit
      rcases List.mem_cons.mp hit with hEq | hit1
      · subst it
        have hsepSt4 : ItemStored o4 parAddr sep := hsepSt.congr (agreeStruct_insert_ne huNeSep.symm)
        exact (hsepSt4.reparent hlSep4).congr
          (agreeStruct_trans (agreeStruct_insert_ne hsepNeS0)
            (agreeStruct_trans (agreeStruct_insert_ne (hsc0Ne5 sep.addr (by simp)))
              (agreeStruct_trans (agreeStruct_insert_ne (hsc1Ne5 sep.addr (by simp)))
                (agreeStruct_trans (hagFree sep.addr hsepNeSib) (hagPar' sep.addr hsepNePar)))))
      · have hEq : it = s0 := by simpa using hit1
        subst it
        have hs0St5 : ItemStored o5 sib.addr s0 := hs0St.congr
          (agreeStruct_trans (agreeStruct_insert_ne huNeS0.symm) (agreeStruct_insert_ne hsepNeS0.symm))
        exact (hs0St5.reparent hlS05).congr
          (agreeStruct_trans (agreeStruct_insert_ne (hsc0Ne5 s0.addr (by simp)))
            (agreeStruct_trans (agreeStruct_insert_ne (hsc1Ne5 s0.addr (by simp)))
              (agreeStruct_trans (hagFree s0.addr hs0NeSib) (hagPar' s0.addr hs0NePar))))
    · intro ch hch
      rcases List.mem_cons.mp hch with hEq | hch1
      · subst ch
        exact hcSt.congr (fun a ha =>
          have hns := hnotSc01 (.inr (.inr (.inr ha)))
          hagFinal a
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
            hns.1 hns.2
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
      · rcases List.mem_cons.mp hch1 with hEq | hch2
        · subst ch
          have hsc0St6 : sc0.NodesStored o6 sib.addr := hsc0St.congr (fun a ha =>
            agreeStruct_trans
              (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
              (agreeStruct_trans
                (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)))
          exact (hsc0St6.reparent hndSc0 hlSc06).congr (fun a ha =>
            have haNe1 : a ≠ sc1.rootAddr := (List.nodup_append.mp hndRest).2.2 a (by simp [ha]) sc1.rootAddr hsc1In
            agreeStruct_trans (agreeStruct_insert_ne haNe1)
              (agreeStruct_trans
                (hagFree a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                (hagPar' a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)))
        · have hEq : ch = sc1 := by simpa using hch2
          subst ch
          have hsc1St7 : sc1.NodesStored o7 sib.addr := hsc1St.congr (fun a ha =>
            have haNe0 : a ≠ sc0.rootAddr := ((List.nodup_append.mp hndRest).2.2 sc0.rootAddr (by simp [hsc0In]) a ha).symm
            agreeStruct_trans
              (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
              (agreeStruct_trans
                (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                (agreeStruct_trans
                  (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                  (agreeStruct_insert_ne haNe0))))
          exact (hsc1St7.reparent hndSc1 hlSc17).congr (fun a ha =>
            agreeStruct_trans
              (hagFree a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
              (hagPar' a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm))
  have houtFinal : outer.NodesStored oFinal parAddr := houtSt.congr_ctxAddrs (fun a ha =>
    have hns := hnotSc01 (.inl ha)
    hagFinal a
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      hns.1 hns.2
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
  have hpreSeq : ∀ st u,
      st.exec ⟨reg3, oFinal ∪ frame⟩ = some u →
      (Step.seqList [
        .read reg11 child0Field reg6, .read reg11 child1Field reg7,
        .write reg4 child1Field reg6, .write reg4 child2Field reg7,
        .write reg4 item0Field reg15, .write reg4 item1Field reg18,
        .write reg15 parentField reg4, .write reg18 parentField reg4,
        .ifEq reg6 rNull .skip (Step.seqList [.write reg6 parentField reg4, .write reg7 parentField reg4]),
        dllUnlinkFreeStep reg11 reg19 reg20,
        writeNodeFieldsStep reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull,
        st]).exec ⟨reg, owned ∪ frame⟩ = some u := fun st u hu =>
    Step.exec_seq hstR1 (Step.exec_seq hstR2 (Step.exec_seq hstW1 (Step.exec_seq hstW2
      (Step.exec_seq hstW3 (Step.exec_seq hstW4 (Step.exec_seq hstW5 (Step.exec_seq hstW6
        (Step.exec_seq hstIf (Step.exec_seq hstFree (Step.exec_seq hstPar hu))))))))))
  have huNewIn : uNew.inOrder = c.inOrder ++ [sep] ++ (sib : NTree (k + 1)).inOrder := by
    change interleave [c.inOrder, sc0.inOrder, sc1.inOrder] [sep, s0] =
      c.inOrder ++ [sep] ++ interleave (sib.children.map NTree.inOrder) sib.items
    rw [hsibItems, hscEq]
    simp [interleave, List.append_assoc]
  have huNewPerm : uNew.allAddrs.Perm (uAddr :: sep.addr :: s0.addr :: (c.allAddrs ++ sc0.allAddrs ++ sc1.allAddrs)) := by
    refine (NTree.allAddrs_branch_perm uNew).trans ?_
    simp only [uNew, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  by_cases hrNil : rIts' = []
  · have hrcNil : rCs' = [] := by have := hlenR; rw [hrNil] at this; simpa using this
    have h16Nil : reg3 reg16 = reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hregNull, hrNil]; rfl
    let regF := Function.update reg3 reg4 (.ptr parAddr)
    have hstEnd : (Step.ifEq reg16 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_true h16Nil
      simp only [Step.exec, Store.put, hr3Par]; rfl
    have hitemsNew : outer.underItems (uNew : UnderFocus (k + 2)) = items := by
      rw [← hinv.hitems]
      simp [NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        huNewIn, interleavePrefix, interleaveSuffix, hrNil, hrcNil, List.append_assoc]
    have hpermNew : (ctx.underAllAddrs uAddr c).Perm (sib.addr :: outer.underAllAddrs parAddr (uNew : UnderFocus (k + 2))) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_under_perm parAddr (uNew : UnderFocus (k + 2))
      refine (List.Perm.trans ?_ (hp2.symm.cons sib.addr))
      rw [hrNil, hrcNil]
      simp only [List.map_nil, List.flatMap_nil, UnderFocus.allAddrs]
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hux := List.perm_iff_count.mp huNewPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx hux ⊢; omega
    have hndNew : (outer.underAllAddrs parAddr (uNew : UnderFocus (k + 2))).Nodup :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have hsibNotNew : sib.addr ∉ outer.underAllAddrs parAddr (uNew : UnderFocus (k + 2)) :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = (outer.underAllAddrs parAddr (uNew : UnderFocus (k + 2))).toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x; simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => hsibNotNew (e ▸ hx), .inr hx⟩⟩
    have hparUnderSt : UnderFocus.NodesStored (h := k + 2) oFinal parAddr (outer.parentOf parAddr) uNew := by
      refine ⟨⟨rPar', Finmap.lookup_insert _, hpPar'.trans hpPar,
        by rw [hc0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg10,
        by rw [hc1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg12, hrcNil]; rfl,
        by rw [hc2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg13, hrcNil]; rfl,
        by rw [hc3Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull,
        by rw [hi0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hrNil]; rfl,
        by rw [hi1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg17, hrNil]; rfl,
        by rw [hi2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull⟩, huNewSt⟩
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (outer.underLevel d parAddr (uNew : UnderFocus (k + 2))) := by
      intro d hd
      by_cases hdK : d = k + 1
      · subst hdK
        have hEq : outer.underLevel (k + 1) parAddr (uNew : UnderFocus (k + 2)) = preK ++ sufK := by
          simp [preK, sufK, hrcNil, NPath.underLevel, UnderFocus.levelAt, NTree.levelAt, uNew, List.append_assoc]
        rw [hEq]; exact hdllPar' _ hdllLevKF
      · have hEq : outer.underLevel d parAddr (uNew : UnderFocus (k + 2)) = ctx.underLevel d uAddr c := by
          by_cases hle : d ≤ k + 1
          · have hlt : d ≤ k := by omega
            have huLv : uNew.levelAt d = c.levelAt d ++ sc0.levelAt d ++ sc1.levelAt d := by
              change (if d = k + 1 then _ else [c, sc0, sc1].flatMap (NTree.levelAt d)) = _
              simp [hdK, List.append_assoc]
            have hsLv : sib.levelAt d = sc0.levelAt d ++ sc1.levelAt d := by
              change (if d = k + 1 then _ else sib.children.flatMap (NTree.levelAt d)) = _
              rw [hscEq]; simp [hdK]
            simp only [ctx, NPath.underLevel, hle, show d ≤ k + 2 by omega, ↓reduceIte, UnderFocus.levelAt,
              show d ≠ k + 2 by omega, hdK, huLv, NPath.leftLevel, NPath.rightLevel, hrcNil,
              List.flatMap_nil, List.flatMap_cons, List.append_nil, hsLv, List.append_assoc]
          · by_cases hd2 : d = k + 2
            · subst hd2; simp [ctx, NPath.underLevel, NPath.upperLevel, UnderFocus.levelAt]
            · simp [ctx, NPath.underLevel, NPath.upperLevel, hle, show ¬ d ≤ k + 2 by omega, hd2]
        rw [hEq]; exact hdllNeKF d hd hdK
    have hcreditDrop : underCredit outer (uNew : UnderFocus (k + 2)) + 2 = underCredit ctx c := by
      change outer.credit + (degreeCredit 3 + (c.credit + (sc0.credit + (sc1.credit + 0)))) + 2 =
        (degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) +
          0 + ((degreeCredit (sib.items.length + 1) + (sib.children.map NTree.credit).sum) +
          (rCs'.map NTree.credit).sum) + outer.credit) + c.credit
      rw [hrNil, hrcNil, hsibItems, hscEq]
      have hd3' : degreeCredit 3 = 0 := rfl
      have hd2' : degreeCredit 2 = 1 := rfl
      simp [hd3', hd2']; omega
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inr ⟨k + 2, outer, parAddr, uNew, oFinal,
        ⟨rfl, hdPar,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregRoot,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
          by dsimp only [regF]; eval_upd,
          hinv.hnonempty, hitemsNew, hndNew, hinv.hsorted, hkeysNew, houtFinal, hparUnderSt,
          hdllItemsF, hdllNew⟩, hcreditDrop⟩⟩
  · obtain ⟨r0, rIts2, hrIts⟩ := List.exists_cons_of_ne_nil hrNil
    have hrcNe : rCs' ≠ [] := by intro h; rw [hrIts, h] at hlenR; simp at hlenR
    obtain ⟨rc0, rCs2, hrCs⟩ := List.exists_cons_of_ne_nil hrcNe
    have h16Ne : reg3 reg16 ≠ reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hregNull, hrIts]; simp [optPtr]
    let regF := Function.update reg3 reg4 .nil
    have hstEnd : (Step.ifEq reg16 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_false h16Ne
      simp [Step.exec, Store.put, regF]
    let parNew : NTree (k + 2) := ⟨parAddr, r0 :: rIts2, uNew :: rc0 :: rCs2,
      by simp, by rw [hrIts] at hhi; simp at hhi ⊢; omega,
      by rw [hrIts, hrCs] at hlenR; simp at hlenR ⊢; omega⟩
    let newTree : NTree H := outer.plug parNew
    have hinOrd : newTree.inOrder = items := by
      rw [← hinv.hitems, outer.plug_inOrder parNew]
      have hparIn : parNew.inOrder = uNew.inOrder ++ interleaveSuffix (r0 :: rIts2) ((rc0 :: rCs2).map NTree.inOrder) := by
        change interleave (uNew.inOrder :: (rc0 :: rCs2).map NTree.inOrder) (r0 :: rIts2) = _
        have := interleave_split [] [] uNew.inOrder (r0 :: rIts2) ((rc0 :: rCs2).map NTree.inOrder)
          rfl (by rw [hrIts, hrCs] at hlenR; simp at hlenR ⊢; omega)
        simpa [interleavePrefix] using this
      rw [hparIn, huNewIn]
      simp [NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        interleavePrefix, interleaveSuffix, hrIts, hrCs, List.append_assoc]
    have hlevEqK : newTree.levelAt (k + 1) = preK ++ sufK := by
      rw [outer.plug_levelAt_le parNew (by omega)]
      have hparLv : parNew.levelAt (k + 1) = [uAddr] ++ (rc0 :: rCs2).flatMap (NTree.levelAt (k + 1)) := by
        change (if k + 1 = k + 2 then _ else (uNew :: rc0 :: rCs2).flatMap (NTree.levelAt (k + 1))) = _
        simp only [show k + 1 ≠ k + 2 by omega, ↓reduceIte, List.flatMap_cons, NTree.levelAt_self]; rfl
      rw [hparLv, ← hrCs]
      simp [preK, sufK, List.append_assoc]
    have hlevEqNeK : ∀ d, d ≤ H → d ≠ k + 1 → newTree.levelAt d = ctx.underLevel d uAddr c := by
      intro d _ hne
      by_cases hle : d ≤ k + 1
      · rw [outer.plug_levelAt_le parNew (by omega)]
        have hparLv : parNew.levelAt d = c.levelAt d ++ sc0.levelAt d ++ sc1.levelAt d ++ (rc0 :: rCs2).flatMap (NTree.levelAt d) := by
          change (if d = k + 2 then _ else (uNew :: rc0 :: rCs2).flatMap (NTree.levelAt d)) = _
          simp only [show d ≠ k + 2 by omega, ↓reduceIte, List.flatMap_cons]
          have huLv : uNew.levelAt d = c.levelAt d ++ sc0.levelAt d ++ sc1.levelAt d := by
            change (if d = k + 1 then _ else [c, sc0, sc1].flatMap (NTree.levelAt d)) = _
            simp [hne, List.append_assoc]
          rw [huLv]
        have hsLv : sib.levelAt d = sc0.levelAt d ++ sc1.levelAt d := by
          change (if d = k + 1 then _ else sib.children.flatMap (NTree.levelAt d)) = _
          rw [hscEq]; simp [hne]
        rw [hparLv, ← hrCs]
        simp only [ctx, NPath.underLevel, hle, ↓reduceIte, NPath.leftLevel, NPath.rightLevel,
          UnderFocus.levelAt, hne, List.flatMap_nil, List.append_nil, List.flatMap_cons, hsLv, List.append_assoc]
      · by_cases hd2 : d = k + 2
        · subst hd2
          rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
          simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
        · rw [outer.plug_levelAt_gt parNew (by omega)]
          simp [ctx, NPath.underLevel, NPath.upperLevel, hle, hd2]
    have hpermNew : (ctx.underAllAddrs uAddr c).Perm (sib.addr :: newTree.allAddrs) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_plug_perm parNew
      refine (List.Perm.trans ?_ (hp2.symm.cons sib.addr))
      have hparP := NTree.allAddrs_branch_perm parNew
      rw [hrIts, hrCs]
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hpx := List.perm_iff_count.mp hparP x
      have hux := List.perm_iff_count.mp huNewPerm x
      simp only [parNew, List.map_cons, List.flatMap_cons, List.count_append, List.count_cons, List.count_nil] at hsx hpx hux ⊢
      omega
    have hndNew : newTree.allAddrs.Nodup :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have hsibNotNew : sib.addr ∉ newTree.allAddrs :=
      (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = newTree.allAddrs.toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x; simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => hsibNotNew (e ▸ hx), .inr hx⟩⟩
    have hcreditLe : newTree.credit ≤ underCredit ctx c + 2 := by
      rw [outer.plug_credit parNew]
      have hparCr : degreeCredit ((r0 :: rIts2).length + 1) ≤ 2 := degreeCredit_le_two _
      change outer.credit + (degreeCredit ((r0 :: rIts2).length + 1) +
        ((degreeCredit 3 + (c.credit + (sc0.credit + (sc1.credit + 0)))) +
        (rc0.credit + (rCs2.map NTree.credit).sum))) ≤
        (degreeCredit (([] : List Item).length + (sep :: rIts').length + 1) +
          0 + ((degreeCredit (sib.items.length + 1) + (sib.children.map NTree.credit).sum) +
          (rCs'.map NTree.credit).sum) + outer.credit) + c.credit + 2
      rw [hrCs, hscEq]
      have hd3' : degreeCredit 3 = 0 := rfl
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, hd3']
      omega
    have hnodesNew : newTree.NodesStored oFinal newTree.rootAddr := by
      rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
      refine ⟨houtFinal, ?_⟩
      have hrLen2 : rIts2.length ≤ 1 := by rw [hrIts] at hhi; simp at hhi; omega
      have hrcLen2 : rCs2.length ≤ 1 := by rw [hrIts, hrCs] at hlenR; simp at hlenR; omega
      refine ⟨⟨rPar', Finmap.lookup_insert _, (hpPar'.trans hpPar).trans rfl,
        by rw [hc0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg10,
        by rw [hc1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg12, hrCs]; rfl,
        by rw [hc2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg13, hrCs]; rfl,
        by rw [hc3Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull]
           cases rCs2 with | nil => rfl | cons _ sr => cases sr with | nil => rfl | cons _ _ => simp at hrcLen2,
        by rw [hi0Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg16, hrIts],
        by rw [hi1Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hreg17, hrIts],
        by rw [hi2Par']; dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull]
           cases rIts2 with | nil => rfl | cons _ sr => cases sr with | nil => rfl | cons _ _ => simp at hrLen2⟩, ?_, ?_⟩
      · intro it hit
        have hitMem : it.addr ∈ rIts'.map Item.addr := List.mem_map.mpr ⟨it, hrIts ▸ hit, rfl⟩
        have hns := hnotSc01 (.inr (.inl hitMem))
        exact (hitsPar it (by rw [List.nil_append, hrIts]; exact List.mem_cons_of_mem _ hit)).congr (hagFinal it.addr
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          hns.1 hns.2
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · intro ch hch
        rcases List.mem_cons.mp hch with hEq | hch1
        · subst ch; exact huNewSt
        · have hchR : ch ∈ rCs' := hrCs ▸ hch1
          exact (hrchPar ch (by simp [hchR])).congr (fun a ha =>
            have haMem : a ∈ rCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hchR, ha⟩
            have hns := hnotSc01 (.inr (.inr (.inl haMem)))
            hagFinal a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              hns.1 hns.2
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (newTree.levelAt d) := by
      intro d hd
      by_cases hdK : d = k + 1
      · subst hdK; rw [hlevEqK]; exact hdllPar' _ hdllLevKF
      · rw [hlevEqNeK d hd hdK]; exact hdllNeKF d hd hdK
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inl ⟨newTree.rootAddr, newTree.credit, oFinal, rfl, hdPar,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; rw [hregRoot, outer.plug_rootAddr parNew]; rfl,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
        by dsimp only [regF]; eval_upd,
        ⟨H, newTree, rfl, hinOrd, hndNew, hinv.hsorted, hkeysNew, hnodesNew, hinOrd ▸ hdllItemsF, hdllNew, rfl⟩,
        hcreditLe⟩⟩

end DCH.Unified.Merger.FingerTree24Mut
