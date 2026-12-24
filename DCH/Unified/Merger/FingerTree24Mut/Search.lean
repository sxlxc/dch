module

public import DCH.Unified.Merger.FingerTree24Mut.Core
import Mathlib.Tactic

/-! Read-only `O(1 + log d)` worst-case finger search (`fingerSearchRoutine`) on the
mutable node-oriented level-linked `(2,4)`-finger-tree at uniform field width `F = 10`
(Paper Theorem 20, Part 1).

Zero allocations, zero heap writes (`t.heap = s.heap`, `peak = s.size`), exact predecessor
query `optPtr ((items.filter (fun it => decide (it.key ≤ x))).getLast?.map Item.addr)` in
`work ≤ C_search * (1 + Nat.log 2 (Nat.dist idx (predIdx items x) + 1))`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24Mut

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open DCH.Unified.Merger.FingerTree24
open scoped Classical

local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

/-! ### Section 5A: Pure Level Decomposition (`nodesAt`, `sepsAt`), Size Bounds & Predecessor Spec -/

/-- Number of items in `items` with key `≤ x` (the exact insertion/predecessor rank of `x`). -/
def predIdx (items : List Item) (x : ℝ) : ℕ :=
  (items.filter (fun it => decide (it.key ≤ x))).length

/-- Exact predecessor address word for key `x` in `items` (`.nil` if `x < items[0].key`). -/
def predWord (items : List Item) (x : ℝ) : Word :=
  optPtr ((items.filter (fun it => decide (it.key ≤ x))).getLast?.map Item.addr)

/-- List of all height-`h` subtrees of `t : NTree H` in left-to-right order. -/
def NTree.nodesAt : {H : ℕ} → (h : ℕ) → NTree H → List (NTree h)
  | 0, 0, t => [t]
  | 0, _ + 1, _ => []
  | H + 1, h, t =>
      if eq : h = H + 1 then [eq ▸ t]
      else t.children.flatMap (NTree.nodesAt h)

/-- List of all internal separator items strictly above height `h` in `t : NTree H`,
interleaved left-to-right between consecutive subtrees of `t.nodesAt h`. -/
def NTree.sepsAt : {H : ℕ} → (h : ℕ) → NTree H → List Item
  | 0, _, _ => []
  | H + 1, h, t =>
      if h = H + 1 then []
      else interleave (t.children.map (NTree.sepsAt h)) t.items

/-- The first (minimum) item stored in node `t` itself (`t.items[0]`). -/
def NTree.firstItem : {h : ℕ} → NTree h → Item
  | 0, t => t.items[0]'(by have := t.hlo; omega)
  | _ + 1, t => t.items[0]'(by have := t.hlo; omega)

/-- The last (maximum) item stored in node `t` itself (`t.items.getLast`). -/
def NTree.lastItem : {h : ℕ} → NTree h → Item
  | 0, t => t.items.getLast (fun h => by have := t.hlo; simp [h] at this)
  | _ + 1, t => t.items.getLast (fun h => by have := t.hlo; simp [h] at this)

/-- The list of items stored directly in node `t`. -/
def NTree.nodeItems : {h : ℕ} → NTree h → List Item
  | 0, t => t.items
  | _ + 1, t => t.items

theorem mem_interleave_its {α : Type*} : ∀ (cs : List (List α)) (its : List α) {x : α},
    cs.length = its.length + 1 → x ∈ its → x ∈ interleave cs its
  | [], _, _, h, _ => by simp at h
  | [_], [], _, _, hx => by simp at hx
  | _ :: _ :: _, [], _, h, _ => by simp at h
  | [_], _ :: _, _, h, _ => by simp at h
  | c0 :: c1 :: cs, i0 :: its, x, h, hx => by
      simp only [interleave, List.mem_append, List.mem_singleton]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inl (.inr rfl)
      · exact .inr (mem_interleave_its (c1 :: cs) its (by simpa using h) hx')

theorem NTree.firstItem_mem_inOrder : ∀ {h : ℕ} (t : NTree h), t.firstItem ∈ t.inOrder
  | 0, t => by change t.items[0]'(by have := t.hlo; omega) ∈ t.items; exact List.getElem_mem _
  | _ + 1, t => by
      have hmem : t.firstItem ∈ t.items := List.getElem_mem (by have := t.hlo; omega)
      exact mem_interleave_its (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) hmem

theorem NTree.lastItem_mem_inOrder : ∀ {h : ℕ} (t : NTree h), t.lastItem ∈ t.inOrder
  | 0, t => by
      change t.items.getLast (fun h => by have := t.hlo; simp [h] at this) ∈ t.items
      exact List.getLast_mem _
  | _ + 1, t => by
      have hmem : t.lastItem ∈ t.items := List.getLast_mem (fun h => by have := t.hlo; simp [h] at this)
      exact mem_interleave_its (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) hmem

theorem interleave_flatMap_eq {α : Type*} :
    ∀ (cs : List (List (List α))) (seps : List (List α)) (top : List α),
      cs.length = top.length + 1 →
      (hs : seps.length = cs.length) →
      (∀ i (hi : i < cs.length), (cs[i]'hi).length = (seps[i]'(by rw [hs]; exact hi)).length + 1) →
      interleave (cs.flatten) (interleave seps top) =
        interleave (List.zipWith interleave cs seps) top
  | [], _, _, h, _, _ => by simp at h
  | [c0], [s0], [], _, _, _ => by simp [interleave]
  | [c0], [], [], _, hs, _ => by simp at hs
  | [c0], _ :: _ :: _, [], _, hs, _ => by simp at hs
  | _ :: _ :: _, _, [], h, _, _ => by simp at h
  | [_], _, _ :: _, h, _, _ => by simp at h
  | c0 :: c1 :: cs, [], x :: top, _, hs, _ => by simp at hs
  | c0 :: c1 :: cs, [_], x :: top, _, hs, _ => by simp at hs
  | c0 :: c1 :: cs, s0 :: s1 :: seps, x :: top, hlen, hs, hcs => by
      have h0 : c0.length = s0.length + 1 := hcs 0 (by simp)
      have ih := interleave_flatMap_eq (c1 :: cs) (s1 :: seps) top
        (by simpa using hlen) (by simpa using hs) (fun i hi => by
          have := hcs (i + 1) (by simpa using hi); simpa using this)
      simp only [List.flatten_cons, interleave, List.zipWith_cons_cons] at ih ⊢
      have hcat : ∀ (a : List (List α)) (b : List (List α)) (sa sb : List α) (y : α),
          a.length = sa.length + 1 →
          interleave (a ++ b) (sa ++ [y] ++ sb) = interleave a sa ++ [y] ++ interleave b sb := by
        intro a
        induction a with
        | nil => intro _ sa _ _ h; simp at h
        | cons a0 ar iha =>
            intro b sa sb y h
            cases ar with
            | nil =>
                have hsa : sa = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
                subst hsa
                cases b with
                | nil => simp [interleave]
                | cons b0 br => simp [interleave, List.append_assoc]
            | cons a1 ar' =>
                cases sa with
                | nil => simp at h
                | cons s0' sr' =>
                    have hih := iha b sr' sb y (by simpa using h)
                    simp only [List.cons_append, interleave] at hih ⊢
                    rw [hih]; simp [List.append_assoc]
      rw [hcat c0 (c1 ++ cs.flatten) s0 (interleave (s1 :: seps) top) x h0, ih]

theorem map_flatMap_eq_flatten_map {α β γ : Type*} (l : List α) (f : α → List β) (g : β → γ) :
    (l.flatMap f).map g = (l.map (fun a => (f a).map g)).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.map_append, ih]

theorem NTree.nodesAt_length_eq : ∀ {H : ℕ} (h : ℕ) (t : NTree H), h ≤ H →
    (t.nodesAt h).length = (t.sepsAt h).length + 1
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, hle => by omega
  | H + 1, h, t, hle => by
      by_cases eq : h = H + 1
      · simp [nodesAt, sepsAt, eq]
      · simp only [nodesAt, sepsAt, eq, ↓reduceDIte, ↓reduceIte, List.length_flatMap]
        have hlt : h ≤ H := by omega
        have hseps := interleave_length (t.children.map (NTree.sepsAt h)) t.items (by simp [t.hlen])
        rw [hseps]
        have hsum : ∀ (cs : List (NTree H)),
            (cs.map (fun c => (c.nodesAt h).length)).sum =
              ((cs.map (NTree.sepsAt h)).map List.length).sum + cs.length := by
          intro cs; induction cs with
          | nil => simp
          | cons c0 cs' ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons,
                NTree.nodesAt_length_eq h c0 hlt, ih]
              omega
        have h1 := hsum t.children
        have hdeg := t.hlen
        omega

theorem NTree.nodesAt_map_rootAddr : ∀ {H : ℕ} (h : ℕ) (t : NTree H), h ≤ H →
    (t.nodesAt h).map NTree.rootAddr = t.levelAt h
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, hle => by omega
  | H + 1, h, t, hle => by
      by_cases eq : h = H + 1
      · subst eq; simp [nodesAt, levelAt]; rfl
      · simp only [nodesAt, levelAt, eq, ↓reduceDIte, ↓reduceIte, List.map_flatMap]
        congr 1; funext c; exact NTree.nodesAt_map_rootAddr h c (by omega)

theorem NTree.inOrder_eq_interleave_nodesAt : ∀ {H : ℕ} (h : ℕ) (t : NTree H), h ≤ H →
    t.inOrder = interleave ((t.nodesAt h).map NTree.inOrder) (t.sepsAt h)
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, hle => by omega
  | H + 1, h, t, hle => by
      by_cases eq : h = H + 1
      · subst eq; simp [nodesAt, sepsAt, interleave]
      · simp only [nodesAt, sepsAt, eq, ↓reduceDIte, ↓reduceIte]
        have hlt : h ≤ H := by omega
        rw [map_flatMap_eq_flatten_map]
        rw [interleave_flatMap_eq (t.children.map (fun c => (c.nodesAt h).map NTree.inOrder))
          (t.children.map (NTree.sepsAt h)) t.items (by simp [t.hlen]) (by simp)
          (fun i hi => by
            simp only [List.length_map] at hi ⊢
            rw [List.getElem_map, List.getElem_map, List.length_map]
            exact NTree.nodesAt_length_eq h (t.children[i]'hi) hlt)]
        have hzip : List.zipWith interleave
            (t.children.map (fun c => (c.nodesAt h).map NTree.inOrder))
            (t.children.map (NTree.sepsAt h)) = t.children.map NTree.inOrder := by
          have hall : ∀ (cs : List (NTree H)),
              List.zipWith interleave
                (cs.map (fun c => (c.nodesAt h).map NTree.inOrder))
                (cs.map (NTree.sepsAt h)) = cs.map NTree.inOrder := by
            intro cs; induction cs with
            | nil => rfl
            | cons c0 cs' ih =>
                simp only [List.map_cons, List.zipWith_cons_cons,
                  (NTree.inOrder_eq_interleave_nodesAt h c0 hlt).symm, ih]
          exact hall t.children
        rw [hzip]; rfl

/-- Splitting `interleave cs its` at index `i`: decomposes into prefix, `cs[i]`, and suffix! -/
theorem interleave_at_idx {α : Type*} :
    ∀ (cs : List (List α)) (its : List α) (i : ℕ) (hi : i < cs.length),
      cs.length = its.length + 1 →
      interleave cs its =
        interleavePrefix (cs.take i) (its.take i) ++ cs[i]'hi ++
          interleaveSuffix (its.drop i) (cs.drop (i + 1)) := by
  intro cs its i hi hlen
  have h1 : cs = cs.take i ++ [cs[i]'hi] ++ cs.drop (i + 1) := by
    have h2 := List.take_append_drop (i + 1) cs
    rw [List.take_succ_eq_append_getElem hi] at h2
    simp only [List.append_assoc] at h2 ⊢
    exact h2.symm
  have h2 : its = its.take i ++ its.drop i := (List.take_append_drop i its).symm
  have htl : (cs.take i).length = (its.take i).length := by simp; omega
  have htr : (cs.drop (i + 1)).length = (its.drop i).length := by simp; omega
  conv_lhs => rw [h1, h2]
  exact interleave_split (cs.take i) (its.take i) (cs[i]'hi) (its.drop i) (cs.drop (i + 1)) htl htr

/-- Splitting `interleave cs its` at adjacent indices `i, i + 1`: exposes the EXACT unique
separator `its[i]` between `cs[i]` and `cs[i + 1]`! -/
theorem interleave_at_pair {α : Type*}
    (cs : List (List α)) (its : List α) (i : ℕ) (hi : i + 1 < cs.length)
    (hlen : cs.length = its.length + 1) :
    interleave cs its =
      interleavePrefix (cs.take i) (its.take i) ++ cs[i]'(by omega) ++
        [its[i]'(by omega)] ++ cs[i + 1]'hi ++
        interleaveSuffix (its.drop (i + 1)) (cs.drop (i + 2)) := by
  have h1 := interleave_at_idx cs its i (by omega) hlen
  have hdIts : its.drop i = its[i]'(by omega) :: its.drop (i + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have hdCs : cs.drop (i + 1) = cs[i + 1]'hi :: cs.drop (i + 2) :=
    List.drop_eq_getElem_cons hi
  rw [h1, hdIts, hdCs]
  simp [interleaveSuffix, List.append_assoc]

/-- Prefix of `t.inOrder` strictly before `(t.nodesAt h)[i]`. -/
def NTree.leftOfAt {H : ℕ} (t : NTree H) (h i : ℕ) : List Item :=
  interleavePrefix (((t.nodesAt h).map NTree.inOrder).take i) ((t.sepsAt h).take i)

/-- Suffix of `t.inOrder` strictly after `(t.nodesAt h)[i]`. -/
def NTree.rightOfAt {H : ℕ} (t : NTree H) (h i : ℕ) : List Item :=
  interleaveSuffix ((t.sepsAt h).drop i) (((t.nodesAt h).map NTree.inOrder).drop (i + 1))

theorem NTree.inOrder_split_at {H : ℕ} (t : NTree H) {h i : ℕ} (hle : h ≤ H)
    (hi : i < (t.nodesAt h).length) :
    t.inOrder = t.leftOfAt h i ++ ((t.nodesAt h)[i]'hi).inOrder ++ t.rightOfAt h i := by
  have hlen : ((t.nodesAt h).map NTree.inOrder).length = (t.sepsAt h).length + 1 := by
    rw [List.length_map]; exact t.nodesAt_length_eq h hle
  have hEq := interleave_at_idx ((t.nodesAt h).map NTree.inOrder) (t.sepsAt h) i (by simpa using hi) hlen
  rw [← t.inOrder_eq_interleave_nodesAt h hle, List.getElem_map] at hEq
  exact hEq

theorem NTree.inOrder_split_pair {H : ℕ} (t : NTree H) {h i : ℕ} (hle : h ≤ H)
    (hi : i + 1 < (t.nodesAt h).length) :
    have hsep : i < (t.sepsAt h).length := by have := t.nodesAt_length_eq h hle; omega
    t.inOrder = t.leftOfAt h i ++ ((t.nodesAt h)[i]'(by omega)).inOrder ++
      [(t.sepsAt h)[i]'hsep] ++ ((t.nodesAt h)[i + 1]'hi).inOrder ++ t.rightOfAt h (i + 1) := by
  have hlen : ((t.nodesAt h).map NTree.inOrder).length = (t.sepsAt h).length + 1 := by
    rw [List.length_map]; exact t.nodesAt_length_eq h hle
  have hEq := interleave_at_pair ((t.nodesAt h).map NTree.inOrder) (t.sepsAt h) i (by simpa using hi) hlen
  rw [← t.inOrder_eq_interleave_nodesAt h hle, List.getElem_map, List.getElem_map] at hEq
  exact hEq

theorem NTree.nodesAt_eq_flatMap_children :
    ∀ {H : ℕ} (h : ℕ) (t : NTree H), h + 1 ≤ H →
      t.nodesAt h = (t.nodesAt (h + 1)).flatMap (fun w => w.children)
  | 0, _, _, hle => by omega
  | K + 1, h, t, hle => by
      by_cases eq : h + 1 = K + 1
      · have hK : K = h := by omega
        cases hK
        have hne : K ≠ K + 1 := by omega
        have hSelf : ∀ (w : NTree K), w.nodesAt K = [w] := by
          intro w; cases K with | zero => rfl | succ _ => simp [nodesAt]
        simp only [nodesAt, hne, ↓reduceDIte, List.flatMap_singleton]
        have hflatId : ∀ (cs : List (NTree K)), cs.flatMap (fun w => [w]) = cs := by
          intro cs; induction cs with | nil => rfl | cons _ _ ih => simp [ih]
        have hf : (nodesAt K : NTree K → List (NTree K)) = fun w => [w] := funext hSelf
        rw [hf]; exact hflatId t.children
      · have hne : h ≠ K + 1 := by omega
        simp only [nodesAt, eq, hne, ↓reduceDIte, List.flatMap_assoc]
        congr 1; funext ch; exact NTree.nodesAt_eq_flatMap_children h ch (by omega)

/-- Every node in `t.nodesAt h` is stored in `owned` (with its parent pointer being either
itself at `h = H`, or some parent node at `h + 1`). -/
theorem NTree.nodesAt_stored {owned : Rows} :
    ∀ {H : ℕ} (h : ℕ) (par : ℕ) (t : NTree H), h ≤ H →
      t.NodesStored owned par →
      ∀ u ∈ t.nodesAt h,
        (∃ p : ℕ, u.NodesStored owned p ∧
          (h = H → p = par) ∧
          (h < H → ∃ w ∈ t.nodesAt (h + 1), p = w.rootAddr ∧
            ∃ (lCs rCs : List (NTree h)), w.children = lCs ++ [u] ++ rCs))
  | 0, 0, par, t, _, hst, u, hu => by
      simp only [nodesAt, List.mem_singleton] at hu; subst hu
      exact ⟨par, hst, fun _ => rfl, fun h => by omega⟩
  | 0, _ + 1, _, _, hle, _, _, _ => by omega
  | H + 1, h, par, t, hle, hst, u, hu => by
      by_cases eq : h = H + 1
      · subst eq
        simp only [nodesAt, ↓reduceDIte, List.mem_singleton] at hu; subst hu
        exact ⟨par, hst, fun _ => rfl, fun h => by omega⟩
      · simp only [nodesAt, eq, ↓reduceDIte, List.mem_flatMap] at hu
        obtain ⟨c, hc, huc⟩ := hu
        obtain ⟨_, _, hcsSt⟩ := hst
        have hlt : h ≤ H := by omega
        by_cases eqH : h = H
        · subst eqH
          have hcEq : c.nodesAt h = [c] := by
            cases h with | zero => rfl | succ _ => simp [nodesAt]
          rw [hcEq, List.mem_singleton] at huc; subst huc
          obtain ⟨lCs, rCs, hsplit⟩ := List.append_of_mem hc
          refine ⟨t.addr, hcsSt u hc, fun h0 => by omega, fun _ =>
            ⟨t, by simp [nodesAt], rfl, lCs, rCs, by rw [hsplit]; simp⟩⟩
        · obtain ⟨p, hpSt, _, hpPar⟩ := NTree.nodesAt_stored h t.addr c hlt (hcsSt c hc) u huc
          obtain ⟨w, hwIn, hpw, lCs, rCs, hwCh⟩ := hpPar (by omega)
          refine ⟨p, hpSt, fun h0 => by omega, fun _ =>
            ⟨w, by
              have hne : h + 1 ≠ H + 1 := by omega
              simp only [nodesAt, hne, ↓reduceDIte, List.mem_flatMap]
              exact ⟨c, hc, hwIn⟩,
            hpw, lCs, rCs, hwCh⟩⟩

/-- When `u = (t.nodesAt (h + 1))[i]` and `u.children = lCs ++ [c] ++ rCs`, `c` appears in
`t.nodesAt h` at some index `j` with `leftOfAt h j` and `rightOfAt h j` matching `u`'s decomposition! -/
theorem NTree.nodesAt_child_split {H : ℕ} (t : NTree H) {h i : ℕ} (hle : h + 1 ≤ H)
    (hi : i < (t.nodesAt (h + 1)).length)
    {c : NTree h} {lCs rCs : List (NTree h)}
    (hch : ((t.nodesAt (h + 1))[i]'hi).children = lCs ++ [c] ++ rCs) :
    ∃ (j : ℕ) (hj : j < (t.nodesAt h).length),
      (t.nodesAt h)[j]'hj = c ∧
      t.leftOfAt h j =
        t.leftOfAt (h + 1) i ++
          interleavePrefix (lCs.map NTree.inOrder) (((t.nodesAt (h + 1))[i]'hi).items.take lCs.length) ∧
      t.rightOfAt h j =
        interleaveSuffix (((t.nodesAt (h + 1))[i]'hi).items.drop lCs.length) (rCs.map NTree.inOrder) ++
          t.rightOfAt (h + 1) i := by
  have hflat := t.nodesAt_eq_flatMap_children h hle
  let u := (t.nodesAt (h + 1))[i]'hi
  have huTake : t.nodesAt (h + 1) = (t.nodesAt (h + 1)).take i ++ [u] ++ (t.nodesAt (h + 1)).drop (i + 1) := by
    have h2 := List.take_append_drop (i + 1) (t.nodesAt (h + 1))
    rw [List.take_succ_eq_append_getElem hi] at h2
    simp only [u, List.append_assoc] at h2 ⊢; exact h2.symm
  let j := ((t.nodesAt (h + 1)).take i |>.flatMap (fun w => w.children)).length + lCs.length
  have hflatSplit : t.nodesAt h =
      ((t.nodesAt (h + 1)).take i |>.flatMap (fun w => w.children)) ++ lCs ++ [c] ++
        (rCs ++ ((t.nodesAt (h + 1)).drop (i + 1) |>.flatMap (fun w => w.children))) := by
    conv_lhs => rw [hflat, huTake]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hch]; simp [List.append_assoc]
  have hj : j < (t.nodesAt h).length := by rw [hflatSplit]; simp [j]
  have hget : (t.nodesAt h)[j]'hj = c := by
    have h1 : (t.nodesAt h)[j]? = some c := by
      rw [hflatSplit, List.append_assoc (((t.nodesAt (h + 1)).take i).flatMap (fun w => w.children) ++ lCs)]
      rw [List.getElem?_append_right (by simp [j])]
      simp [j]
    exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans h1)
  have huIn : u.inOrder =
      interleavePrefix (lCs.map NTree.inOrder) (u.items.take lCs.length) ++ c.inOrder ++
        interleaveSuffix (u.items.drop lCs.length) (rCs.map NTree.inOrder) := by
    have hdegU := u.hlen
    rw [hch] at hdegU; simp at hdegU
    have h1 : u.items = u.items.take lCs.length ++ u.items.drop lCs.length := (List.take_append_drop _ _).symm
    have htl : (lCs.map NTree.inOrder).length = (u.items.take lCs.length).length := by simp; omega
    have htr : (rCs.map NTree.inOrder).length = (u.items.drop lCs.length).length := by simp; omega
    change interleave (u.children.map NTree.inOrder) u.items = _
    conv_lhs => rw [hch, h1]; simp only [List.map_append, List.map_cons, List.map_nil]
    exact interleave_split _ _ c.inOrder _ _ htl htr
  have hfull1 := t.inOrder_split_at (by omega) hj
  have hfull2 := t.inOrder_split_at hle hi
  rw [hget] at hfull1
  change t.inOrder = t.leftOfAt (h + 1) i ++ u.inOrder ++ t.rightOfAt (h + 1) i at hfull2
  rw [huIn] at hfull2
  have hlenPref : (t.leftOfAt h j).length =
      (t.leftOfAt (h + 1) i ++ interleavePrefix (lCs.map NTree.inOrder) (u.items.take lCs.length)).length := by
    have hprefLen : ∀ (cs : List (List Item)) (its : List Item), cs.length = its.length →
        (interleavePrefix cs its).length = (cs.map List.length).sum + its.length := by
      intro cs; induction cs with
      | nil => intro its h; cases its with | nil => rfl | cons _ _ => simp at h
      | cons c0 cs' ihc =>
          intro its h; cases its with
          | nil => simp at h
          | cons i0 its' =>
              simp only [interleavePrefix, List.length_append, List.length_cons, List.length_nil,
                List.map_cons, List.sum_cons, ihc its' (by simpa using h)]
              omega
    have hlenT : (t.nodesAt h).length = (t.sepsAt h).length + 1 := t.nodesAt_length_eq h (by omega)
    have hlenT1 : (t.nodesAt (h + 1)).length = (t.sepsAt (h + 1)).length + 1 := t.nodesAt_length_eq (h + 1) hle
    have hdegU : u.children.length = u.items.length + 1 := u.hlen
    rw [show u.children = lCs ++ [c] ++ rCs from hch] at hdegU; simp at hdegU
    have hlJ : (t.leftOfAt h j).length =
        (((t.nodesAt h).take j).map (fun x => x.inOrder.length)).sum + j := by
      unfold leftOfAt
      rw [hprefLen _ _ (by simp; omega), ← List.map_take, List.map_map]
      simp only [Function.comp_def, List.length_take]
      omega
    have hlI : (t.leftOfAt (h + 1) i).length =
        (((t.nodesAt (h + 1)).take i).map (fun w => w.inOrder.length)).sum + i := by
      unfold leftOfAt
      rw [hprefLen _ _ (by simp; omega), ← List.map_take, List.map_map]
      simp only [Function.comp_def, List.length_take]
      omega
    have hlL : (interleavePrefix (lCs.map NTree.inOrder) (u.items.take lCs.length)).length =
        (lCs.map (fun x => x.inOrder.length)).sum + lCs.length := by
      rw [hprefLen _ _ (by simp; omega)]
      simp only [List.map_map, Function.comp_def, List.length_take]; omega
    have htakeJ : (t.nodesAt h).take j =
        ((t.nodesAt (h + 1)).take i).flatMap (fun w => w.children) ++ lCs := by
      rw [hflatSplit, List.append_assoc (((t.nodesAt (h + 1)).take i).flatMap (fun w => w.children) ++ lCs)]
      rw [List.take_left' (by simp [j])]
    have hsumFlat : ∀ (ws : List (NTree (h + 1))),
        ((ws.flatMap (fun w => w.children)).map (fun x => x.inOrder.length)).sum +
          (ws.flatMap (fun w => w.children)).length =
        (ws.map (fun w => w.inOrder.length)).sum + ws.length := by
      intro ws; induction ws with
      | nil => simp
      | cons w0 ws' ihw =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_append,
            List.map_cons, List.sum_cons, List.length_cons]
          have hwLen : w0.inOrder.length = (w0.children.map (fun x => x.inOrder.length)).sum + w0.items.length := by
            have := interleave_length (w0.children.map NTree.inOrder) w0.items (by simp [w0.hlen])
            simpa [NTree.inOrder, List.map_map, Function.comp_def] using this
          have hwDeg := w0.hlen
          omega
    rw [List.length_append, hlJ, hlI, hlL, htakeJ, List.map_append, List.sum_append]
    have hsf := hsumFlat ((t.nodesAt (h + 1)).take i)
    have htakeLen : ((t.nodesAt (h + 1)).take i).length = i := by simp; omega
    rw [htakeLen] at hsf
    dsimp only [j]; omega
  have heqAll : t.leftOfAt h j ++ (c.inOrder ++ t.rightOfAt h j) =
      (t.leftOfAt (h + 1) i ++ interleavePrefix (lCs.map NTree.inOrder) (u.items.take lCs.length)) ++
        (c.inOrder ++ (interleaveSuffix (u.items.drop lCs.length) (rCs.map NTree.inOrder) ++ t.rightOfAt (h + 1) i)) := by
    have := hfull1.symm.trans hfull2
    simpa only [List.append_assoc] using this
  have hleftEq := List.append_inj_left heqAll hlenPref
  have hrestEq := List.append_inj_right heqAll hlenPref
  have hrightEq := List.append_cancel_left hrestEq
  exact ⟨j, hj, hget, hleftEq, hrightEq⟩

/-- Adjacent pair descent: for consecutive `L = nodesAt (h + 1)[i]` and `R = nodesAt (h + 1)[i + 1]`,
`L.children.getLast` and `R.children.head` are consecutive in `nodesAt h`! -/
theorem NTree.nodesAt_pair_descend {H : ℕ} (t : NTree H) {h i : ℕ} (hle : h + 1 ≤ H)
    (hi : i + 1 < (t.nodesAt (h + 1)).length) :
    let L := (t.nodesAt (h + 1))[i]'(by omega)
    let R := (t.nodesAt (h + 1))[i + 1]'hi
    have hLne : L.children ≠ [] := fun e => by have := L.hlen; simp [e] at this
    have hRne : R.children ≠ [] := fun e => by have := R.hlen; simp [e] at this
    ∃ (j : ℕ) (hj : j + 1 < (t.nodesAt h).length),
      (t.nodesAt h)[j]'(by omega) = L.children.getLast hLne ∧
      (t.nodesAt h)[j + 1]'hj = R.children.head hRne := by
  intro L R hLne hRne
  have hflat := t.nodesAt_eq_flatMap_children h hle
  have hsplit : t.nodesAt (h + 1) =
      (t.nodesAt (h + 1)).take i ++ [L, R] ++ (t.nodesAt (h + 1)).drop (i + 2) := by
    have h1 := List.take_append_drop i (t.nodesAt (h + 1))
    have h2 : (t.nodesAt (h + 1)).drop i = L :: (t.nodesAt (h + 1)).drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have h3 : (t.nodesAt (h + 1)).drop (i + 1) = R :: (t.nodesAt (h + 1)).drop (i + 2) :=
      List.drop_eq_getElem_cons hi
    rw [h2, h3] at h1
    simp only [List.append_assoc] at h1 ⊢; exact h1.symm
  have hLsp : L.children = L.children.dropLast ++ [L.children.getLast hLne] :=
    (List.dropLast_append_getLast hLne).symm
  have hRsp : R.children = R.children.head hRne :: R.children.tail :=
    (List.cons_head_tail hRne).symm
  let pre := ((t.nodesAt (h + 1)).take i).flatMap (fun w => w.children) ++ L.children.dropLast
  have hflatSp : t.nodesAt h =
      pre ++ [L.children.getLast hLne, R.children.head hRne] ++
        (R.children.tail ++ ((t.nodesAt (h + 1)).drop (i + 2)).flatMap (fun w => w.children)) := by
    have h1 : t.nodesAt h =
        ((t.nodesAt (h + 1)).take i).flatMap (fun w => w.children) ++
          L.children ++ R.children ++ ((t.nodesAt (h + 1)).drop (i + 2)).flatMap (fun w => w.children) := by
      conv_lhs => rw [hflat, hsplit]
      simp [List.append_assoc]
    rw [h1]
    have h2 : L.children ++ R.children =
        L.children.dropLast ++ [L.children.getLast hLne, R.children.head hRne] ++ R.children.tail := by
      conv_lhs => rw [hLsp, hRsp]
      simp [List.append_assoc]
    simp only [pre, List.append_assoc]
    rw [show L.children ++ (R.children ++ List.flatMap (fun w => w.children) (List.drop (i + 2) (nodesAt (h + 1) t))) =
      (L.children ++ R.children) ++ List.flatMap (fun w => w.children) (List.drop (i + 2) (nodesAt (h + 1) t)) from
        (List.append_assoc ..).symm, h2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hj : pre.length + 1 < (t.nodesAt h).length := by rw [hflatSp]; simp
  refine ⟨pre.length, hj, ?_, ?_⟩
  · have h1 : (t.nodesAt h)[pre.length]? = some (L.children.getLast hLne) := by
      rw [hflatSp, List.append_assoc pre, List.getElem?_append_right le_rfl]; simp
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h1)
  · have h1 : (t.nodesAt h)[pre.length + 1]? = some (R.children.head hRne) := by
      rw [hflatSp, List.append_assoc pre, List.getElem?_append_right (by omega)]; simp
    exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans h1)

/-! #### Sorted-List Predecessor Lemmas -/

theorem filter_le_eq_take_of_split {pre suf : List Item} {x : ℝ}
    (hpre : ∀ it ∈ pre, it.key ≤ x) (hsuf : ∀ it ∈ suf, x < it.key) :
    (pre ++ suf).filter (fun it => decide (it.key ≤ x)) = pre := by
  rw [List.filter_append]
  have h1 : pre.filter (fun it => decide (it.key ≤ x)) = pre :=
    List.filter_eq_self.mpr (fun it hit => decide_eq_true (hpre it hit))
  have h2 : suf.filter (fun it => decide (it.key ≤ x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun it hit => by simp [not_le.mpr (hsuf it hit)])
  rw [h1, h2, List.append_nil]

theorem pairwise_lt_append_left {l1 l2 : List Item} {y : Item}
    (hpw : List.Pairwise (· < ·) ((l1 ++ [y] ++ l2).map Item.key)) :
    ∀ it ∈ l1, it.key < y.key := by
  intro it hit
  have hp := List.pairwise_append.mp (by simpa [List.map_append] using hpw)
  exact hp.2.2 it.key (List.mem_map.mpr ⟨it, hit, rfl⟩) y.key (by simp)

theorem pairwise_lt_append_right {l1 l2 : List Item} {y : Item}
    (hpw : List.Pairwise (· < ·) ((l1 ++ [y] ++ l2).map Item.key)) :
    ∀ it ∈ l2, y.key < it.key := by
  intro it hit
  have hp := List.pairwise_append.mp (by simpa [List.map_append, List.append_assoc] using hpw)
  have hcons := List.pairwise_cons.mp hp.2.1
  exact hcons.1 it.key (List.mem_map.mpr ⟨it, hit, rfl⟩)

theorem pairwise_lt_mem_le {l1 l2 l3 : List Item} {y : Item}
    (hpw : List.Pairwise (· < ·) ((l1 ++ l2 ++ l3).map Item.key))
    (hy : y ∈ l2) :
    (∀ it ∈ l1, it.key < y.key) ∧ (∀ it ∈ l3, y.key < it.key) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
  have heq : (l1 ++ (a ++ y :: b) ++ l3) = (l1 ++ a) ++ [y] ++ (b ++ l3) := by simp [List.append_assoc]
  rw [heq] at hpw
  exact ⟨fun it hit => pairwise_lt_append_left hpw it (by simp [hit]),
    fun it hit => pairwise_lt_append_right hpw it (by simp [hit])⟩

theorem predIdx_ge_of_mem_lt {items : List Item} {x : ℝ}
    (hpw : List.Pairwise (· < ·) (items.map Item.key))
    {pre mid suf : List Item} (heq : items = pre ++ mid ++ suf)
    (hmid : ∀ it ∈ mid, it.key ≤ x) (hne : mid ≠ []) :
    pre.length + mid.length ≤ predIdx items x := by
  let hlast := mid.getLast hne
  have hpreLe : ∀ it ∈ pre ++ mid, it.key ≤ x := by
    intro it hit
    rcases List.mem_append.mp hit with hL | hR
    · have hlt : it.key < hlast.key := by
        rw [heq] at hpw
        exact (pairwise_lt_mem_le hpw (List.getLast_mem hne)).1 it hL
      exact le_of_lt (lt_of_lt_of_le hlt (hmid hlast (List.getLast_mem hne)))
    · exact hmid it hR
  unfold predIdx
  rw [heq, List.filter_append, List.filter_eq_self.mpr (fun it hit => decide_eq_true (hpreLe it hit))]
  simp

theorem predIdx_le_of_mem_gt {items : List Item} {x : ℝ}
    (hpw : List.Pairwise (· < ·) (items.map Item.key))
    {pre mid suf : List Item} (heq : items = pre ++ mid ++ suf)
    (hmid : ∀ it ∈ mid, x < it.key) (hne : mid ≠ []) :
    predIdx items x ≤ pre.length := by
  let hhead := mid.head hne
  have hmsGt : ∀ it ∈ mid ++ suf, x < it.key := by
    intro it hit
    rcases List.mem_append.mp hit with hM | hS
    · exact hmid it hM
    · rw [heq] at hpw
      exact lt_trans (hmid hhead (List.head_mem hne)) ((pairwise_lt_mem_le hpw (List.head_mem hne)).2 it hS)
  unfold predIdx
  rw [heq, List.append_assoc, List.filter_append]
  have hnil : (mid ++ suf).filter (fun it => decide (it.key ≤ x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun it hit => by simp [not_le.mpr (hmsGt it hit)])
  rw [hnil, List.append_nil]
  exact List.length_filter_le _ _

/-! ### Section 5B: Read-Only `fingerSearchRoutine` Steps & Loop Definitions -/

/-- Reads the last non-nil item pointer (`item2`, else `item1`, else `item0`) of node `rNode` into `rDst`. -/
def readLastItemStep (rNode rDst : Fin R) : Step R 10 :=
  Step.seqList [
    .read rNode item2Field rDst,
    .ifEq rDst rNull
      (Step.seqList [
        .read rNode item1Field rDst,
        .ifEq rDst rNull (.read rNode item0Field rDst) .skip
      ])
      .skip
  ]

/-- Reads the last non-nil child pointer (`child3`, else `child2`, else `child1`) of internal node `rNode` into `rDst`. -/
def readLastChildStep (rNode rDst : Fin R) : Step R 10 :=
  Step.seqList [
    .read rNode child3Field rDst,
    .ifEq rDst rNull
      (Step.seqList [
        .read rNode child2Field rDst,
        .ifEq rDst rNull (.read rNode child1Field rDst) .skip
      ])
      .skip
  ]

/-- Phase 0: locates a height-0 bottom leaf `reg5` within distance `≤ 1` of the finger `rItem`
and initializes ascent guard `reg4 := reg5`. -/
def searchInitStep : Step R 10 :=
  Step.seqList [
    .clear rNull,
    .read rItem parentField reg5,
    .read reg5 child0Field reg19,
    .ifEq reg19 rNull
      .skip
      (Step.seqList [
        .read rItem prevField reg19,
        .read reg19 parentField reg5
      ]),
    .copy reg5 reg4
  ]

/-- Checks left neighbor of `reg5` during ascent: ascends to `parent` if `x < prev(u).itemLast.key`,
otherwise clears `reg4` (bracketed!). -/
def checkLeftOrStopStep : Step R 10 :=
  Step.seqList [
    .read reg5 prevField reg7,
    .ifEq reg7 reg5
      (.clear reg4)
      (Step.seqList [
        readLastItemStep reg7 reg8,
        .read reg8 lowField reg9,
        .ifLt rKey reg9
          (Step.seqList [.read reg5 parentField reg5, .copy reg5 reg4])
          (.clear reg4)
      ])
  ]

/-- Phase 1 body: ascends from `reg5` to `reg5.parent` while `next(u).item0.key < x` or
`x < prev(u).itemLast.key`; clears `reg4` once bracketed. -/
def searchAscendStep : Step R 10 :=
  Step.seqList [
    .read reg5 nextField reg7,
    .ifEq reg7 rNull
      checkLeftOrStopStep
      (Step.seqList [
        .read reg7 item0Field reg8,
        .read reg8 lowField reg9,
        .ifLt reg9 rKey
          (Step.seqList [.read reg5 parentField reg5, .copy reg5 reg4])
          checkLeftOrStopStep
      ])
  ]

def searchAscendLoop : Prog24 :=
  repeatWhileNeq reg4 rNull rGuard (searchAscendStep.toRoutine rGuard)

/-- Phase 2: from bracketed node `reg5`, enters pair descent `(reg5, reg6)`, single-node descent
`(reg5, nil)`, or returns exact match `next(u).item0` (`reg5 = nil, reg6 = nil`). -/
def searchEnterStep : Step R 10 :=
  Step.seqList [
    .read reg5 item0Field reg7,
    .read reg7 lowField reg8,
    .ifLt rKey reg8
      (Step.seqList [
        .read reg5 prevField reg9,
        .ifEq reg9 reg5
          (Step.seqList [.clear reg6, .clear reg4])
          (Step.seqList [
            .copy reg5 reg6,
            .copy reg9 reg5,
            .read reg5 child0Field reg4
          ])
      ])
      (Step.seqList [
        readLastItemStep reg5 reg7,
        .read reg7 lowField reg8,
        .ifLt rKey reg8
          (Step.seqList [.clear reg6, .clear reg4])
          (Step.seqList [
            .read reg5 nextField reg9,
            .ifEq reg9 rNull
              (Step.seqList [.clear reg6, .clear reg4])
              (Step.seqList [
                .read reg9 item0Field reg10,
                .read reg10 lowField reg11,
                .ifLt rKey reg11
                  (Step.seqList [.copy reg9 reg6, .read reg5 child0Field reg4])
                  (Step.seqList [.copy reg10 rItem, .clear reg5, .clear reg6, .clear reg4])
              ])
          ])
      ])
  ]

/-- Phase 3 body: descends adjacent pair `(reg5, reg6)` at height `k + 1` to height `k` via
`L' = L.cLast`, `R' = R.c0`, either keeping pair `(L', R')` or narrowing to single node `L'` or `R'`. -/
def searchPairStep : Step R 10 :=
  Step.seqList [
    readLastChildStep reg5 reg7,
    .read reg6 child0Field reg8,
    readLastItemStep reg7 reg9,
    .read reg9 lowField reg10,
    .ifLt rKey reg10
      (Step.seqList [.copy reg7 reg5, .clear reg6, .clear reg4])
      (Step.seqList [
        .read reg8 item0Field reg11,
        .read reg11 lowField reg12,
        .ifLt rKey reg12
          (Step.seqList [.copy reg7 reg5, .copy reg8 reg6, .read reg5 child0Field reg4])
          (Step.seqList [.copy reg8 reg5, .clear reg6, .clear reg4])
      ])
  ]

def searchPairLoop : Prog24 :=
  repeatWhileNeq reg4 rNull rGuard (searchPairStep.toRoutine rGuard)

/-- Phase 4: if at height-0 pair `(reg5, reg6)` (`reg6 ≠ nil`), resolves `sep = L.itemLast.next`
and finishes (`reg5 := nil`); else if single-node (`reg5 ≠ nil`), primes `reg4 := reg5.child0`. -/
def searchPairFinishStep : Step R 10 :=
  .ifEq reg5 rNull
    .skip
    (.ifEq reg6 rNull
      (.read reg5 child0Field reg4)
      (Step.seqList [
        readLastItemStep reg5 reg7,
        .read reg7 nextField reg8,
        .read reg8 lowField reg9,
        .ifLt rKey reg9 (.copy reg7 rItem) (.copy reg8 rItem),
        .clear reg5,
        .clear reg6,
        .clear reg4
      ]))

/-- Phase 5 body: single-node descent from internal node `reg5` to the child bracketing `x`,
updating `reg4 := reg5.child0`. -/
def searchSingleStep : Step R 10 :=
  Step.seqList [
    .read reg5 item0Field reg7,
    .read reg7 lowField reg8,
    .ifLt rKey reg8
      (.read reg5 child0Field reg5)
      (Step.seqList [
        .read reg5 item1Field reg9,
        .ifEq reg9 rNull
          (.read reg5 child1Field reg5)
          (Step.seqList [
            .read reg9 lowField reg10,
            .ifLt rKey reg10
              (.read reg5 child1Field reg5)
              (Step.seqList [
                .read reg5 item2Field reg11,
                .ifEq reg11 rNull
                  (.read reg5 child2Field reg5)
                  (Step.seqList [
                    .read reg11 lowField reg12,
                    .ifLt rKey reg12
                      (.read reg5 child2Field reg5)
                      (.read reg5 child3Field reg5)
                  ])
              ])
          ])
      ]),
    .read reg5 child0Field reg4
  ]

def searchSingleLoop : Prog24 :=
  repeatWhileNeq reg4 rNull rGuard (searchSingleStep.toRoutine rGuard)

/-- Phase 6: resolves predecessor in height-0 bottom leaf `reg5` (if `reg5 ≠ nil`). -/
def searchSingleFinishStep : Step R 10 :=
  .ifEq reg5 rNull
    .skip
    (Step.seqList [
      .read reg5 item0Field reg7,
      .read reg7 lowField reg8,
      .ifLt rKey reg8
        (Step.seqList [
          .read reg7 prevField reg9,
          .ifEq reg9 reg7 (.clear rItem) (.copy reg9 rItem)
        ])
        (Step.seqList [
          .read reg5 item1Field reg9,
          .ifEq reg9 rNull
            (.copy reg7 rItem)
            (Step.seqList [
              .read reg9 lowField reg10,
              .ifLt rKey reg10
                (.copy reg7 rItem)
                (Step.seqList [
                  .read reg5 item2Field reg11,
                  .ifEq reg11 rNull
                    (.copy reg9 rItem)
                    (Step.seqList [
                      .read reg11 lowField reg12,
                      .ifLt rKey reg12 (.copy reg9 rItem) (.copy reg11 rItem)
                    ])
                ])
            ])
        ])
    ])

/-- Complete read-only `O(1 + log d)` finger search routine! -/
def fingerSearchRoutine : Prog24 :=
  Routine.seq rGuard (searchInitStep.toRoutine rGuard)
    (Routine.seq rGuard searchAscendLoop
      (Routine.seq rGuard (searchEnterStep.toRoutine rGuard)
        (Routine.seq rGuard searchPairLoop
          (Routine.seq rGuard (searchPairFinishStep.toRoutine rGuard)
            (Routine.seq rGuard searchSingleLoop (searchSingleFinishStep.toRoutine rGuard))))))

theorem searchInitStep_allocs : searchInitStep.allocs = 0 := rfl
theorem searchAscendStep_allocs : searchAscendStep.allocs = 0 := rfl
theorem searchEnterStep_allocs : searchEnterStep.allocs = 0 := rfl
theorem searchPairStep_allocs : searchPairStep.allocs = 0 := rfl
theorem searchPairFinishStep_allocs : searchPairFinishStep.allocs = 0 := rfl
theorem searchSingleStep_allocs : searchSingleStep.allocs = 0 := rfl
theorem searchSingleFinishStep_allocs : searchSingleFinishStep.allocs = 0 := rfl

/-- Constant factor in `fingerSearchRoutine_runs`: `work ≤ C_search * (1 + Nat.log 2 (d + 1))`. -/
def C_search : ℕ :=
  searchInitStep.cost + 2 * (searchAscendStep.cost + 3) + searchEnterStep.cost +
  (searchPairStep.cost + 3) + searchPairFinishStep.cost + (searchSingleStep.cost + 3) +
  searchSingleFinishStep.cost + 20

/-! ### Section 5C: Read-Only Verification of Phases 0–6 and `fingerSearchRoutine_runs` -/

/-- Bundled read-only tree-in-heap context for `fingerSearchRoutine`. -/
structure SearchCtx {H : ℕ} (tree : NTree H) (owned : Rows) (x : ℝ) : Prop where
  hnd : tree.allAddrs.Nodup
  hsorted : List.Pairwise (· < ·) (tree.inOrder.map Item.key)
  hnodes : tree.NodesStored owned tree.rootAddr
  hdllI : DLLAt owned (tree.inOrder.map Item.addr)
  hdllN : ∀ h ≤ H, DLLAt owned (tree.levelAt h)

/-- Uniform row extraction from `u.NodesStored owned p` for both leaf (`h = 0`) and internal (`h = k + 1`) nodes. -/
theorem NTree.node_row_stored {owned : Rows} : ∀ {h : ℕ} {p : ℕ} (u : NTree h),
    u.NodesStored owned p →
    ∃ row, owned.lookup u.rootAddr = some row ∧
      row parentField = .ptr p ∧
      row item0Field = optPtr (u.nodeItems[0]?.map Item.addr) ∧
      row item1Field = optPtr (u.nodeItems[1]?.map Item.addr) ∧
      row item2Field = optPtr (u.nodeItems[2]?.map Item.addr) ∧
      (h = 0 → row child0Field = .nil) ∧
      (∀ k, h = k + 1 → row child0Field ≠ .nil) ∧
      (∀ it ∈ u.nodeItems, ItemStored owned u.rootAddr it)
  | 0, _, u, hst => by
      obtain ⟨⟨row, hl, hp, hc0, _, _, _, hi0, hi1, hi2⟩, hits⟩ := hst
      exact ⟨row, hl, hp, hi0, hi1, hi2, fun _ => hc0, fun _ hk => by omega, hits⟩
  | k + 1, _, u, hst => by
      obtain ⟨⟨row, hl, hp, hc0, _, _, _, hi0, hi1, hi2⟩, hits, _⟩ := hst
      have hneC : u.children ≠ [] := fun e => by have := u.hlen; simp [e] at this
      have hc0Ne : row child0Field ≠ .nil := by
        cases hch : u.children with
        | nil => exact (hneC hch).elim
        | cons c0 _ => rw [hc0, hch]; simp [optPtr]
      exact ⟨row, hl, hp, hi0, hi1, hi2, fun h0 => by omega, fun _ _ => hc0Ne, hits⟩

theorem NTree.nodeItems_bounds : ∀ {h : ℕ} (u : NTree h), 1 ≤ u.nodeItems.length ∧ u.nodeItems.length ≤ 3
  | 0, u => ⟨u.hlo, u.hhi⟩
  | _ + 1, u => ⟨u.hlo, u.hhi⟩

theorem NTree.firstItem_eq_getElem : ∀ {h : ℕ} (u : NTree h),
    u.nodeItems[0]? = some u.firstItem
  | 0, u => by
      change u.items[0]? = some (u.items[0]'(by have := u.hlo; omega))
      exact List.getElem?_eq_getElem (by have := u.hlo; omega)
  | _ + 1, u => by
      change u.items[0]? = some (u.items[0]'(by have := u.hlo; omega))
      exact List.getElem?_eq_getElem (by have := u.hlo; omega)

theorem NTree.lastItem_eq_getLast : ∀ {h : ℕ} (u : NTree h),
    u.nodeItems.getLast? = some u.lastItem
  | 0, u => by
      change u.items.getLast? = some (u.items.getLast (fun e => by have := u.hlo; simp [e] at this))
      exact List.getLast?_eq_getLast_of_ne_nil _
  | _ + 1, u => by
      change u.items.getLast? = some (u.items.getLast (fun e => by have := u.hlo; simp [e] at this))
      exact List.getLast?_eq_getLast_of_ne_nil _

/-- Execution of `readLastItemStep`: loads `u.lastItem.addr` into `rDst`. -/
theorem readLastItemStep_exec {h p : ℕ} {u : NTree h} {rNode rDst : Fin R}
    {reg : Fin R → Word} {owned frame : Rows}
    (hND : rNode ≠ rDst) (hDN : rDst ≠ rNull)
    (hregN : reg rNode = .ptr u.rootAddr) (hregNull : reg rNull = .nil)
    (hst : u.NodesStored owned p) :
    (readLastItemStep rNode rDst).exec ⟨reg, owned ∪ frame⟩ =
      some ⟨Function.update reg rDst (.ptr u.lastItem.addr), owned ∪ frame⟩ := by
  obtain ⟨row, hl, _, hi0, hi1, hi2, _, _, _⟩ := u.node_row_stored hst
  obtain ⟨hlo, hhi⟩ := u.nodeItems_bounds
  have hlast := u.lastItem_eq_getLast
  have hlk := lookup_union_owned (frame := frame) hl
  have hr2 : (Step.read rNode item2Field rDst).exec ⟨reg, owned ∪ frame⟩ =
      some ⟨Function.update reg rDst (optPtr (u.nodeItems[2]?.map Item.addr)), owned ∪ frame⟩ := by
    have h := Step.exec_read rNode item2Field rDst (s := ⟨reg, owned ∪ frame⟩) hregN hlk
    rw [Store.put, hi2] at h; exact h
  cases h0 : u.nodeItems with
  | nil => simp [h0] at hlo
  | cons a0 r1 =>
      cases r1 with
      | nil =>
          have hlastEq : u.lastItem = a0 := Option.some.inj (hlast.symm.trans (by simp [h0]))
          let rg1 := Function.update reg rDst .nil
          let rg2 := Function.update rg1 rDst .nil
          let rg3 := Function.update rg2 rDst (.ptr a0.addr)
          have hrg3 : rg3 = Function.update reg rDst (.ptr u.lastItem.addr) := by
            ext r; by_cases hr : r = rDst <;> simp [rg3, rg2, rg1, hlastEq, hr]
          have hst1 : (Step.read rNode item2Field rDst).exec ⟨reg, owned ∪ frame⟩ = some ⟨rg1, owned ∪ frame⟩ := by
            simpa [h0, optPtr, rg1] using hr2
          have hst2 : (Step.read rNode item1Field rDst).exec ⟨rg1, owned ∪ frame⟩ = some ⟨rg2, owned ∪ frame⟩ := by
            have h := Step.exec_read rNode item1Field rDst (s := ⟨rg1, owned ∪ frame⟩)
              (by dsimp only [rg1]; rw [Function.update_of_ne hND]; exact hregN) hlk
            rw [Store.put, hi1, h0] at h; exact h
          have hst3 : (Step.read rNode item0Field rDst).exec ⟨rg2, owned ∪ frame⟩ = some ⟨rg3, owned ∪ frame⟩ := by
            have h := Step.exec_read rNode item0Field rDst (s := ⟨rg2, owned ∪ frame⟩)
              (by dsimp only [rg2, rg1]; rw [Function.update_of_ne hND, Function.update_of_ne hND]; exact hregN) hlk
            rw [Store.put, hi0, h0] at h; exact h
          rw [← hrg3]
          refine Step.exec_seq hst1 (Step.exec_ifEq_true ?_ (Step.exec_seq hst2 (Step.exec_ifEq_true ?_ hst3)))
          · dsimp only [rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, hregNull]
          · dsimp only [rg2, rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, Function.update_of_ne hDN.symm, hregNull]
      | cons a1 r2 =>
          cases r2 with
          | nil =>
              have hlastEq : u.lastItem = a1 := Option.some.inj (hlast.symm.trans (by simp [h0]))
              let rg1 := Function.update reg rDst .nil
              let rg2 := Function.update rg1 rDst (.ptr a1.addr)
              have hrg2 : rg2 = Function.update reg rDst (.ptr u.lastItem.addr) := by
                ext r; by_cases hr : r = rDst <;> simp [rg2, rg1, hlastEq, hr]
              have hst1 : (Step.read rNode item2Field rDst).exec ⟨reg, owned ∪ frame⟩ = some ⟨rg1, owned ∪ frame⟩ := by
                simpa [h0, optPtr, rg1] using hr2
              have hst2 : (Step.read rNode item1Field rDst).exec ⟨rg1, owned ∪ frame⟩ = some ⟨rg2, owned ∪ frame⟩ := by
                have h := Step.exec_read rNode item1Field rDst (s := ⟨rg1, owned ∪ frame⟩)
                  (by dsimp only [rg1]; rw [Function.update_of_ne hND]; exact hregN) hlk
                rw [Store.put, hi1, h0] at h; exact h
              rw [← hrg2]
              refine Step.exec_seq hst1 (Step.exec_ifEq_true ?_ (Step.exec_seq hst2 (Step.exec_ifEq_false ?_ rfl)))
              · dsimp only [rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, hregNull]
              · dsimp only [rg2, rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, Function.update_of_ne hDN.symm, hregNull]; simp
          | cons a2 r3 =>
              cases r3 with
              | cons _ _ => rw [h0] at hhi; simp at hhi; omega
              | nil =>
                  have hlastEq : u.lastItem = a2 := Option.some.inj (hlast.symm.trans (by simp [h0]))
                  have hst1 : (Step.read rNode item2Field rDst).exec ⟨reg, owned ∪ frame⟩ =
                      some ⟨Function.update reg rDst (.ptr u.lastItem.addr), owned ∪ frame⟩ := by
                    simpa [h0, optPtr, hlastEq] using hr2
                  refine Step.exec_seq hst1 (Step.exec_ifEq_false ?_ rfl)
                  change Function.update reg rDst (.ptr u.lastItem.addr) rDst ≠ Function.update reg rDst (.ptr u.lastItem.addr) rNull
                  rw [Function.update_self, Function.update_of_ne hDN.symm, hregNull]; simp

/-- Execution of `readLastChildStep`: loads `(u.children.getLast _).rootAddr` into `rDst`. -/
theorem readLastChildStep_exec {k p : ℕ} {u : NTree (k + 1)} {rNode rDst : Fin R}
    {reg : Fin R → Word} {owned frame : Rows}
    (hND : rNode ≠ rDst) (hDN : rDst ≠ rNull)
    (hregN : reg rNode = .ptr u.addr) (hregNull : reg rNull = .nil)
    (hst : u.NodesStored owned p) :
    have hne : u.children ≠ [] := fun e => by have := u.hlen; simp [e] at this
    (readLastChildStep rNode rDst).exec ⟨reg, owned ∪ frame⟩ =
      some ⟨Function.update reg rDst (.ptr (u.children.getLast hne).rootAddr), owned ∪ frame⟩ := by
  intro hne
  obtain ⟨⟨row, hl, _, _, hc1, hc2, hc3, _, _, _⟩, _, _⟩ := hst
  have hlo := u.hlo; have hhi := u.hhi; have hlen := u.hlen
  have hlk := lookup_union_owned (frame := frame) hl
  have hr3 : (Step.read rNode child3Field rDst).exec ⟨reg, owned ∪ frame⟩ =
      some ⟨Function.update reg rDst (optPtr (u.children[3]?.map NTree.rootAddr)), owned ∪ frame⟩ := by
    have h := Step.exec_read rNode child3Field rDst (s := ⟨reg, owned ∪ frame⟩) hregN hlk
    rw [Store.put, hc3] at h; exact h
  let lastC := u.children.getLast hne
  have hgl : u.children.getLast? = some lastC := List.getLast?_eq_getLast_of_ne_nil hne
  change (readLastChildStep rNode rDst).exec ⟨reg, owned ∪ frame⟩ =
    some ⟨Function.update reg rDst (.ptr lastC.rootAddr), owned ∪ frame⟩
  cases h0 : u.children with
  | nil => exact (hne h0).elim
  | cons c0 r1 =>
      cases r1 with
      | nil => rw [h0] at hlen; simp at hlen; simp [hlen] at hlo
      | cons c1 r2 =>
          cases r2 with
          | nil =>
              have hlastEq : lastC = c1 := Option.some.inj (hgl.symm.trans (by simp [h0]))
              let rg1 := Function.update reg rDst .nil
              let rg2 := Function.update rg1 rDst .nil
              let rg3 := Function.update rg2 rDst (.ptr c1.rootAddr)
              have hrg3 : rg3 = Function.update reg rDst (.ptr lastC.rootAddr) := by
                ext r; by_cases hr : r = rDst <;> simp [rg3, rg2, rg1, hlastEq, hr]
              have hst1 : (Step.read rNode child3Field rDst).exec ⟨reg, owned ∪ frame⟩ = some ⟨rg1, owned ∪ frame⟩ := by
                simpa [h0, optPtr, rg1] using hr3
              have hst2 : (Step.read rNode child2Field rDst).exec ⟨rg1, owned ∪ frame⟩ = some ⟨rg2, owned ∪ frame⟩ := by
                have h := Step.exec_read rNode child2Field rDst (s := ⟨rg1, owned ∪ frame⟩)
                  (by dsimp only [rg1]; rw [Function.update_of_ne hND]; exact hregN) hlk
                rw [Store.put, hc2, h0] at h; exact h
              have hst3 : (Step.read rNode child1Field rDst).exec ⟨rg2, owned ∪ frame⟩ = some ⟨rg3, owned ∪ frame⟩ := by
                have h := Step.exec_read rNode child1Field rDst (s := ⟨rg2, owned ∪ frame⟩)
                  (by dsimp only [rg2, rg1]; rw [Function.update_of_ne hND, Function.update_of_ne hND]; exact hregN) hlk
                rw [Store.put, hc1, h0] at h; exact h
              rw [← hrg3]
              refine Step.exec_seq hst1 (Step.exec_ifEq_true ?_ (Step.exec_seq hst2 (Step.exec_ifEq_true ?_ hst3)))
              · dsimp only [rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, hregNull]
              · dsimp only [rg2, rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, Function.update_of_ne hDN.symm, hregNull]
          | cons c2 r3 =>
              cases r3 with
              | nil =>
                  have hlastEq : lastC = c2 := Option.some.inj (hgl.symm.trans (by simp [h0]))
                  let rg1 := Function.update reg rDst .nil
                  let rg2 := Function.update rg1 rDst (.ptr c2.rootAddr)
                  have hrg2 : rg2 = Function.update reg rDst (.ptr lastC.rootAddr) := by
                    ext r; by_cases hr : r = rDst <;> simp [rg2, rg1, hlastEq, hr]
                  have hst1 : (Step.read rNode child3Field rDst).exec ⟨reg, owned ∪ frame⟩ = some ⟨rg1, owned ∪ frame⟩ := by
                    simpa [h0, optPtr, rg1] using hr3
                  have hst2 : (Step.read rNode child2Field rDst).exec ⟨rg1, owned ∪ frame⟩ = some ⟨rg2, owned ∪ frame⟩ := by
                    have h := Step.exec_read rNode child2Field rDst (s := ⟨rg1, owned ∪ frame⟩)
                      (by dsimp only [rg1]; rw [Function.update_of_ne hND]; exact hregN) hlk
                    rw [Store.put, hc2, h0] at h; exact h
                  rw [← hrg2]
                  refine Step.exec_seq hst1 (Step.exec_ifEq_true ?_ (Step.exec_seq hst2 (Step.exec_ifEq_false ?_ rfl)))
                  · dsimp only [rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, hregNull]
                  · dsimp only [rg2, rg1]; rw [Function.update_self, Function.update_of_ne hDN.symm, Function.update_of_ne hDN.symm, hregNull]; simp
              | cons c3 r4 =>
                  cases r4 with
                  | cons _ _ => rw [h0] at hlen; simp at hlen; omega
                  | nil =>
                      have hlastEq : lastC = c3 := Option.some.inj (hgl.symm.trans (by simp [h0]))
                      have hst1 : (Step.read rNode child3Field rDst).exec ⟨reg, owned ∪ frame⟩ =
                          some ⟨Function.update reg rDst (.ptr lastC.rootAddr), owned ∪ frame⟩ := by
                        simpa [h0, optPtr, hlastEq] using hr3
                      refine Step.exec_seq hst1 (Step.exec_ifEq_false ?_ rfl)
                      change Function.update reg rDst (.ptr lastC.rootAddr) rDst ≠
                        Function.update reg rDst (.ptr lastC.rootAddr) rNull
                      rw [Function.update_self, Function.update_of_ne hDN.symm, hregNull]; simp

/-- Level-`h` DLL lookup for node `i`: extracts exact `prevField` and `nextField` words! -/
theorem nodesAt_dll_fields {H : ℕ} {tree : NTree H} {owned : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) {h i : ℕ} (hle : h ≤ H) (hi : i < (tree.nodesAt h).length)
    {row : Record} (hl : owned.lookup ((tree.nodesAt h)[i]'hi).rootAddr = some row) :
    row prevField = .ptr (if i = 0 then ((tree.nodesAt h)[i]'hi).rootAddr else ((tree.nodesAt h)[i - 1]'(by omega)).rootAddr) ∧
    row nextField = optPtr (if h1 : i + 1 < (tree.nodesAt h).length then some ((tree.nodesAt h)[i + 1]'h1).rootAddr else none) := by
  have hd := ctx.hdllN h hle
  rw [← tree.nodesAt_map_rootAddr h hle] at hd
  have hi' : i < ((tree.nodesAt h).map NTree.rootAddr).length := by simpa using hi
  obtain ⟨r0, hl0, hp0, hn0⟩ := hd i hi'
  rw [List.getElem_map] at hl0
  have hreq : r0 = row := Option.some.inj (hl0.symm.trans hl)
  subst hreq
  constructor
  · rw [hp0]
    by_cases h0 : i = 0
    · subst h0; simp [optPtr, List.getElem?_eq_getElem hi']
    · simp only [h0]
      have hlt : i - 1 < ((tree.nodesAt h).map NTree.rootAddr).length := by simp; omega
      rw [List.getElem?_eq_getElem hlt, List.getElem_map]; rfl
  · rw [hn0]
    by_cases h1 : i + 1 < (tree.nodesAt h).length
    · simp only [h1, ↓reduceDIte]
      have hlt : i + 1 < ((tree.nodesAt h).map NTree.rootAddr).length := by simpa using h1
      rw [List.getElem?_eq_getElem hlt, List.getElem_map]
    · simp only [h1, ↓reduceDIte]
      rw [List.getElem?_eq_none (by simp; omega)]

/-- Level-`h` node addresses are pairwise distinct (from `tree.allAddrs.Nodup`). -/
theorem nodesAt_rootAddr_nodup {H : ℕ} {tree : NTree H} {owned : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) {h : ℕ} (hle : h ≤ H) :
    ((tree.nodesAt h).map NTree.rootAddr).Nodup := by
  rw [tree.nodesAt_map_rootAddr h hle]
  have hnodesNd : tree.allNodeAddrs.Nodup := (List.nodup_append.mp ctx.hnd).2.1
  have hfl := (List.nodup_flatten.mp hnodesNd).1
  exact hfl (tree.levelAt h) (List.mem_map.mpr ⟨h, List.mem_range.mpr (by omega), rfl⟩)

/-- Phase invariants for `fingerSearchRoutine`. -/
structure AscendInv {H : ℕ} (tree : NTree H) (x : ℝ) (idx' : ℕ) (h i : ℕ) (reg : Fin R → Word) : Prop where
  hle : h ≤ H
  hi : i < (tree.nodesAt h).length
  hidx' : idx' < tree.inOrder.length
  hmem : tree.inOrder[idx']'hidx' ∈ ((tree.nodesAt h)[i]'hi).inOrder
  hnull : reg rNull = .nil
  hkey : reg rKey = .scalar x
  hreg5 : reg reg5 = .ptr ((tree.nodesAt h)[i]'hi).rootAddr
  hreg4 : reg reg4 = .ptr ((tree.nodesAt h)[i]'hi).rootAddr

structure BracketInv {H : ℕ} (tree : NTree H) (x : ℝ) (h i : ℕ) (reg : Fin R → Word) : Prop where
  hle : h ≤ H
  hi : i < (tree.nodesAt h).length
  hnull : reg rNull = .nil
  hkey : reg rKey = .scalar x
  hreg4 : reg reg4 = .nil
  hreg5 : reg reg5 = .ptr ((tree.nodesAt h)[i]'hi).rootAddr
  hleft : ∀ (hpos : 0 < i), ((tree.nodesAt h)[i - 1]'(by omega)).lastItem.key ≤ x
  hright : ∀ (hnext : i + 1 < (tree.nodesAt h).length), x ≤ ((tree.nodesAt h)[i + 1]'hnext).firstItem.key

structure PairInv {H : ℕ} (tree : NTree H) (x : ℝ) (h i : ℕ) (reg : Fin R → Word) : Prop where
  hle : h ≤ H
  hi : i + 1 < (tree.nodesAt h).length
  hnull : reg rNull = .nil
  hkey : reg rKey = .scalar x
  hreg5 : reg reg5 = .ptr ((tree.nodesAt h)[i]'(by omega)).rootAddr
  hreg6 : reg reg6 = .ptr ((tree.nodesAt h)[i + 1]'hi).rootAddr
  hguard0 : h = 0 → reg reg4 = .nil
  hguardS : 0 < h → reg reg4 ≠ .nil
  hleft : ((tree.nodesAt h)[i]'(by omega)).lastItem.key ≤ x
  hright : x < ((tree.nodesAt h)[i + 1]'hi).firstItem.key

structure SingleInv {H : ℕ} (tree : NTree H) (x : ℝ) (h i : ℕ) (reg : Fin R → Word) : Prop where
  hle : h ≤ H
  hi : i < (tree.nodesAt h).length
  hnull : reg rNull = .nil
  hkey : reg rKey = .scalar x
  hreg5 : reg reg5 = .ptr ((tree.nodesAt h)[i]'hi).rootAddr
  hreg6 : reg reg6 = .nil
  hleft : ∀ it ∈ tree.leftOfAt h i, it.key ≤ x
  hright : ∀ it ∈ tree.rightOfAt h i, x < it.key

structure DoneInv {H : ℕ} (tree : NTree H) (x : ℝ) (reg : Fin R → Word) : Prop where
  hnull : reg rNull = .nil
  hkey : reg rKey = .scalar x
  hreg4 : reg reg4 = .nil
  hreg5 : reg reg5 = .nil
  hreg6 : reg reg6 = .nil
  hres : reg rItem = predWord tree.inOrder x

/-- Helper: every element of `interleave cs its` is either in some `cs[i]` or equals some `its[i]`. -/
theorem mem_interleave_cases {α : Type*} :
    ∀ (cs : List (List α)) (its : List α) {y : α},
      cs.length = its.length + 1 → y ∈ interleave cs its →
      (∃ (i : ℕ) (hi : i < cs.length), y ∈ cs[i]'hi) ∨
      (∃ (i : ℕ) (hi : i < its.length), y = its[i]'hi)
  | [], _, _, h, _ => by simp at h
  | [c0], [], _, _, hy => .inl ⟨0, by simp, by simpa [interleave] using hy⟩
  | _ :: _ :: _, [], _, h, _ => by simp at h
  | [_], _ :: _, _, h, _ => by simp at h
  | c0 :: c1 :: cs, i0 :: its, y, h, hy => by
      simp only [interleave, List.mem_append, List.mem_singleton] at hy
      rcases hy with (hc0 | rfl) | hrest
      · exact .inl ⟨0, by simp, hc0⟩
      · exact .inr ⟨0, by simp, rfl⟩
      · rcases mem_interleave_cases (c1 :: cs) its (by simpa using h) hrest with ⟨i, hi, hm⟩ | ⟨i, hi, heq⟩
        · exact .inl ⟨i + 1, by simpa using hi, hm⟩
        · exact .inr ⟨i + 1, by simpa using hi, heq⟩

/-- Helper: if `u = (tree.nodesAt h)[i]` and `u` has an item `y ∈ u.nodeItems`, its stored row is in `owned`. -/
theorem nodesAt_item_stored {H : ℕ} {tree : NTree H} {owned : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) {h i : ℕ} (hle : h ≤ H) (hi : i < (tree.nodesAt h).length)
    {it : Item} (hit : it ∈ ((tree.nodesAt h)[i]'hi).nodeItems) :
    ItemStored owned ((tree.nodesAt h)[i]'hi).rootAddr it := by
  obtain ⟨p, hpSt, _, _⟩ := tree.nodesAt_stored h tree.rootAddr hle ctx.hnodes _ (List.getElem_mem hi)
  obtain ⟨_, _, _, _, _, _, _, _, hits⟩ := ((tree.nodesAt h)[i]'hi).node_row_stored hpSt
  exact hits it hit

/-- Phase 0 execution: locates a height-0 bottom leaf within distance `≤ 1` of the finger `idx`. -/
theorem searchInitStep_exec {H : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) {reg : Fin R → Word} {idx : ℕ} (hidx : idx < tree.inOrder.length)
    (hregI : reg rItem = .ptr (tree.inOrder[idx]'hidx).addr) (hregK : reg rKey = .scalar x) :
    ∃ (idx' i : ℕ) (reg' : Fin R → Word),
      searchInitStep.exec ⟨reg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
      Nat.dist idx' idx ≤ 1 ∧
      AscendInv tree x idx' 0 i reg' := by
  let f := tree.inOrder[idx]'hidx
  have hfIn : f ∈ tree.inOrder := List.getElem_mem hidx
  have hndIn : tree.inOrder.Nodup := List.Nodup.of_map Item.addr (List.nodup_append.mp ctx.hnd).1
  have hsp0 := tree.inOrder_eq_interleave_nodesAt 0 (Nat.zero_le H)
  have hlen0 : ((tree.nodesAt 0).map NTree.inOrder).length = (tree.sepsAt 0).length + 1 := by
    rw [List.length_map]; exact tree.nodesAt_length_eq 0 (Nat.zero_le H)
  have hfInt : f ∈ interleave ((tree.nodesAt 0).map NTree.inOrder) (tree.sepsAt 0) := hsp0 ▸ hfIn
  let reg1 := Function.update reg rNull .nil
  have hst1 : (Step.clear rNull).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    simp [Step.exec, Store.put, reg1]
  rcases mem_interleave_cases ((tree.nodesAt 0).map NTree.inOrder) (tree.sepsAt 0) hlen0 hfInt with
      ⟨i, hiM, hfLeaf⟩ | ⟨i, hiS, hfSep⟩
  · -- Case 1: `f` lives directly in height-0 bottom leaf `(tree.nodesAt 0)[i]`!
    have hi : i < (tree.nodesAt 0).length := by simpa using hiM
    rw [List.getElem_map] at hfLeaf
    let leaf : NTree 0 := (tree.nodesAt 0)[i]'hi
    obtain ⟨p, hpSt, _, _⟩ := tree.nodesAt_stored 0 tree.rootAddr (Nat.zero_le H) ctx.hnodes leaf (List.getElem_mem hi)
    obtain ⟨rL, hlL, _, _, _, _, hc0L, _, hitsL⟩ := leaf.node_row_stored hpSt
    obtain ⟨rF, hlF, hpF, _⟩ := hitsL f hfLeaf
    let reg2 := Function.update reg1 reg5 (.ptr leaf.addr)
    let reg3 := Function.update reg2 reg19 .nil
    let reg4' := Function.update reg3 reg4 (.ptr leaf.addr)
    have hst2 : (Step.read rItem parentField reg5).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
      have h := Step.exec_read rItem parentField reg5 (s := ⟨reg1, owned ∪ frame⟩)
        (by dsimp only [reg1]; eval_upd; exact hregI) (lookup_union_owned hlF)
      rw [Store.put, hpF] at h; exact h
    have hst3 : (Step.read reg5 child0Field reg19).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
      have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg2, owned ∪ frame⟩)
        (by dsimp only [reg2]; eval_upd; rfl) (lookup_union_owned hlL)
      rw [Store.put, hc0L rfl] at h; exact h
    have hst4 : (Step.ifEq reg19 rNull .skip
        (Step.seqList [.read rItem prevField reg19, .read reg19 parentField reg5])).exec
        ⟨reg3, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ :=
      Step.exec_ifEq_true (by dsimp only [reg3, reg2, reg1]; eval_upd) rfl
    have hst5 : (Step.copy reg5 reg4).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
      have h5 : reg3 reg5 = .ptr leaf.addr := by dsimp only [reg3, reg2]; eval_upd
      simp [Step.exec, Store.put, h5, reg4']
    refine ⟨idx, i, reg4', Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 (Step.exec_seq hst4 hst5))),
      by simp [Nat.dist],
      ⟨Nat.zero_le H, hi, hidx, hfLeaf,
        by dsimp only [reg4', reg3, reg2, reg1]; eval_upd,
        by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hregK,
        by dsimp only [reg4', reg3, reg2]; eval_upd; rfl,
        by dsimp only [reg4']; eval_upd; rfl⟩⟩
  · -- Case 2: `f = (tree.sepsAt 0)[i]` is an internal separator; its predecessor `prv` is `((tree.nodesAt 0)[i]).lastItem`!
    have hi1 : i + 1 < (tree.nodesAt 0).length := by
      have := tree.nodesAt_length_eq 0 (Nat.zero_le H); omega
    have hi : i < (tree.nodesAt 0).length := by omega
    let leaf : NTree 0 := (tree.nodesAt 0)[i]'hi
    have hsplit := tree.inOrder_split_pair (Nat.zero_le H) hi1
    have hleafNe : leaf.items ≠ [] := fun e => by have := leaf.hlo; simp [e] at this
    let prv : Item := leaf.lastItem
    have hleafSp : leaf.inOrder = leaf.items.dropLast ++ [prv] :=
      (List.dropLast_append_getLast hleafNe).symm
    let preF := tree.leftOfAt 0 i ++ leaf.items.dropLast
    have hinSp : tree.inOrder = preF ++ [prv, f] ++ (((tree.nodesAt 0)[i + 1]'hi1).inOrder ++ tree.rightOfAt 0 (i + 1)) := by
      have h1 : tree.inOrder = (tree.leftOfAt 0 i ++ leaf.inOrder) ++ [f] ++
          (((tree.nodesAt 0)[i + 1]'hi1).inOrder ++ tree.rightOfAt 0 (i + 1)) := by
        simpa [leaf, hfSep, List.append_assoc] using hsplit
      rw [h1, hleafSp]; simp [preF, List.append_assoc]
    -- Show `idx = preF.length + 1`, so `idx' = preF.length` has `Nat.dist idx' idx = 1` and `tree.inOrder[idx'] = prv`!
    have hfAt : preF.length + 1 < tree.inOrder.length := by rw [hinSp]; simp
    have hgetF : tree.inOrder[preF.length + 1]'hfAt = f := by
      have h1 : tree.inOrder[preF.length + 1]? = some f := by
        rw [hinSp, List.append_assoc preF, List.getElem?_append_right (by omega)]; simp
      exact Option.some.inj ((List.getElem?_eq_getElem hfAt).symm.trans h1)
    have hidxEq : idx = preF.length + 1 :=
      (List.Nodup.getElem_inj_iff hndIn).mp (by change f = tree.inOrder[preF.length + 1]'hfAt; exact hgetF.symm)
    have hprvAt : preF.length < tree.inOrder.length := by omega
    have hgetPrv : tree.inOrder[preF.length]'hprvAt = prv := by
      have h1 : tree.inOrder[preF.length]? = some prv := by
        rw [hinSp, List.append_assoc preF, List.getElem?_append_right le_rfl]; simp
      exact Option.some.inj ((List.getElem?_eq_getElem hprvAt).symm.trans h1)
    -- Locate `f` in `tree` via `tree.locateItem f hfIn` (must be internal since `f` is disjoint from every leaf!)
    have hfHost : ∃ (ndAddr : ℕ) (rF rNd : Record),
        owned.lookup f.addr = some rF ∧ rF parentField = .ptr ndAddr ∧
        owned.lookup ndAddr = some rNd ∧ rNd child0Field ≠ .nil := by
      match tree.locateItem f hfIn with
      | .bottom ctxB leafB lB rB hplugB hleafB =>
          -- Impossible: `leafB` is in `tree.nodesAt 0`, so `f ∈ leafB.items`, contradicting `hndIn` + `hinSp`!
          exfalso
          have hmemB : leafB.addr ∈ tree.levelAt 0 := by
            rw [← hplugB, ctxB.plug_levelAt_le leafB le_rfl]; simp [NTree.levelAt]
          rw [← tree.nodesAt_map_rootAddr 0 (Nat.zero_le H), List.mem_map] at hmemB
          obtain ⟨w, hwIn, hwAddr⟩ := hmemB
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwIn
          have hspB := tree.inOrder_split_at (Nat.zero_le H) hj
          -- `leafB` and `(tree.nodesAt 0)[j]` have same `rootAddr`, so same items!
          have hnodesB : (ctxB.plug leafB).NodesStored owned (ctxB.rootOf leafB.rootAddr) := by
            have hr := ctxB.plug_rootAddr leafB; rw [← hr, hplugB]; exact ctx.hnodes
          obtain ⟨_, ⟨⟨rB, hlB, _⟩, hitsB⟩⟩ := (NPath.NodesStored_plug owned ctxB leafB).mp hnodesB
          obtain ⟨pW, hpW, _, _⟩ := tree.nodesAt_stored 0 tree.rootAddr (Nat.zero_le H) ctx.hnodes _ (List.getElem_mem hj)
          obtain ⟨rW, hlW, _, hi0W, hi1W, hi2W, _, _, _⟩ := ((tree.nodesAt 0)[j]'hj).node_row_stored hpW
          have hBIn : f ∈ leafB.items := by rw [hleafB]; simp
          -- Even simpler: `f.addr` appears in `rF parentField = .ptr leafB.addr` while `rW` has same `item0..2` as `rB`!
          obtain ⟨rFB, hlFB, hpFB, _⟩ := hitsB f hBIn
          have hreqR : rW = rB := Option.some.inj (hlW.symm.trans (by rw [hwAddr]; exact hlB))
          -- So `f.addr ∈ ((tree.nodesAt 0)[j]).items.map Item.addr`!
          have hfInW : f.addr ∈ ((tree.nodesAt 0)[j]'hj).inOrder.map Item.addr := by
            have h1 : ∃ k < 3, optPtr (leafB.items[k]?.map Item.addr) = .ptr f.addr := by
              obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hBIn
              have hhiB := leafB.hhi
              exact ⟨k, by omega, by rw [List.getElem?_eq_getElem hk, Option.map_some, hgk]; rfl⟩
            obtain ⟨k, hk3, hopt⟩ := h1
            have hiB := ((NPath.NodesStored_plug owned ctxB leafB).mp hnodesB).2.1
            obtain ⟨rB', hlB', _, _, _, _, _, hi0B, hi1B, hi2B⟩ := hiB
            have hrb' : rB' = rB := Option.some.inj (hlB'.symm.trans hlB)
            subst hrb'
            have hoptW : optPtr (((tree.nodesAt 0)[j]'hj).nodeItems[k]?.map Item.addr) = .ptr f.addr := by
              interval_cases k
              · rw [← hi0W, hreqR, hi0B]; exact hopt
              · rw [← hi1W, hreqR, hi1B]; exact hopt
              · rw [← hi2W, hreqR, hi2B]; exact hopt
            cases hg : ((tree.nodesAt 0)[j]'hj).nodeItems[k]? with
            | none => simp [hg, optPtr] at hoptW
            | some it' =>
                simp only [hg, Option.map_some, optPtr, Word.ptr.injEq] at hoptW
                have hmemIt : it' ∈ ((tree.nodesAt 0)[j]'hj).inOrder := List.mem_of_getElem? hg
                exact List.mem_map.mpr ⟨it', hmemIt, hoptW⟩
          -- Now `f.addr` appears BOTH inside `((tree.nodesAt 0)[j]).inOrder` AND as `(tree.sepsAt 0)[i]`!
          have hndAddrs : (tree.inOrder.map Item.addr).Nodup := (List.nodup_append.mp ctx.hnd).1
          -- `j ≤ i` or `j > i`: in either case `f.addr` appears twice in `interleave ((nodesAt 0).map (map addr inOrder)) (sepsAt 0.map addr)`!
          have hcnt : ∀ (cs : List (List ℕ)) (its : List ℕ) (a : ℕ), cs.length = its.length + 1 →
              (interleave cs its).count a = (cs.map (List.count a)).sum + its.count a := by
            intro cs; induction cs with
            | nil => intro its _ hl; simp at hl
            | cons c0 cs' ih =>
                intro its a hl; cases its with
                | nil =>
                    have : cs' = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                    subst this; simp [interleave]
                | cons i0 its' =>
                    simp only [interleave, List.count_append, List.count_cons, List.count_nil,
                      List.map_cons, List.sum_cons, ih its' a (by simpa using hl)]
                    omega
          have hmapInt : ∀ (cs : List (List Item)) (its : List Item), cs.length = its.length + 1 →
              (interleave cs its).map Item.addr = interleave (cs.map (List.map Item.addr)) (its.map Item.addr) := by
            intro cs; induction cs with
            | nil => intro its hl; simp at hl
            | cons c0 cs' ih =>
                intro its hl; cases its with
                | nil =>
                    have : cs' = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                    subst this; simp [interleave]
                | cons i0 its' => simp [interleave, ih its' (by simpa using hl)]
          have hle1 : (tree.inOrder.map Item.addr).count f.addr ≤ 1 := List.nodup_iff_count_le_one.mp hndAddrs f.addr
          rw [hsp0, hmapInt _ _ hlen0, hcnt _ _ _ (by simp only [List.length_map]; exact tree.nodesAt_length_eq 0 (Nat.zero_le H))] at hle1
          have hge1 : 1 ≤ ((tree.sepsAt 0).map Item.addr).count f.addr :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨f, hfSep ▸ List.getElem_mem hiS, rfl⟩)
          have hge2 : 1 ≤ ((((tree.nodesAt 0).map NTree.inOrder).map (List.map Item.addr)).map (List.count f.addr)).sum := by
            have hmemCnt : (((tree.nodesAt 0)[j]'hj).inOrder.map Item.addr).count f.addr ∈
                (((tree.nodesAt 0).map NTree.inOrder).map (List.map Item.addr)).map (List.count f.addr) := by
              simp only [List.mem_map]
              exact ⟨((tree.nodesAt 0)[j]'hj).inOrder.map Item.addr,
                ⟨((tree.nodesAt 0)[j]'hj).inOrder, ⟨(tree.nodesAt 0)[j]'hj, List.getElem_mem hj, rfl⟩, rfl⟩, rfl⟩
            have hpos := List.count_pos_iff.mpr hfInW
            exact le_trans hpos (List.le_sum_of_mem hmemCnt)
          omega
      | .internal ctxI nd lIts rIts lCs cL cR rCs hplugI hitsI hcsI _ _ =>
          have hnodesI : (ctxI.plug nd).NodesStored owned (ctxI.rootOf nd.rootAddr) := by
            have hr := ctxI.plug_rootAddr nd; rw [← hr, hplugI]; exact ctx.hnodes
          obtain ⟨_, hndSt⟩ := (NPath.NodesStored_plug owned ctxI nd).mp hnodesI
          obtain ⟨rNd, hlNd, _, _, _, _, _, hc0Ne, hitsNd⟩ := nd.node_row_stored hndSt
          obtain ⟨rF, hlF, hpF, _⟩ := hitsNd f (by change f ∈ nd.items; rw [hitsI]; simp)
          exact ⟨nd.addr, rF, rNd, hlF, hpF, hlNd, hc0Ne _ rfl⟩
    obtain ⟨ndAddr, rF, rNd, hlF, hpF, hlNd, hc0Ne⟩ := hfHost
    -- Read `f.prevField = .ptr prv.addr` from `ctx.hdllI`!
    have hrFPrev : rF prevField = .ptr prv.addr := by
      have hidxM : preF.length + 1 < (tree.inOrder.map Item.addr).length := by simpa using hfAt
      obtain ⟨rx, hlx, hpx, _⟩ := ctx.hdllI (preF.length + 1) hidxM
      rw [List.getElem_map, hgetF] at hlx
      have hreq : rx = rF := Option.some.inj (hlx.symm.trans hlF)
      rw [← hreq, hpx, List.getElem?_eq_getElem (by omega), List.getElem_map]
      simp only [Nat.add_sub_cancel, hgetPrv]; rfl
    -- Read `prv.parentField = .ptr leaf.addr`!
    obtain ⟨rPrv, hlPrv, hpPrv, _⟩ := nodesAt_item_stored ctx (Nat.zero_le H) hi (List.getLast_mem hleafNe)
    let reg2 := Function.update reg1 reg5 (.ptr ndAddr)
    let reg3 := Function.update reg2 reg19 (rNd child0Field)
    let reg4a := Function.update reg3 reg19 (.ptr prv.addr)
    let reg5a := Function.update reg4a reg5 (.ptr leaf.addr)
    let regF := Function.update reg5a reg4 (.ptr leaf.addr)
    have hst2 : (Step.read rItem parentField reg5).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
      have h := Step.exec_read rItem parentField reg5 (s := ⟨reg1, owned ∪ frame⟩)
        (by dsimp only [reg1]; eval_upd; exact hregI) (lookup_union_owned hlF)
      rw [Store.put, hpF] at h; exact h
    have hst3 : (Step.read reg5 child0Field reg19).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
      have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg2, owned ∪ frame⟩)
        (by dsimp only [reg2]; eval_upd) (lookup_union_owned hlNd)
      rw [Store.put] at h; exact h
    have hst4a : (Step.read rItem prevField reg19).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4a, owned ∪ frame⟩ := by
      have h := Step.exec_read rItem prevField reg19 (s := ⟨reg3, owned ∪ frame⟩)
        (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregI) (lookup_union_owned hlF)
      rw [Store.put, hrFPrev] at h; exact h
    have hst4b : (Step.read reg19 parentField reg5).exec ⟨reg4a, owned ∪ frame⟩ = some ⟨reg5a, owned ∪ frame⟩ := by
      have h := Step.exec_read reg19 parentField reg5 (s := ⟨reg4a, owned ∪ frame⟩)
        (by dsimp only [reg4a]; eval_upd; rfl) (lookup_union_owned hlPrv)
      rw [Store.put, hpPrv] at h; exact h
    have hst4 : (Step.ifEq reg19 rNull .skip (Step.seqList [.read rItem prevField reg19, .read reg19 parentField reg5])).exec
        ⟨reg3, owned ∪ frame⟩ = some ⟨reg5a, owned ∪ frame⟩ :=
      Step.exec_ifEq_false (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hc0Ne) (Step.exec_seq hst4a hst4b)
    have hst5 : (Step.copy reg5 reg4).exec ⟨reg5a, owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
      have h5 : reg5a reg5 = .ptr leaf.addr := by dsimp only [reg5a]; eval_upd
      simp [Step.exec, Store.put, h5, regF]
    refine ⟨preF.length, i, regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 (Step.exec_seq hst4 hst5))),
      by rw [hidxEq]; simp [Nat.dist],
      ⟨Nat.zero_le H, hi, hprvAt, hgetPrv ▸ List.getLast_mem hleafNe,
        by dsimp only [regF, reg5a, reg4a, reg3, reg2, reg1]; eval_upd,
        by dsimp only [regF, reg5a, reg4a, reg3, reg2, reg1]; eval_upd; exact hregK,
        by dsimp only [regF, reg5a]; eval_upd; rfl,
        by dsimp only [regF]; eval_upd; rfl⟩⟩

/-- Key ascent size-bound helper (right neighbor): if `u = (tree.nodesAt h)[i]` contains
`tree.inOrder[idx']` and `next(u).firstItem.key < x`, then `2^h ≤ Nat.dist idx' (predIdx tree.inOrder x)`! -/
theorem ascent_right_dist_ge {H h i idx' : ℕ} {tree : NTree H} {owned : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) (hle : h ≤ H) (hi : i + 1 < (tree.nodesAt h).length)
    (hidx' : idx' < tree.inOrder.length)
    (hmem : tree.inOrder[idx']'hidx' ∈ ((tree.nodesAt h)[i]'(by omega)).inOrder)
    (hlt : ((tree.nodesAt h)[i + 1]'hi).firstItem.key < x) :
    2 ^ h ≤ Nat.dist idx' (predIdx tree.inOrder x) := by
  have hndIn : tree.inOrder.Nodup := List.Nodup.of_map Item.addr (List.nodup_append.mp ctx.hnd).1
  let u := (tree.nodesAt h)[i]'(by omega)
  let v := (tree.nodesAt h)[i + 1]'hi
  have hsep : i < (tree.sepsAt h).length := by have := tree.nodesAt_length_eq h hle; omega
  let sep := (tree.sepsAt h)[i]'hsep
  have hsp := tree.inOrder_split_pair hle hi
  -- `idx' < (tree.leftOfAt h i ++ u.inOrder).length`!
  have hidxLt : idx' < (tree.leftOfAt h i ++ u.inOrder).length := by
    let f' := tree.inOrder[idx']'hidx'
    obtain ⟨a, b, hab⟩ := List.append_of_mem (show f' ∈ u.inOrder from hmem)
    have hsp1 := tree.inOrder_split_at hle (by omega : i < (tree.nodesAt h).length)
    have h1 : tree.inOrder = (tree.leftOfAt h i ++ a) ++ [f'] ++ (b ++ tree.rightOfAt h i) := by
      change tree.inOrder = tree.leftOfAt h i ++ u.inOrder ++ tree.rightOfAt h i at hsp1
      rw [hsp1, hab]; simp [List.append_assoc]
    have hpos : (tree.leftOfAt h i ++ a).length < tree.inOrder.length := by rw [h1]; simp
    have hget : tree.inOrder[(tree.leftOfAt h i ++ a).length]'hpos = f' := by
      have hg : tree.inOrder[(tree.leftOfAt h i ++ a).length]? = some f' := by
        rw [h1, List.append_assoc (tree.leftOfAt h i ++ a), List.getElem?_append_right le_rfl]; simp
      exact Option.some.inj ((List.getElem?_eq_getElem hpos).symm.trans hg)
    have heq : idx' = (tree.leftOfAt h i ++ a).length := (List.Nodup.getElem_inj_iff hndIn).mp hget.symm
    rw [heq, hab]; simp
  -- Extract prefix `mid` of `v.inOrder` up to and including `v.firstItem` with `2^h ≤ mid.length`!
  have hmid : ∃ (mid tail : List Item) (hne : mid ≠ []), v.inOrder = mid ++ tail ∧ 2 ^ h ≤ mid.length ∧
      mid.getLast hne = v.firstItem := by
    cases h with
    | zero =>
        cases hv : v.items with
        | nil => have := v.hlo; simp [hv] at this
        | cons a0 ar =>
            refine ⟨[a0], ar, by simp, by change v.items = _; rw [hv]; rfl, by simp, ?_⟩
            change a0 = v.items[0]'(by have := v.hlo; omega); simp [hv]
    | succ k =>
        cases hvC : v.children with
        | nil => have := v.hlen; simp [hvC] at this
        | cons c0 cs =>
            cases hvI : v.items with
            | nil => have := v.hlo; simp [hvI] at this
            | cons a0 ar =>
                have hcsNe : cs ≠ [] := fun e => by have := v.hlen; rw [hvC, hvI, e] at this; simp at this
                cases hcs : cs with
                | nil => exact (hcsNe hcs).elim
                | cons c1 cs' =>
                    have hvIn : v.inOrder = (c0.inOrder ++ [a0]) ++ interleave ((c1 :: cs').map NTree.inOrder) ar := by
                      change interleave (v.children.map NTree.inOrder) v.items = _
                      rw [hvC, hvI, hcs]; simp [interleave, List.append_assoc]
                    have hge := c0.inOrder_length_ge
                    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
                    refine ⟨c0.inOrder ++ [a0], interleave ((c1 :: cs').map NTree.inOrder) ar, by simp, hvIn,
                      by simp; omega, ?_⟩
                    simp only [List.getLast_append_singleton]
                    change a0 = v.items[0]'(by have := v.hlo; omega); simp [hvI]
  obtain ⟨mid, tail, hmidNe, hvEq, hmidGe, hmidLast⟩ := hmid
  have hallLe : ∀ it ∈ mid, it.key ≤ x := by
    intro it hit
    have hspM : tree.inOrder = (tree.leftOfAt h i ++ u.inOrder ++ [sep]) ++ mid ++ (tail ++ tree.rightOfAt h (i + 1)) := by
      change tree.inOrder = tree.leftOfAt h i ++ u.inOrder ++ [sep] ++ v.inOrder ++ tree.rightOfAt h (i + 1) at hsp
      rw [hsp, hvEq]; simp [List.append_assoc]
    have hpwM : List.Pairwise (· < ·) (mid.map Item.key) := by
      have hp := ctx.hsorted; rw [hspM] at hp; simp only [List.map_append] at hp
      exact (List.pairwise_append.mp (List.pairwise_append.mp hp).1).2.1
    have hmidSp : mid = mid.dropLast ++ [v.firstItem] := by
      rw [← hmidLast]; exact (List.dropLast_append_getLast hmidNe).symm
    rw [hmidSp] at hit hpwM
    rcases List.mem_append.mp hit with hL | hR
    · have hlt2 := pairwise_lt_append_left (l2 := []) (by simpa using hpwM) it hL
      exact le_of_lt (lt_trans hlt2 hlt)
    · rw [List.mem_singleton.mp hR]; exact le_of_lt hlt
  have hgePred := predIdx_ge_of_mem_lt ctx.hsorted
    (pre := tree.leftOfAt h i ++ u.inOrder ++ [sep]) (mid := mid) (suf := tail ++ tree.rightOfAt h (i + 1))
    (by change tree.inOrder = tree.leftOfAt h i ++ u.inOrder ++ [sep] ++ v.inOrder ++ tree.rightOfAt h (i + 1) at hsp
        rw [hsp, hvEq]; simp [List.append_assoc])
    hallLe hmidNe
  simp only [List.length_append, List.length_singleton] at hgePred hidxLt
  have hdist : predIdx tree.inOrder x - idx' ≤ Nat.dist idx' (predIdx tree.inOrder x) := by
    unfold Nat.dist; omega
  omega

/-- Key ascent size-bound helper (left neighbor): if `u = (tree.nodesAt h)[i]` contains
`tree.inOrder[idx']` and `x < prev(u).lastItem.key`, then `2^h ≤ Nat.dist idx' (predIdx tree.inOrder x)`! -/
theorem ascent_left_dist_ge {H h i idx' : ℕ} {tree : NTree H} {owned : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) (hle : h ≤ H) (hpos : 0 < i) (hi : i < (tree.nodesAt h).length)
    (hidx' : idx' < tree.inOrder.length)
    (hmem : tree.inOrder[idx']'hidx' ∈ ((tree.nodesAt h)[i]'hi).inOrder)
    (hlt : x < ((tree.nodesAt h)[i - 1]'(by omega)).lastItem.key) :
    2 ^ h ≤ Nat.dist idx' (predIdx tree.inOrder x) := by
  have hndIn : tree.inOrder.Nodup := List.Nodup.of_map Item.addr (List.nodup_append.mp ctx.hnd).1
  let v := (tree.nodesAt h)[i - 1]'(by omega)
  let u := (tree.nodesAt h)[i]'hi
  have hi1 : (i - 1) + 1 < (tree.nodesAt h).length := by omega
  have hsep : i - 1 < (tree.sepsAt h).length := by have := tree.nodesAt_length_eq h hle; omega
  let sep := (tree.sepsAt h)[i - 1]'hsep
  have hsp := tree.inOrder_split_pair hle hi1
  have hidxGe : (tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep]).length ≤ idx' := by
    let f' := tree.inOrder[idx']'hidx'
    obtain ⟨a, b, hab⟩ := List.append_of_mem (show f' ∈ u.inOrder from hmem)
    have h1 : tree.inOrder = (tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ a) ++
        [f'] ++ (b ++ tree.rightOfAt h i) := by
      have hsp' : tree.inOrder = tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ u.inOrder ++ tree.rightOfAt h i := by
        simpa [v, u, sep, Nat.sub_add_cancel hpos] using hsp
      rw [hsp', hab]; simp [List.append_assoc]
    have hposI : (tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ a).length < tree.inOrder.length := by rw [h1]; simp
    have hget : tree.inOrder[(tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ a).length]'hposI = f' := by
      have hg : tree.inOrder[(tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ a).length]? = some f' := by
        rw [h1, List.append_assoc (tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ a), List.getElem?_append_right le_rfl]; simp
      exact Option.some.inj ((List.getElem?_eq_getElem hposI).symm.trans hg)
    have heq : idx' = (tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ a).length :=
      (List.Nodup.getElem_inj_iff hndIn).mp hget.symm
    rw [heq]; simp
  -- Extract suffix `mid` of `v.inOrder` starting at `v.lastItem` with `2^h ≤ mid.length`!
  have hmid : ∃ (front mid : List Item) (hne : mid ≠ []), v.inOrder = front ++ mid ∧ 2 ^ h ≤ mid.length ∧
      mid.head hne = v.lastItem := by
    cases h with
    | zero =>
        have hvNe : v.items ≠ [] := fun e => by have := v.hlo; simp [e] at this
        refine ⟨v.items.dropLast, [v.lastItem], by simp, ?_, by simp, rfl⟩
        change v.items = v.items.dropLast ++ [v.items.getLast hvNe]
        exact (List.dropLast_append_getLast hvNe).symm
    | succ k =>
        have hvINe : v.items ≠ [] := fun e => by have := v.hlo; simp [e] at this
        have hvCNe : v.children ≠ [] := fun e => by have := v.hlen; simp [e] at this
        let aL := v.items.getLast hvINe
        let cL := v.children.getLast hvCNe
        have hI : v.items = v.items.dropLast ++ [aL] := (List.dropLast_append_getLast hvINe).symm
        have hC : v.children = v.children.dropLast ++ [cL] := (List.dropLast_append_getLast hvCNe).symm
        have hvIn : v.inOrder = interleave (v.children.dropLast.map NTree.inOrder) v.items.dropLast ++ ([aL] ++ cL.inOrder) := by
          change interleave (v.children.map NTree.inOrder) v.items = _
          have htl : (v.children.dropLast.map NTree.inOrder).length = v.items.dropLast.length + 1 := by
            simp [List.length_dropLast]; have := v.hlen; have := v.hlo; omega
          have hcat : ∀ (cs : List (List Item)) (its : List Item) (c : List Item) (a : Item),
              cs.length = its.length + 1 →
              interleave (cs ++ [c]) (its ++ [a]) = interleave cs its ++ ([a] ++ c) := by
            intro cs; induction cs with
            | nil => intro its _ _ hl; simp at hl
            | cons c0 cs' ih =>
                intro its c a hl; cases cs' with
                | nil =>
                    have hits0 : its = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                    subst hits0; simp [interleave, List.append_assoc]
                | cons c1 cs'' =>
                    cases its with
                    | nil => simp at hl
                    | cons i0 its' =>
                        have hih := ih its' c a (by simpa using hl)
                        simp only [List.cons_append, interleave] at hih ⊢
                        rw [hih]; simp [List.append_assoc]
          conv_lhs => rw [hC, hI, List.map_append, List.map_singleton]
          exact hcat _ _ _ _ htl
        have hge := cL.inOrder_length_ge
        have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        exact ⟨interleave (v.children.dropLast.map NTree.inOrder) v.items.dropLast, [aL] ++ cL.inOrder,
          by simp, hvIn, by simp; omega, rfl⟩
  obtain ⟨front, mid, hmidNe, hvEq, hmidGe, hmidHead⟩ := hmid
  have hspM : tree.inOrder = (tree.leftOfAt h (i - 1) ++ front) ++ mid ++ ([sep] ++ u.inOrder ++ tree.rightOfAt h i) := by
    have hsp' : tree.inOrder = tree.leftOfAt h (i - 1) ++ v.inOrder ++ [sep] ++ u.inOrder ++ tree.rightOfAt h i := by
      simpa [v, u, sep, Nat.sub_add_cancel hpos] using hsp
    rw [hsp', hvEq]; simp [List.append_assoc]
  have hallGt : ∀ it ∈ mid, x < it.key := by
    intro it hit
    have hpwM : List.Pairwise (· < ·) (mid.map Item.key) := by
      have hp := ctx.hsorted; rw [hspM] at hp; simp only [List.map_append] at hp
      exact (List.pairwise_append.mp (List.pairwise_append.mp hp).1).2.1
    have hmidSp : mid = [v.lastItem] ++ mid.tail := by
      rw [← hmidHead]; simp [List.cons_head_tail hmidNe]
    rw [hmidSp] at hit hpwM
    rcases List.mem_append.mp hit with hL | hR
    · rw [List.mem_singleton.mp hL]; exact hlt
    · exact lt_trans hlt (pairwise_lt_append_right (l1 := []) (by simpa using hpwM) it hR)
  have hlePred := predIdx_le_of_mem_gt ctx.hsorted hspM hallGt hmidNe
  have hvLen : v.inOrder.length = front.length + mid.length := by rw [hvEq, List.length_append]
  simp only [List.length_append, List.length_singleton] at hidxGe hlePred
  have hdist : idx' - predIdx tree.inOrder x ≤ Nat.dist idx' (predIdx tree.inOrder x) := by
    unfold Nat.dist; omega
  omega

/-- Helper: ascending from `u = (tree.nodesAt h)[i]` to its parent `w = (tree.nodesAt (h + 1))[j]`
(valid whenever `h < H`) preserves `f' ∈ w.inOrder`! -/
theorem nodesAt_ascend_parent {H h i idx' : ℕ} {tree : NTree H} {owned : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) (hltH : h < H) (hi : i < (tree.nodesAt h).length)
    (hidx' : idx' < tree.inOrder.length)
    (hmem : tree.inOrder[idx']'hidx' ∈ ((tree.nodesAt h)[i]'hi).inOrder)
    {row : Record} (hl : owned.lookup ((tree.nodesAt h)[i]'hi).rootAddr = some row) :
    ∃ (j : ℕ) (hj : j < (tree.nodesAt (h + 1)).length),
      row parentField = .ptr ((tree.nodesAt (h + 1))[j]'hj).rootAddr ∧
      tree.inOrder[idx']'hidx' ∈ ((tree.nodesAt (h + 1))[j]'hj).inOrder := by
  let u := (tree.nodesAt h)[i]'hi
  obtain ⟨p, hpSt, _, hpPar⟩ := tree.nodesAt_stored h tree.rootAddr (by omega) ctx.hnodes u (List.getElem_mem hi)
  obtain ⟨row', hl', hp', _, _, _, _, _, _⟩ := u.node_row_stored hpSt
  have hreq : row' = row := Option.some.inj (hl'.symm.trans hl)
  subst hreq
  obtain ⟨w, hwIn, hpw, lCs, rCs, hwCh⟩ := hpPar hltH
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwIn
  refine ⟨j, hj, hp'.trans (by rw [hpw]), ?_⟩
  have hmemC : u ∈ ((tree.nodesAt (h + 1))[j]'hj).children := by rw [hwCh]; simp
  -- `u ∈ w.children → u.inOrder ⊆ w.inOrder`!
  have hsub : ∀ (cs : List (List Item)) (its : List Item) (c : List Item),
      cs.length = its.length + 1 → c ∈ cs → ∀ z ∈ c, z ∈ interleave cs its := by
    intro cs; induction cs with
    | nil => intro _ _ hl _; simp at hl
    | cons c0 cs' ih =>
        intro its c hl hc z hz
        cases its with
        | nil =>
            have : cs' = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
            subst this; simp only [List.mem_singleton] at hc; subst hc; simpa [interleave] using hz
        | cons i0 its' =>
            simp only [interleave, List.mem_append, List.mem_singleton]
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact .inl (.inl hz)
            · exact .inr (ih its' c (by simpa using hl) hc' z hz)
  exact hsub _ _ u.inOrder (by simp [((tree.nodesAt (h + 1))[j]'hj).hlen]) (List.mem_map.mpr ⟨u, hmemC, rfl⟩) _ hmem

/-- Phase 1 single-step execution: either brackets at `(h, i)` (`BracketInv`), or ascends to
`(h + 1, j)` with certified exponential distance bound `2^h ≤ Nat.dist idx' (predIdx tree.inOrder x)`! -/
theorem searchAscendStep_exec {H h i idx' : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg : Fin R → Word}
    (ctx : SearchCtx tree owned x) (hinv : AscendInv tree x idx' h i reg) :
    ∃ reg',
      searchAscendStep.exec ⟨reg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
      (BracketInv tree x h i reg' ∨
        (∃ j, AscendInv tree x idx' (h + 1) j reg' ∧ 2 ^ h ≤ Nat.dist idx' (predIdx tree.inOrder x))) := by
  have hle := hinv.hle
  have hi := hinv.hi
  let u := (tree.nodesAt h)[i]'hi
  obtain ⟨p, hpSt, _, _⟩ := tree.nodesAt_stored h tree.rootAddr hinv.hle ctx.hnodes u (List.getElem_mem hinv.hi)
  obtain ⟨rU, hlU, _, _, _, _, _, _, _⟩ := u.node_row_stored hpSt
  obtain ⟨hprevU, hnextU⟩ := nodesAt_dll_fields ctx hinv.hle hinv.hi hlU
  have hndLev := nodesAt_rootAddr_nodup ctx hinv.hle
  -- Helper for `checkLeftOrStopStep` (called when `next` is nil or `x ≤ next.item0.key`)!
  have hleftCheck : ∀ (rg : Fin R → Word),
      rg rNull = .nil → rg rKey = .scalar x → rg reg5 = .ptr u.rootAddr →
      (∀ hnext : i + 1 < (tree.nodesAt h).length, x ≤ ((tree.nodesAt h)[i + 1]'hnext).firstItem.key) →
      ∃ reg',
        checkLeftOrStopStep.exec ⟨rg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
        (BracketInv tree x h i reg' ∨
          (∃ j, AscendInv tree x idx' (h + 1) j reg' ∧ 2 ^ h ≤ Nat.dist idx' (predIdx tree.inOrder x))) := by
    intro rg hrgNull hrgKey hrg5 hrightOk
    let prevA := if h0 : i = 0 then u.rootAddr else ((tree.nodesAt h)[i - 1]'(by omega)).rootAddr
    let rg1 := Function.update rg reg7 (.ptr prevA)
    have hstP : (Step.read reg5 prevField reg7).exec ⟨rg, owned ∪ frame⟩ = some ⟨rg1, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg5 prevField reg7 (s := ⟨rg, owned ∪ frame⟩) hrg5 (lookup_union_owned hlU)
      rw [Store.put, hprevU] at h0; exact h0
    by_cases h0 : i = 0
    · have hEq : rg1 reg7 = rg1 reg5 := by dsimp only [rg1, prevA]; eval_upd; rw [hrg5]; simp [h0]
      let rgF := Function.update rg1 reg4 .nil
      refine ⟨rgF, Step.exec_seq hstP (Step.exec_ifEq_true hEq (by simp [Step.exec, Store.put, rgF])),
        .inl ⟨hinv.hle, hinv.hi, by dsimp only [rgF, rg1]; eval_upd; exact hrgNull,
          by dsimp only [rgF, rg1]; eval_upd; exact hrgKey,
          by dsimp only [rgF]; eval_upd,
          by dsimp only [rgF, rg1]; eval_upd; exact hrg5,
          fun hpos => by omega, hrightOk⟩⟩
    · have hpos : 0 < i := by omega
      let prevN := (tree.nodesAt h)[i - 1]'(by omega)
      have hprevNe : prevN.rootAddr ≠ u.rootAddr := by
        intro eq
        have h1 : ((tree.nodesAt h).map NTree.rootAddr)[i - 1]'(by simp; omega) =
            ((tree.nodesAt h).map NTree.rootAddr)[i]'(by simpa using hinv.hi) := by
          simp only [List.getElem_map]; exact eq
        have h2 := (List.Nodup.getElem_inj_iff hndLev).mp h1
        omega
      have hNe : rg1 reg7 ≠ rg1 reg5 := by
        dsimp only [rg1, prevA]; eval_upd; rw [hrg5]; simp only [h0, ↓reduceDIte]
        exact fun e => hprevNe (Word.ptr.inj e)
      obtain ⟨pPrv, hpPrvSt, _, _⟩ := tree.nodesAt_stored h tree.rootAddr hinv.hle ctx.hnodes prevN (List.getElem_mem _)
      have hstLast := readLastItemStep_exec (rNode := reg7) (rDst := reg8) (reg := rg1) (frame := frame)
        (by decide) (by decide) (by dsimp only [rg1, prevA]; eval_upd; simp [h0]; rfl)
        (by dsimp only [rg1]; eval_upd; exact hrgNull) hpPrvSt
      let rg2 := Function.update rg1 reg8 (.ptr prevN.lastItem.addr)
      obtain ⟨rIt, hlIt, _, _, _, _, _, hloIt, _, _⟩ :=
        nodesAt_item_stored ctx hinv.hle (by omega : i - 1 < (tree.nodesAt h).length)
          (by change prevN.lastItem ∈ prevN.nodeItems
              have hne : prevN.nodeItems ≠ [] := fun e => by have := prevN.nodeItems_bounds.1; simp [e] at this
              have hgl := prevN.lastItem_eq_getLast
              rw [List.getLast?_eq_getLast_of_ne_nil hne] at hgl
              rw [← Option.some.inj hgl]; exact List.getLast_mem hne)
      let rg3 := Function.update rg2 reg9 (.scalar prevN.lastItem.key)
      have hstK : (Step.read reg8 lowField reg9).exec ⟨rg2, owned ∪ frame⟩ = some ⟨rg3, owned ∪ frame⟩ := by
        have h1 := Step.exec_read reg8 lowField reg9 (s := ⟨rg2, owned ∪ frame⟩)
          (by dsimp only [rg2]; eval_upd) (lookup_union_owned hlIt)
        rw [Store.put, hloIt] at h1; exact h1
      by_cases hlt : x < prevN.lastItem.key
      · -- Ascend to parent! Note `h < H` since `i > 0` means `(nodesAt h).length ≥ 2`, whereas `(nodesAt H).length = 1`!
        have hltH : h < H := by
          by_contra hge
          have heqH : h = H := by omega
          subst heqH
          have hlen1 : (tree.nodesAt h).length = 1 := by
            cases h with | zero => rfl | succ _ => simp [NTree.nodesAt]
          have := hinv.hi; omega
        obtain ⟨j, hj, hparU, hmemP⟩ := nodesAt_ascend_parent ctx hltH hinv.hi hinv.hidx' hinv.hmem hlU
        let rg4 := Function.update rg3 reg5 (.ptr ((tree.nodesAt (h + 1))[j]'hj).rootAddr)
        let rg5 := Function.update rg4 reg4 (.ptr ((tree.nodesAt (h + 1))[j]'hj).rootAddr)
        have hstUp1 : (Step.read reg5 parentField reg5).exec ⟨rg3, owned ∪ frame⟩ = some ⟨rg4, owned ∪ frame⟩ := by
          have h1 := Step.exec_read reg5 parentField reg5 (s := ⟨rg3, owned ∪ frame⟩)
            (by dsimp only [rg3, rg2, rg1]; eval_upd; exact hrg5) (lookup_union_owned hlU)
          rw [Store.put, hparU] at h1; exact h1
        have hstUp2 : (Step.copy reg5 reg4).exec ⟨rg4, owned ∪ frame⟩ = some ⟨rg5, owned ∪ frame⟩ := by
          have h5 : rg4 reg5 = .ptr ((tree.nodesAt (h + 1))[j]'hj).rootAddr := by dsimp only [rg4]; eval_upd
          simp [Step.exec, Store.put, h5, rg5]
        refine ⟨rg5, Step.exec_seq hstP (Step.exec_ifEq_false hNe (Step.exec_seq hstLast (Step.exec_seq hstK
            (Step.exec_ifLt_true (by dsimp only [rg3, rg2, rg1]; eval_upd; exact hrgKey)
              (by dsimp only [rg3]; eval_upd) hlt (Step.exec_seq hstUp1 hstUp2))))),
          .inr ⟨j, ⟨by omega, hj, hinv.hidx', hmemP,
            by dsimp only [rg5, rg4, rg3, rg2, rg1]; eval_upd; exact hrgNull,
            by dsimp only [rg5, rg4, rg3, rg2, rg1]; eval_upd; exact hrgKey,
            by dsimp only [rg5, rg4]; eval_upd,
            by dsimp only [rg5]; eval_upd⟩,
            ascent_left_dist_ge ctx hinv.hle hpos hinv.hi hinv.hidx' hinv.hmem hlt⟩⟩
      · let rgF := Function.update rg3 reg4 .nil
        refine ⟨rgF, Step.exec_seq hstP (Step.exec_ifEq_false hNe (Step.exec_seq hstLast (Step.exec_seq hstK
            (Step.exec_ifLt_false (by dsimp only [rg3, rg2, rg1]; eval_upd; exact hrgKey)
              (by dsimp only [rg3]; eval_upd) hlt (by simp [Step.exec, Store.put, rgF]))))),
          .inl ⟨hinv.hle, hinv.hi, by dsimp only [rgF, rg3, rg2, rg1]; eval_upd; exact hrgNull,
            by dsimp only [rgF, rg3, rg2, rg1]; eval_upd; exact hrgKey,
            by dsimp only [rgF]; eval_upd,
            by dsimp only [rgF, rg3, rg2, rg1]; eval_upd; exact hrg5,
            fun _ => not_lt.mp hlt, hrightOk⟩⟩
  -- Check right neighbor first (`nextField`)!
  let nextW := optPtr (if h1 : i + 1 < (tree.nodesAt h).length then some ((tree.nodesAt h)[i + 1]'h1).rootAddr else none)
  let reg1 := Function.update reg reg7 nextW
  have hstN : (Step.read reg5 nextField reg7).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg5 nextField reg7 (s := ⟨reg, owned ∪ frame⟩) hinv.hreg5 (lookup_union_owned hlU)
    rw [Store.put, hnextU] at h0; exact h0
  by_cases hnext : i + 1 < (tree.nodesAt h).length
  · let nextN := (tree.nodesAt h)[i + 1]'hnext
    have h7Ne : reg1 reg7 ≠ reg1 rNull := by
      dsimp only [reg1, nextW]; eval_upd; rw [hinv.hnull]; simp [hnext, optPtr]
    obtain ⟨pNxt, hpNxtSt, _, _⟩ := tree.nodesAt_stored h tree.rootAddr hinv.hle ctx.hnodes nextN (List.getElem_mem hnext)
    obtain ⟨rNxt, hlNxt, _, hi0Nxt, _, _, _, _, _⟩ := nextN.node_row_stored hpNxtSt
    have hfi0 : optPtr (nextN.nodeItems[0]?.map Item.addr) = .ptr nextN.firstItem.addr := by
      rw [nextN.firstItem_eq_getElem]; rfl
    let reg2 := Function.update reg1 reg8 (.ptr nextN.firstItem.addr)
    have hstI0 : (Step.read reg7 item0Field reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg7 item0Field reg8 (s := ⟨reg1, owned ∪ frame⟩)
        (by dsimp only [reg1, nextW]; eval_upd; simp [hnext, optPtr]; rfl) (lookup_union_owned hlNxt)
      rw [Store.put, hi0Nxt, hfi0] at h0; exact h0
    obtain ⟨rIt, hlIt, _, _, _, _, _, hloIt, _, _⟩ :=
      nodesAt_item_stored ctx hinv.hle hnext (List.mem_of_getElem? nextN.firstItem_eq_getElem)
    let reg3 := Function.update reg2 reg9 (.scalar nextN.firstItem.key)
    have hstK : (Step.read reg8 lowField reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg8 lowField reg9 (s := ⟨reg2, owned ∪ frame⟩)
        (by dsimp only [reg2]; eval_upd) (lookup_union_owned hlIt)
      rw [Store.put, hloIt] at h0; exact h0
    by_cases hlt : nextN.firstItem.key < x
    · have hltH : h < H := by
        by_contra hge
        have heqH : h = H := by omega
        subst heqH
        have hlen1 : (tree.nodesAt h).length = 1 := by
          cases h with | zero => rfl | succ _ => simp [NTree.nodesAt]
        omega
      obtain ⟨j, hj, hparU, hmemP⟩ := nodesAt_ascend_parent ctx hltH hinv.hi hinv.hidx' hinv.hmem hlU
      let reg4' := Function.update reg3 reg5 (.ptr ((tree.nodesAt (h + 1))[j]'hj).rootAddr)
      let reg5' := Function.update reg4' reg4 (.ptr ((tree.nodesAt (h + 1))[j]'hj).rootAddr)
      have hstUp1 : (Step.read reg5 parentField reg5).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
        have h0 := Step.exec_read reg5 parentField reg5 (s := ⟨reg3, owned ∪ frame⟩)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hinv.hreg5) (lookup_union_owned hlU)
        rw [Store.put, hparU] at h0; exact h0
      have hstUp2 : (Step.copy reg5 reg4).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
        have h5 : reg4' reg5 = .ptr ((tree.nodesAt (h + 1))[j]'hj).rootAddr := by dsimp only [reg4']; eval_upd
        simp [Step.exec, Store.put, h5, reg5']
      refine ⟨reg5', Step.exec_seq hstN (Step.exec_ifEq_false h7Ne (Step.exec_seq hstI0 (Step.exec_seq hstK
          (Step.exec_ifLt_true (by dsimp only [reg3]; eval_upd)
            (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hinv.hkey) hlt (Step.exec_seq hstUp1 hstUp2))))),
        .inr ⟨j, ⟨by omega, hj, hinv.hidx', hmemP,
          by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hinv.hnull,
          by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hinv.hkey,
          by dsimp only [reg5', reg4']; eval_upd,
          by dsimp only [reg5']; eval_upd⟩,
          ascent_right_dist_ge ctx hinv.hle hnext hinv.hidx' hinv.hmem hlt⟩⟩
    · obtain ⟨regF, hstL, hpostL⟩ := hleftCheck reg3
        (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hinv.hnull)
        (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hinv.hkey)
        (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hinv.hreg5)
        (fun _ => not_lt.mp hlt)
      exact ⟨regF, Step.exec_seq hstN (Step.exec_ifEq_false h7Ne (Step.exec_seq hstI0 (Step.exec_seq hstK
        (Step.exec_ifLt_false (by dsimp only [reg3]; eval_upd)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hinv.hkey) hlt hstL)))), hpostL⟩
  · have h7Eq : reg1 reg7 = reg1 rNull := by
      dsimp only [reg1, nextW]; eval_upd; rw [hinv.hnull]; simp [hnext, optPtr]
    obtain ⟨regF, hstL, hpostL⟩ := hleftCheck reg1
      (by dsimp only [reg1]; eval_upd; exact hinv.hnull)
      (by dsimp only [reg1]; eval_upd; exact hinv.hkey)
      (by dsimp only [reg1]; eval_upd; exact hinv.hreg5)
      (fun hn => (hnext hn).elim)
    exact ⟨regF, Step.exec_seq hstN (Step.exec_ifEq_true h7Eq hstL), hpostL⟩

/-- Phase 1 loop verification: terminates at height `hTop ≤ Nat.log 2 (d' + 1) + 1` in
`work ≤ (hTop - h + 1) * (searchAscendStep.cost + 3) + 1`! -/
theorem searchAscendLoop_runs {H idx' : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) :
    ∀ (rem h i : ℕ) (reg : Fin R → Word),
      H - h = rem →
      AscendInv tree x idx' h i reg →
      ∃ (hTop iTop : ℕ) (reg' : Fin R → Word) (work : ℕ),
        searchAscendLoop.Runs ⟨reg, owned ∪ frame⟩ ⟨reg', owned ∪ frame⟩ work (owned ∪ frame).keys.card ∧
        BracketInv tree x hTop iTop reg' ∧
        h ≤ hTop ∧
        (hTop = h ∨ hTop ≤ Nat.log 2 (Nat.dist idx' (predIdx tree.inOrder x)) + 1) ∧
        work ≤ (hTop - h + 1) * (searchAscendStep.cost + 3) + 1 := by
  intro rem
  induction rem with
  | zero =>
      intro h i reg hrem hinv
      have hne4 : (⟨reg, owned ∪ frame⟩ : Store24).reg reg4 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
        change reg reg4 ≠ reg rNull; rw [hinv.hreg4, hinv.hnull]; simp
      obtain ⟨reg1, hst, hpost⟩ := searchAscendStep_exec (frame := frame) ctx hinv
      have hstepRun := (searchAscendStep.sound rGuard hst).1
      rw [searchAscendStep_allocs, Nat.add_zero] at hstepRun
      rcases hpost with hbr | ⟨j, hinv', _⟩
      · have hdone : searchAscendLoop.Runs ⟨reg1, owned ∪ frame⟩ ⟨reg1, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
          whileNeq_done (by change reg1 reg4 = reg1 rNull; rw [hbr.hreg4, hbr.hnull])
        have hfull := whileNeq_step hne4 hstepRun hdone
        refine ⟨h, i, reg1, searchAscendStep.cost + 1 + 2 + 1,
          hfull.mono (by omega) (by simp only [Store.size, max_self]; exact le_rfl),
          hbr, le_rfl, .inl rfl, by simp only [Nat.sub_self, Nat.zero_add, Nat.one_mul]; omega⟩
      · have := hinv'.hle; omega
  | succ m ih =>
      intro h i reg hrem hinv
      have hne4 : (⟨reg, owned ∪ frame⟩ : Store24).reg reg4 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
        change reg reg4 ≠ reg rNull; rw [hinv.hreg4, hinv.hnull]; simp
      obtain ⟨reg1, hst, hpost⟩ := searchAscendStep_exec (frame := frame) ctx hinv
      have hstepRun := (searchAscendStep.sound rGuard hst).1
      rw [searchAscendStep_allocs, Nat.add_zero] at hstepRun
      rcases hpost with hbr | ⟨j, hinv', hpow⟩
      · have hdone : searchAscendLoop.Runs ⟨reg1, owned ∪ frame⟩ ⟨reg1, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
          whileNeq_done (by change reg1 reg4 = reg1 rNull; rw [hbr.hreg4, hbr.hnull])
        have hfull := whileNeq_step hne4 hstepRun hdone
        refine ⟨h, i, reg1, searchAscendStep.cost + 1 + 2 + 1,
          hfull.mono (by omega) (by simp only [Store.size, max_self]; exact le_rfl),
          hbr, le_rfl, .inl rfl, by simp only [Nat.sub_self, Nat.zero_add, Nat.one_mul]; omega⟩
      · obtain ⟨hTop, iTop, regF, workRest, hrestRun, hbrF, hleTop, hlogOr, hworkRest⟩ :=
          ih (h + 1) j reg1 (by omega) hinv'
        have hfull := whileNeq_step hne4 hstepRun hrestRun
        have hlogThis : h ≤ Nat.log 2 (Nat.dist idx' (predIdx tree.inOrder x)) :=
          Nat.le_log_of_pow_le (by omega) hpow
        have hlogBound : hTop ≤ Nat.log 2 (Nat.dist idx' (predIdx tree.inOrder x)) + 1 := by
          rcases hlogOr with rfl | hlb
          · omega
          · exact hlb
        refine ⟨hTop, iTop, regF, searchAscendStep.cost + 1 + 2 + workRest,
          hfull.mono (by omega) (by simp only [Store.size, max_self]; exact le_rfl),
          hbrF, by omega, .inr hlogBound, ?_⟩
        have hsub : hTop - h + 1 = (hTop - (h + 1) + 1) + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul]; omega

/-! #### Phases 2–6: Enter, Pair Descent, Pair Finish, Single Descent, Leaf Finish & `fingerSearchRoutine_runs` -/

theorem predWord_of_split {items pre suf : List Item} {y : Item} {x : ℝ}
    (hpw : List.Pairwise (· < ·) (items.map Item.key))
    (heq : items = pre ++ [y] ++ suf) (hle : y.key ≤ x) (hgt : ∀ z ∈ suf, x < z.key) :
    predWord items x = .ptr y.addr := by
  have hpreLe : ∀ z ∈ pre ++ [y], z.key ≤ x := by
    intro z hz
    rcases List.mem_append.mp hz with hL | hR
    · exact le_of_lt (lt_of_lt_of_le (pairwise_lt_append_left (heq ▸ hpw) z hL) hle)
    · rw [List.mem_singleton.mp hR]; exact hle
  unfold predWord
  rw [heq, filter_le_eq_take_of_split hpreLe hgt, List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

theorem predWord_nil_of_all_gt {items : List Item} {x : ℝ}
    (hgt : ∀ z ∈ items, x < z.key) : predWord items x = .nil := by
  unfold predWord
  have hnil : items.filter (fun it => decide (it.key ≤ x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun it hit => by simp [not_le.mpr (hgt it hit)])
  rw [hnil]; rfl

theorem lastItem_mem_nodeItems {h : ℕ} (u : NTree h) : u.lastItem ∈ u.nodeItems := by
  have hne : u.nodeItems ≠ [] := fun e => by have := u.nodeItems_bounds.1; simp [e] at this
  have hgl := u.lastItem_eq_getLast
  rw [List.getLast?_eq_getLast_of_ne_nil hne] at hgl
  rw [← Option.some.inj hgl]; exact List.getLast_mem hne

theorem firstItem_mem_nodeItems {h : ℕ} (u : NTree h) : u.firstItem ∈ u.nodeItems :=
  List.mem_of_getElem? u.firstItem_eq_getElem

/-- Phase 2 execution: transitions from `BracketInv` to `DoneInv`, `PairInv`, or `SingleInv` (`reg4 = nil`). -/
theorem searchEnterStep_exec {H h i : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg : Fin R → Word}
    (ctx : SearchCtx tree owned x) (hbr : BracketInv tree x h i reg) :
    ∃ reg',
      searchEnterStep.exec ⟨reg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
      (DoneInv tree x reg' ∨
        (∃ j, PairInv tree x h j reg') ∨
        (SingleInv tree x h i reg' ∧ reg' reg4 = .nil)) := by
  have hle := hbr.hle; have hi := hbr.hi
  let u := (tree.nodesAt h)[i]'hi
  obtain ⟨p, hpSt, _, _⟩ := tree.nodesAt_stored h tree.rootAddr hle ctx.hnodes u (List.getElem_mem hi)
  obtain ⟨rU, hlU, _, hi0U, _, _, hc0Z, hc0Ne, _⟩ := u.node_row_stored hpSt
  obtain ⟨hprevU, hnextU⟩ := nodesAt_dll_fields ctx hle hi hlU
  have hndLev := nodesAt_rootAddr_nodup ctx hle
  have hfi0 : optPtr (u.nodeItems[0]?.map Item.addr) = .ptr u.firstItem.addr := by
    rw [u.firstItem_eq_getElem]; rfl
  obtain ⟨rF0, hlF0, _, _, _, _, _, hloF0, _, _⟩ := nodesAt_item_stored ctx hle hi (firstItem_mem_nodeItems u)
  let reg1 := Function.update reg reg7 (.ptr u.firstItem.addr)
  let reg2 := Function.update reg1 reg8 (.scalar u.firstItem.key)
  have hst1 : (Step.read reg5 item0Field reg7).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg5 item0Field reg7 (s := ⟨reg, owned ∪ frame⟩) hbr.hreg5 (lookup_union_owned hlU)
    rw [Store.put, hi0U, hfi0] at h0; exact h0
  have hst2 : (Step.read reg7 lowField reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg7 lowField reg8 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd) (lookup_union_owned hlF0)
    rw [Store.put, hloF0] at h0; exact h0
  have hspU := tree.inOrder_split_at hle hi
  change tree.inOrder = tree.leftOfAt h i ++ u.inOrder ++ tree.rightOfAt h i at hspU
  by_cases hlt0 : x < u.firstItem.key
  · -- True branch (`x < u.firstItem.key`)!
    let prevA := if i = 0 then u.rootAddr else ((tree.nodesAt h)[i - 1]'(by omega)).rootAddr
    let reg3 := Function.update reg2 reg9 (.ptr prevA)
    have hst3 : (Step.read reg5 prevField reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg5 prevField reg9 (s := ⟨reg2, owned ∪ frame⟩)
        (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hreg5) (lookup_union_owned hlU)
      rw [Store.put, hprevU] at h0; exact h0
    by_cases h0 : i = 0
    · subst h0
      have hEq : reg3 reg9 = reg3 reg5 := by dsimp only [reg3, reg2, reg1, prevA]; eval_upd; rw [hbr.hreg5]; simp; rfl
      let reg4' := Function.update reg3 reg6 .nil
      let regF := Function.update reg4' reg4 .nil
      have hleftEmpty : tree.leftOfAt h 0 = [] := by simp [NTree.leftOfAt, interleavePrefix]
      have hrightGt : ∀ it ∈ tree.rightOfAt h 0, x < it.key := fun it hit =>
        lt_trans hlt0 ((pairwise_lt_mem_le (hspU ▸ ctx.hsorted) u.firstItem_mem_inOrder).2 it hit)
      refine ⟨regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_ifLt_true
          (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hkey) (by dsimp only [reg2]; eval_upd) hlt0
          (Step.exec_seq hst3 (Step.exec_ifEq_true hEq
            (Step.exec_seq (u := ⟨reg4', owned ∪ frame⟩) (by simp [Step.exec, Store.put, reg4'])
              (by simp [Step.seqList, Step.exec, Store.put, regF])))))),
        .inr (.inr ⟨⟨hle, hi,
          by dsimp only [regF, reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hnull,
          by dsimp only [regF, reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey,
          by dsimp only [regF, reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hreg5,
          by dsimp only [regF, reg4']; eval_upd,
          by rw [hleftEmpty]; simp, hrightGt⟩, by dsimp only [regF]; eval_upd⟩)⟩
    · have hpos : 0 < i := by omega
      let prevN := (tree.nodesAt h)[i - 1]'(by omega)
      have hprevNe : prevN.rootAddr ≠ u.rootAddr := by
        intro eq
        have h1 : ((tree.nodesAt h).map NTree.rootAddr)[i - 1]'(by simp; omega) =
            ((tree.nodesAt h).map NTree.rootAddr)[i]'(by simpa using hi) := by
          simp only [List.getElem_map]; exact eq
        have h2 := (List.Nodup.getElem_inj_iff hndLev).mp h1
        omega
      have hNe : reg3 reg9 ≠ reg3 reg5 := by
        dsimp only [reg3, reg2, reg1, prevA]; eval_upd; rw [hbr.hreg5]; simp only [h0, ↓reduceIte]
        exact fun e => hprevNe (Word.ptr.inj e)
      obtain ⟨pPrv, hpPrvSt, _, _⟩ := tree.nodesAt_stored h tree.rootAddr hle ctx.hnodes prevN (List.getElem_mem _)
      obtain ⟨rPrv, hlPrv, _, _, _, _, hc0PrvZ, hc0PrvNe, _⟩ := prevN.node_row_stored hpPrvSt
      let reg4' := Function.update reg3 reg6 (.ptr u.rootAddr)
      let reg5' := Function.update reg4' reg5 (.ptr prevN.rootAddr)
      let regF := Function.update reg5' reg4 (rPrv child0Field)
      have hstC1 : (Step.copy reg5 reg6).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
        have h5 : reg3 reg5 = .ptr u.rootAddr := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hbr.hreg5
        simp [Step.exec, Store.put, h5, reg4']
      have hstC2 : (Step.copy reg9 reg5).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
        have h9 : reg4' reg9 = .ptr prevN.rootAddr := by
          dsimp only [reg4', reg3, prevA]; eval_upd; simp [h0]; rfl
        simp [Step.exec, Store.put, h9, reg5']
      have hstC3 : (Step.read reg5 child0Field reg4).exec ⟨reg5', owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
        have h5 := Step.exec_read reg5 child0Field reg4 (s := ⟨reg5', owned ∪ frame⟩)
          (by dsimp only [reg5']; eval_upd) (lookup_union_owned hlPrv)
        rw [Store.put] at h5; exact h5
      refine ⟨regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_ifLt_true
          (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hkey) (by dsimp only [reg2]; eval_upd) hlt0
          (Step.exec_seq hst3 (Step.exec_ifEq_false hNe (Step.exec_seq hstC1 (Step.exec_seq hstC2 hstC3)))))),
        .inr (.inl ⟨i - 1, ⟨hle, by omega,
          by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hnull,
          by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey,
          by dsimp only [regF, reg5']; eval_upd,
          by dsimp only [regF, reg5', reg4']; eval_upd; congr 1; simp [Nat.sub_add_cancel hpos]; rfl,
          fun hz => by dsimp only [regF]; eval_upd; exact hc0PrvZ hz,
          fun hp => by dsimp only [regF]; eval_upd; cases h with | zero => omega | succ k => exact hc0PrvNe k rfl,
          hbr.hleft hpos, by simpa [Nat.sub_add_cancel hpos] using hlt0⟩⟩)⟩
  · -- False branch (`u.firstItem.key ≤ x`)!
    have hge0 : u.firstItem.key ≤ x := not_lt.mp hlt0
    have hleftLe : ∀ it ∈ tree.leftOfAt h i, it.key ≤ x := fun it hit =>
      le_of_lt (lt_of_lt_of_le ((pairwise_lt_mem_le (hspU ▸ ctx.hsorted) u.firstItem_mem_inOrder).1 it hit) hge0)
    have hstLast := readLastItemStep_exec (rNode := reg5) (rDst := reg7) (reg := reg2) (frame := frame)
      (by decide) (by decide) (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hreg5)
      (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hnull) hpSt
    let reg3 := Function.update reg2 reg7 (.ptr u.lastItem.addr)
    obtain ⟨rFL, hlFL, _, _, _, _, _, hloFL, _, _⟩ := nodesAt_item_stored ctx hle hi (lastItem_mem_nodeItems u)
    let reg4' := Function.update reg3 reg8 (.scalar u.lastItem.key)
    have hstK : (Step.read reg7 lowField reg8).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg7 lowField reg8 (s := ⟨reg3, owned ∪ frame⟩)
        (by dsimp only [reg3]; eval_upd) (lookup_union_owned hlFL)
      rw [Store.put, hloFL] at h0; exact h0
    by_cases hltL : x < u.lastItem.key
    · let reg5' := Function.update reg4' reg6 .nil
      let regF := Function.update reg5' reg4 .nil
      have hrightGt : ∀ it ∈ tree.rightOfAt h i, x < it.key := fun it hit =>
        lt_trans hltL ((pairwise_lt_mem_le (hspU ▸ ctx.hsorted) u.lastItem_mem_inOrder).2 it hit)
      refine ⟨regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_ifLt_false
          (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hkey) (by dsimp only [reg2]; eval_upd) hlt0
          (Step.exec_seq hstLast (Step.exec_seq hstK (Step.exec_ifLt_true
            (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey)
            (by dsimp only [reg4']; eval_upd) hltL
            (Step.exec_seq (u := ⟨reg5', owned ∪ frame⟩) (by simp [Step.exec, Store.put, reg5'])
              (by simp [Step.seqList, Step.exec, Store.put, regF]))))))),
        .inr (.inr ⟨⟨hle, hi,
          by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hnull,
          by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey,
          by dsimp only [regF, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hreg5,
          by dsimp only [regF, reg5']; eval_upd, hleftLe, hrightGt⟩, by dsimp only [regF]; eval_upd⟩)⟩
    · have hgeL : u.lastItem.key ≤ x := not_lt.mp hltL
      let nextW := optPtr (if h1 : i + 1 < (tree.nodesAt h).length then some ((tree.nodesAt h)[i + 1]'h1).rootAddr else none)
      let reg5' := Function.update reg4' reg9 nextW
      have hstN : (Step.read reg5 nextField reg9).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
        have h0 := Step.exec_read reg5 nextField reg9 (s := ⟨reg4', owned ∪ frame⟩)
          (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hreg5) (lookup_union_owned hlU)
        rw [Store.put, hnextU] at h0; exact h0
      by_cases hnext : i + 1 < (tree.nodesAt h).length
      · let nextN := (tree.nodesAt h)[i + 1]'hnext
        have h9Ne : reg5' reg9 ≠ reg5' rNull := by
          dsimp only [reg5', reg4', reg3, reg2, reg1, nextW]; eval_upd; rw [hbr.hnull]; simp [hnext, optPtr]
        obtain ⟨pNxt, hpNxtSt, _, _⟩ := tree.nodesAt_stored h tree.rootAddr hle ctx.hnodes nextN (List.getElem_mem hnext)
        obtain ⟨rNxt, hlNxt, _, hi0Nxt, _, _, _, _, _⟩ := nextN.node_row_stored hpNxtSt
        have hfiN : optPtr (nextN.nodeItems[0]?.map Item.addr) = .ptr nextN.firstItem.addr := by
          rw [nextN.firstItem_eq_getElem]; rfl
        let reg6' := Function.update reg5' reg10 (.ptr nextN.firstItem.addr)
        have hstI0 : (Step.read reg9 item0Field reg10).exec ⟨reg5', owned ∪ frame⟩ = some ⟨reg6', owned ∪ frame⟩ := by
          have h0 := Step.exec_read reg9 item0Field reg10 (s := ⟨reg5', owned ∪ frame⟩)
            (by dsimp only [reg5', nextW]; eval_upd; simp [hnext, optPtr]; rfl) (lookup_union_owned hlNxt)
          rw [Store.put, hi0Nxt, hfiN] at h0; exact h0
        obtain ⟨rNI, hlNI, _, _, _, _, _, hloNI, _, _⟩ := nodesAt_item_stored ctx hle hnext (firstItem_mem_nodeItems nextN)
        let reg7' := Function.update reg6' reg11 (.scalar nextN.firstItem.key)
        have hstNK : (Step.read reg10 lowField reg11).exec ⟨reg6', owned ∪ frame⟩ = some ⟨reg7', owned ∪ frame⟩ := by
          have h0 := Step.exec_read reg10 lowField reg11 (s := ⟨reg6', owned ∪ frame⟩)
            (by dsimp only [reg6']; eval_upd) (lookup_union_owned hlNI)
          rw [Store.put, hloNI] at h0; exact h0
        by_cases hltN : x < nextN.firstItem.key
        · -- Pair descent `(u, nextN)`!
          let reg8' := Function.update reg7' reg6 (.ptr nextN.rootAddr)
          let regF := Function.update reg8' reg4 (rU child0Field)
          have hstP1 : (Step.copy reg9 reg6).exec ⟨reg7', owned ∪ frame⟩ = some ⟨reg8', owned ∪ frame⟩ := by
            have h9 : reg7' reg9 = .ptr nextN.rootAddr := by
              dsimp only [reg7', reg6', reg5', nextW]; eval_upd; simp [hnext, optPtr]; rfl
            simp [Step.exec, Store.put, h9, reg8']
          have hstP2 : (Step.read reg5 child0Field reg4).exec ⟨reg8', owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
            have h0 := Step.exec_read reg5 child0Field reg4 (s := ⟨reg8', owned ∪ frame⟩)
              (by dsimp only [reg8', reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hreg5)
              (lookup_union_owned hlU)
            rw [Store.put] at h0; exact h0
          refine ⟨regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_ifLt_false
              (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hkey) (by dsimp only [reg2]; eval_upd) hlt0
              (Step.exec_seq hstLast (Step.exec_seq hstK (Step.exec_ifLt_false
                (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey)
                (by dsimp only [reg4']; eval_upd) hltL
                (Step.exec_seq hstN (Step.exec_ifEq_false h9Ne
                  (Step.exec_seq hstI0 (Step.exec_seq hstNK (Step.exec_ifLt_true
                    (by dsimp only [reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey)
                    (by dsimp only [reg7']; eval_upd) hltN (Step.exec_seq hstP1 hstP2))))))))))),
            .inr (.inl ⟨i, ⟨hle, hnext,
              by dsimp only [regF, reg8', reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hnull,
              by dsimp only [regF, reg8', reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey,
              by dsimp only [regF, reg8', reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hreg5,
              by dsimp only [regF, reg8']; eval_upd,
              fun hz => by dsimp only [regF]; eval_upd; exact hc0Z hz,
              fun hp => by dsimp only [regF]; eval_upd; cases h with | zero => omega | succ k => exact hc0Ne k rfl,
              hgeL, hltN⟩⟩)⟩
        · -- Exact match: `nextN.firstItem.key = x`!
          have hkeyEq : nextN.firstItem.key = x := le_antisymm (not_lt.mp hltN) (hbr.hright hnext)
          have hmemIn : nextN.firstItem ∈ tree.inOrder := by
            rw [tree.inOrder_split_at hle hnext]
            exact List.mem_append_left _ (List.mem_append_right _ nextN.firstItem_mem_inOrder)
          obtain ⟨a, b, hab⟩ := List.append_of_mem hmemIn
          have hpred : predWord tree.inOrder x = .ptr nextN.firstItem.addr :=
            predWord_of_split ctx.hsorted (pre := a) (suf := b) (by simpa [List.append_assoc] using hab)
              (le_of_eq hkeyEq) (fun z hz => by rw [← hkeyEq]; exact pairwise_lt_append_right (by simpa [hab, List.append_assoc] using ctx.hsorted) z hz)
          let rA := Function.update reg7' rItem (.ptr nextN.firstItem.addr)
          let rB := Function.update rA reg5 .nil
          let rC := Function.update rB reg6 .nil
          let regF := Function.update rC reg4 .nil
          have hstDone : (Step.seqList [.copy reg10 rItem, .clear reg5, .clear reg6, .clear reg4]).exec ⟨reg7', owned ∪ frame⟩ =
              some ⟨regF, owned ∪ frame⟩ := by
            have h10 : reg7' reg10 = .ptr nextN.firstItem.addr := by dsimp only [reg7', reg6']; eval_upd
            exact Step.exec_seq (u := ⟨rA, owned ∪ frame⟩) (by simp [Step.exec, Store.put, h10, rA])
              (Step.exec_seq (u := ⟨rB, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rB])
                (Step.exec_seq (u := ⟨rC, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rC])
                  (by simp [Step.seqList, Step.exec, Store.put, regF])))
          refine ⟨regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_ifLt_false
              (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hkey) (by dsimp only [reg2]; eval_upd) hlt0
              (Step.exec_seq hstLast (Step.exec_seq hstK (Step.exec_ifLt_false
                (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey)
                (by dsimp only [reg4']; eval_upd) hltL
                (Step.exec_seq hstN (Step.exec_ifEq_false h9Ne
                  (Step.exec_seq hstI0 (Step.exec_seq hstNK (Step.exec_ifLt_false
                    (by dsimp only [reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey)
                    (by dsimp only [reg7']; eval_upd) hltN hstDone)))))))))),
            .inl ⟨by dsimp only [regF, rC, rB, rA, reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hnull,
              by dsimp only [regF, rC, rB, rA, reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey,
              by dsimp only [regF]; eval_upd,
              by dsimp only [regF, rC, rB]; eval_upd,
              by dsimp only [regF, rC]; eval_upd,
              by dsimp only [regF, rC, rB, rA]; eval_upd; exact hpred.symm⟩⟩
      · -- Rightmost of level (`i + 1 = len`): `tree.rightOfAt h i = []` → `SingleInv h i`!
        have h9Eq : reg5' reg9 = reg5' rNull := by
          dsimp only [reg5', reg4', reg3, reg2, reg1, nextW]; eval_upd; rw [hbr.hnull]; simp [hnext, optPtr]
        have hrightEmpty : tree.rightOfAt h i = [] := by
          unfold NTree.rightOfAt
          have hsepsLen : (tree.sepsAt h).length ≤ i := by have := tree.nodesAt_length_eq h hle; omega
          have hdrop1 : (tree.sepsAt h).drop i = [] := List.drop_eq_nil_of_le hsepsLen
          rw [hdrop1]; rfl
        let reg6' := Function.update reg5' reg6 .nil
        let regF := Function.update reg6' reg4 .nil
        refine ⟨regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_ifLt_false
            (by dsimp only [reg2, reg1]; eval_upd; exact hbr.hkey) (by dsimp only [reg2]; eval_upd) hlt0
            (Step.exec_seq hstLast (Step.exec_seq hstK (Step.exec_ifLt_false
              (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey)
              (by dsimp only [reg4']; eval_upd) hltL
              (Step.exec_seq hstN (Step.exec_ifEq_true h9Eq
                (Step.exec_seq (u := ⟨reg6', owned ∪ frame⟩) (by simp [Step.exec, Store.put, reg6'])
                  (by simp [Step.seqList, Step.exec, Store.put, regF]))))))))),
          .inr (.inr ⟨⟨hle, hi,
            by dsimp only [regF, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hnull,
            by dsimp only [regF, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hkey,
            by dsimp only [regF, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hbr.hreg5,
            by dsimp only [regF, reg6']; eval_upd, hleftLe, by rw [hrightEmpty]; simp⟩,
            by dsimp only [regF]; eval_upd⟩)⟩

/-- Helper: `interleavePrefix cs its` ends with `its.getLast` when `its ≠ []`. -/
theorem interleavePrefix_getLast_mem {α : Type*} :
    ∀ (cs : List (List α)) (its : List α), cs.length = its.length →
      ∀ (hne : its ≠ []), its.getLast hne ∈ interleavePrefix cs its
  | [], [], _, hne => (hne rfl).elim
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | c0 :: cs, a0 :: its, h, _ => by
      cases its with
      | nil =>
          have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
          subst hcs; simp [interleavePrefix]
      | cons a1 its' =>
          have ih := interleavePrefix_getLast_mem cs (a1 :: its') (by simpa using h) (by simp)
          simp only [interleavePrefix, List.mem_append, List.getLast_cons (by simp : a1 :: its' ≠ [])]
          exact .inr ih

theorem interleavePrefix_last_ge {cs : List (List Item)} {its : List Item}
    (hlen : cs.length = its.length) (hne : its ≠ [])
    {pre suf : List Item}
    (hpw : List.Pairwise (· < ·) ((pre ++ interleavePrefix cs its ++ suf).map Item.key)) :
    ∀ it ∈ pre ++ interleavePrefix cs its, it.key ≤ (its.getLast hne).key := by
  have hmem : its.getLast hne ∈ interleavePrefix cs its := interleavePrefix_getLast_mem cs its hlen hne
  have hlastEq : ∃ front, interleavePrefix cs its = front ++ [its.getLast hne] := by
    clear pre suf hpw hmem
    induction cs generalizing its with
    | nil => cases its with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
    | cons c0 cs' ih =>
        cases its with
        | nil => simp at hlen
        | cons a0 its' =>
            cases its' with
            | nil =>
                have : cs' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
                subst this; exact ⟨c0, by simp [interleavePrefix]⟩
            | cons a1 its'' =>
                obtain ⟨fr, hfr⟩ := ih (by simpa using hlen) (by simp : a1 :: its'' ≠ [])
                exact ⟨c0 ++ [a0] ++ fr, by
                  simp only [interleavePrefix, hfr, List.getLast_cons (by simp : a1 :: its'' ≠ []), List.append_assoc]⟩
  obtain ⟨front, hfr⟩ := hlastEq
  intro it hit
  have heq : pre ++ interleavePrefix cs its ++ suf = (pre ++ front) ++ [its.getLast hne] ++ suf := by
    rw [hfr]; simp [List.append_assoc]
  rw [heq] at hpw
  rw [hfr, ← List.append_assoc] at hit
  rcases List.mem_append.mp hit with hL | hR
  · exact le_of_lt (pairwise_lt_append_left hpw it hL)
  · rw [List.mem_singleton.mp hR]

theorem interleaveSuffix_head_le {its : List Item} {cs : List (List Item)}
    (hlen : cs.length = its.length) (hne : its ≠ [])
    {pre suf : List Item}
    (hpw : List.Pairwise (· < ·) ((pre ++ interleaveSuffix its cs ++ suf).map Item.key)) :
    ∀ it ∈ interleaveSuffix its cs ++ suf, (its.head hne).key ≤ it.key := by
  cases its with
  | nil => exact (hne rfl).elim
  | cons a0 its' =>
      cases cs with
      | nil => simp at hlen
      | cons c0 cs' =>
          have hsp : interleaveSuffix (a0 :: its') (c0 :: cs') = [a0] ++ (c0 ++ interleaveSuffix its' cs') := by
            simp [interleaveSuffix]
          intro it hit
          have heq : pre ++ interleaveSuffix (a0 :: its') (c0 :: cs') ++ suf =
              pre ++ [a0] ++ (c0 ++ interleaveSuffix its' cs' ++ suf) := by
            rw [hsp]; simp [List.append_assoc]
          rw [heq] at hpw
          rw [hsp, List.append_assoc] at hit
          rcases List.mem_append.mp hit with hL | hR
          · rw [List.mem_singleton.mp hL]; rfl
          · exact le_of_lt (pairwise_lt_append_right hpw it hR)

/-- Phase 3 single-step execution: descends `PairInv (k + 1) i` to `PairInv k j` or `SingleInv k j`. -/
theorem searchPairStep_exec {H k i : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg : Fin R → Word}
    (ctx : SearchCtx tree owned x) (hp : PairInv tree x (k + 1) i reg) :
    ∃ reg',
      searchPairStep.exec ⟨reg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
      ((∃ j, PairInv tree x k j reg') ∨
        (∃ j, SingleInv tree x k j reg' ∧ reg' reg4 = .nil)) := by
  have hle := hp.hle; have hi := hp.hi
  let L : NTree (k + 1) := (tree.nodesAt (k + 1))[i]'(by omega)
  let R : NTree (k + 1) := (tree.nodesAt (k + 1))[i + 1]'hi
  have hLne : L.children ≠ [] := fun e => by have := L.hlen; simp [e] at this
  have hRne : R.children ≠ [] := fun e => by have := R.hlen; simp [e] at this
  let L' : NTree k := L.children.getLast hLne
  let R' : NTree k := R.children.head hRne
  obtain ⟨j, hj, hgetL', hgetR'⟩ := tree.nodesAt_pair_descend hle hi
  obtain ⟨pL, hpLSt, _, _⟩ := tree.nodesAt_stored (k + 1) tree.rootAddr hle ctx.hnodes L (List.getElem_mem _)
  obtain ⟨pR, hpRSt, _, _⟩ := tree.nodesAt_stored (k + 1) tree.rootAddr hle ctx.hnodes R (List.getElem_mem _)
  obtain ⟨⟨rR, hlR, _, hc0R, _, _, _, _, _, _⟩, _, _⟩ := hpRSt
  have hstLC := readLastChildStep_exec (rNode := reg5) (rDst := reg7) (reg := reg) (frame := frame)
    (by decide) (by decide) hp.hreg5 hp.hnull hpLSt
  let reg1 := Function.update reg reg7 (.ptr L'.rootAddr)
  have hc0REq : rR child0Field = .ptr R'.rootAddr := by
    rw [hc0R, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hRne), Option.map_some, optPtr]
    congr 2; exact (List.head_eq_getElem hRne).symm
  let reg2 := Function.update reg1 reg8 (.ptr R'.rootAddr)
  have hstRC : (Step.read reg6 child0Field reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg6 child0Field reg8 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd; exact hp.hreg6) (lookup_union_owned hlR)
    rw [Store.put, hc0REq] at h0; exact h0
  obtain ⟨pL', hpL'St, _, _⟩ := tree.nodesAt_stored k tree.rootAddr (by omega) ctx.hnodes L'
    (by have hm := List.getElem_mem (l := tree.nodesAt k) (n := j) (by omega); rwa [hgetL'] at hm)
  obtain ⟨pR', hpR'St, _, _⟩ := tree.nodesAt_stored k tree.rootAddr (by omega) ctx.hnodes R'
    (by have hm := List.getElem_mem (l := tree.nodesAt k) (n := j + 1) hj; rwa [hgetR'] at hm)
  obtain ⟨rL', hlL', _, _, _, _, hc0L'Z, hc0L'Ne, hitsL'⟩ := L'.node_row_stored hpL'St
  obtain ⟨rR', hlR', _, hi0R', _, _, _, _, hitsR'⟩ := R'.node_row_stored hpR'St
  have hstLL := readLastItemStep_exec (rNode := reg7) (rDst := reg9) (reg := reg2) (frame := frame)
    (by decide) (by decide) (by dsimp only [reg2, reg1]; eval_upd)
    (by dsimp only [reg2, reg1]; eval_upd; exact hp.hnull) hpL'St
  let reg3 := Function.update reg2 reg9 (.ptr L'.lastItem.addr)
  obtain ⟨rItL, hlItL, _, _, _, _, _, hloItL, _, _⟩ := hitsL' L'.lastItem (lastItem_mem_nodeItems L')
  let reg4' := Function.update reg3 reg10 (.scalar L'.lastItem.key)
  have hstKL : (Step.read reg9 lowField reg10).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg9 lowField reg10 (s := ⟨reg3, owned ∪ frame⟩)
      (by dsimp only [reg3]; eval_upd) (lookup_union_owned hlItL)
    rw [Store.put, hloItL] at h0; exact h0
  by_cases hltL : x < L'.lastItem.key
  · -- Switch to `SingleInv k j` for `L'`!
    let rA := Function.update reg4' reg5 (.ptr L'.rootAddr)
    let rB := Function.update rA reg6 .nil
    let regF := Function.update rB reg4 .nil
    have hstBr : (Step.seqList [.copy reg7 reg5, .clear reg6, .clear reg4]).exec ⟨reg4', owned ∪ frame⟩ =
        some ⟨regF, owned ∪ frame⟩ := by
      have h7 : reg4' reg7 = .ptr L'.rootAddr := by dsimp only [reg4', reg3, reg2, reg1]; eval_upd
      exact Step.exec_seq (u := ⟨rA, owned ∪ frame⟩) (by simp [Step.exec, Store.put, h7, rA])
        (Step.exec_seq (u := ⟨rB, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rB])
          (by simp [Step.seqList, Step.exec, Store.put, regF]))
    -- Verify `SingleInv k j`: use `nodesAt_child_split` on `L`!
    have hLch : L.children = L.children.dropLast ++ [L'] ++ [] := by
      simpa using (List.dropLast_append_getLast hLne).symm
    obtain ⟨j1, hj1, hget1, hleft1, _⟩ := tree.nodesAt_child_split hle (by omega : i < (tree.nodesAt (k + 1)).length) hLch
    have hjEq : j1 = j := by
      have hnd := nodesAt_rootAddr_nodup ctx (by omega : k ≤ H)
      have hm : ((tree.nodesAt k).map NTree.rootAddr)[j1]'(by simpa using hj1) =
          ((tree.nodesAt k).map NTree.rootAddr)[j]'(by simp; omega) := by
        simp only [List.getElem_map]; rw [hget1, hgetL']
      exact (List.Nodup.getElem_inj_iff hnd).mp hm
    subst hjEq
    have hspL' := tree.inOrder_split_at (by omega : k ≤ H) hj1
    rw [hgetL'] at hspL'
    have hleftOk : ∀ it ∈ tree.leftOfAt k j1, it.key ≤ x := by
      intro it hit
      have hdropLen : L.children.dropLast.length = L.items.length := by
        have := L.hlen; simp [List.length_dropLast]; omega
      have htakeEq : L.items.take L.children.dropLast.length = L.items := List.take_of_length_le (by omega)
      have hINe : L.items ≠ [] := fun e => by have := L.hlo; simp [e] at this
      have hpw' := ctx.hsorted
      rw [hspL', hleft1] at hpw'
      change List.Pairwise (· < ·) ((tree.leftOfAt (k + 1) i ++
        interleavePrefix (L.children.dropLast.map NTree.inOrder) (L.items.take L.children.dropLast.length) ++
        L'.inOrder ++ tree.rightOfAt k j1).map Item.key) at hpw'
      rw [htakeEq] at hpw'
      have hleLast := interleavePrefix_last_ge (cs := L.children.dropLast.map NTree.inOrder) (its := L.items)
        (by rw [List.length_map, hdropLen]) hINe (pre := tree.leftOfAt (k + 1) i) (suf := L'.inOrder ++ tree.rightOfAt k j1)
        (by simpa [List.append_assoc] using hpw') it (by rw [hleft1, htakeEq] at hit; exact hit)
      exact le_trans hleLast hp.hleft
    have hrightOk : ∀ it ∈ tree.rightOfAt k j1, x < it.key := fun it hit =>
      lt_trans hltL ((pairwise_lt_mem_le (hspL' ▸ ctx.hsorted) L'.lastItem_mem_inOrder).2 it hit)
    refine ⟨regF, Step.exec_seq hstLC (Step.exec_seq hstRC (Step.exec_seq hstLL (Step.exec_seq hstKL
        (Step.exec_ifLt_true (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey)
          (by dsimp only [reg4']; eval_upd) hltL hstBr)))),
      .inr ⟨j1, ⟨by omega, hj1,
        by dsimp only [regF, rB, rA, reg4', reg3, reg2, reg1]; eval_upd; exact hp.hnull,
        by dsimp only [regF, rB, rA, reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey,
        by dsimp only [regF, rB, rA]; eval_upd; rw [hgetL'],
        by dsimp only [regF, rB]; eval_upd, hleftOk, hrightOk⟩, by dsimp only [regF]; eval_upd⟩⟩
  · -- False branch (`L'.lastItem.key ≤ x`): compare `x` with `R'.firstItem.key`!
    have hgeL' : L'.lastItem.key ≤ x := not_lt.mp hltL
    have hfiR' : optPtr (R'.nodeItems[0]?.map Item.addr) = .ptr R'.firstItem.addr := by
      rw [R'.firstItem_eq_getElem]; rfl
    let reg5' := Function.update reg4' reg11 (.ptr R'.firstItem.addr)
    have hstRI : (Step.read reg8 item0Field reg11).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg8 item0Field reg11 (s := ⟨reg4', owned ∪ frame⟩)
        (by dsimp only [reg4', reg3, reg2]; eval_upd) (lookup_union_owned hlR')
      rw [Store.put, hi0R', hfiR'] at h0; exact h0
    obtain ⟨rItR, hlItR, _, _, _, _, _, hloItR, _, _⟩ := hitsR' R'.firstItem (firstItem_mem_nodeItems R')
    let reg6' := Function.update reg5' reg12 (.scalar R'.firstItem.key)
    have hstKR : (Step.read reg11 lowField reg12).exec ⟨reg5', owned ∪ frame⟩ = some ⟨reg6', owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg11 lowField reg12 (s := ⟨reg5', owned ∪ frame⟩)
        (by dsimp only [reg5']; eval_upd) (lookup_union_owned hlItR)
      rw [Store.put, hloItR] at h0; exact h0
    by_cases hltR : x < R'.firstItem.key
    · -- Continue pair descent `(L', R')` at height `k`!
      let rA := Function.update reg6' reg5 (.ptr L'.rootAddr)
      let rB := Function.update rA reg6 (.ptr R'.rootAddr)
      let regF := Function.update rB reg4 (rL' child0Field)
      have hstBr : (Step.seqList [.copy reg7 reg5, .copy reg8 reg6, .read reg5 child0Field reg4]).exec
          ⟨reg6', owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
        have h7 : reg6' reg7 = .ptr L'.rootAddr := by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd
        have h8 : rA reg8 = .ptr R'.rootAddr := by dsimp only [rA, reg6', reg5', reg4', reg3, reg2]; eval_upd
        have h5 : (Step.read reg5 child0Field reg4).exec ⟨rB, owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
          have h0 := Step.exec_read reg5 child0Field reg4 (s := ⟨rB, owned ∪ frame⟩)
            (by dsimp only [rB, rA]; eval_upd) (lookup_union_owned hlL')
          rw [Store.put] at h0; exact h0
        exact Step.exec_seq (u := ⟨rA, owned ∪ frame⟩) (by simp [Step.exec, Store.put, h7, rA])
          (Step.exec_seq (u := ⟨rB, owned ∪ frame⟩) (by simp [Step.exec, Store.put, h8, rB]) h5)
      refine ⟨regF, Step.exec_seq hstLC (Step.exec_seq hstRC (Step.exec_seq hstLL (Step.exec_seq hstKL
          (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey)
            (by dsimp only [reg4']; eval_upd) hltL
            (Step.exec_seq hstRI (Step.exec_seq hstKR (Step.exec_ifLt_true
              (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey)
              (by dsimp only [reg6']; eval_upd) hltR hstBr))))))),
        .inl ⟨j, ⟨by omega, hj,
          by dsimp only [regF, rB, rA, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hp.hnull,
          by dsimp only [regF, rB, rA, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey,
          by dsimp only [regF, rB, rA]; eval_upd; rw [hgetL'],
          by dsimp only [regF, rB]; eval_upd; rw [hgetR'],
          fun hz => by dsimp only [regF]; eval_upd; exact hc0L'Z hz,
          fun hpk => by dsimp only [regF]; eval_upd; cases k with | zero => omega | succ m => exact hc0L'Ne m rfl,
          by rw [hgetL']; exact hgeL', by rw [hgetR']; exact hltR⟩⟩⟩
    · -- Switch to `SingleInv k (j + 1)` for `R'`!
      have hgeR' : R'.firstItem.key ≤ x := not_lt.mp hltR
      let rA := Function.update reg6' reg5 (.ptr R'.rootAddr)
      let rB := Function.update rA reg6 .nil
      let regF := Function.update rB reg4 .nil
      have hstBr : (Step.seqList [.copy reg8 reg5, .clear reg6, .clear reg4]).exec ⟨reg6', owned ∪ frame⟩ =
          some ⟨regF, owned ∪ frame⟩ := by
        have h8 : reg6' reg8 = .ptr R'.rootAddr := by dsimp only [reg6', reg5', reg4', reg3, reg2]; eval_upd
        exact Step.exec_seq (u := ⟨rA, owned ∪ frame⟩) (by simp [Step.exec, Store.put, h8, rA])
          (Step.exec_seq (u := ⟨rB, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rB])
            (by simp [Step.seqList, Step.exec, Store.put, regF]))
      have hRch : R.children = [] ++ [R'] ++ R.children.tail := by
        simp only [List.nil_append, List.singleton_append]; exact (List.cons_head_tail hRne).symm
      obtain ⟨j2, hj2, hget2, _, hright2⟩ := tree.nodesAt_child_split hle hi hRch
      have hjEq : j2 = j + 1 := by
        have hnd := nodesAt_rootAddr_nodup ctx (by omega : k ≤ H)
        have hm : ((tree.nodesAt k).map NTree.rootAddr)[j2]'(by simpa using hj2) =
            ((tree.nodesAt k).map NTree.rootAddr)[j + 1]'(by simpa using hj) := by
          simp only [List.getElem_map]; rw [hget2, hgetR']
        exact (List.Nodup.getElem_inj_iff hnd).mp hm
      subst hjEq
      have hspR' := tree.inOrder_split_at (by omega : k ≤ H) hj
      rw [hgetR'] at hspR'
      have hleftOk : ∀ it ∈ tree.leftOfAt k (j + 1), it.key ≤ x := fun it hit =>
        le_of_lt (lt_of_lt_of_le ((pairwise_lt_mem_le (hspR' ▸ ctx.hsorted) R'.firstItem_mem_inOrder).1 it hit) hgeR')
      have hrightOk : ∀ it ∈ tree.rightOfAt k (j + 1), x < it.key := by
        intro it hit
        have hINe : R.items ≠ [] := fun e => by have := R.hlo; simp [e] at this
        have htailLen : R.children.tail.length = R.items.length := by
          have := R.hlen; simp [List.length_tail]; omega
        have hpw' := ctx.hsorted
        rw [hspR', hright2] at hpw'
        simp only [List.length_nil, List.drop_zero] at hright2 hpw'
        have hgeFirst := interleaveSuffix_head_le (its := R.items) (cs := R.children.tail.map NTree.inOrder)
          (by rw [List.length_map, htailLen]) hINe (pre := tree.leftOfAt k (j + 1) ++ R'.inOrder) (suf := tree.rightOfAt (k + 1) (i + 1))
          (by simpa [List.append_assoc] using hpw') it (by rw [hright2] at hit; exact hit)
        have hhdEq : R.items.head hINe = R.firstItem := List.head_eq_getElem hINe
        rw [hhdEq] at hgeFirst
        exact lt_of_lt_of_le hp.hright hgeFirst
      refine ⟨regF, Step.exec_seq hstLC (Step.exec_seq hstRC (Step.exec_seq hstLL (Step.exec_seq hstKL
          (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey)
            (by dsimp only [reg4']; eval_upd) hltL
            (Step.exec_seq hstRI (Step.exec_seq hstKR (Step.exec_ifLt_false
              (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey)
              (by dsimp only [reg6']; eval_upd) hltR hstBr))))))),
        .inr ⟨j + 1, ⟨by omega, hj,
          by dsimp only [regF, rB, rA, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hp.hnull,
          by dsimp only [regF, rB, rA, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hp.hkey,
          by dsimp only [regF, rB, rA]; eval_upd; rw [hgetR'],
          by dsimp only [regF, rB]; eval_upd, hleftOk, hrightOk⟩, by dsimp only [regF]; eval_upd⟩⟩

/-- Phase 3 loop verification: telescopes pair descent `(h → hS)` in `≤ (h - hS) * (cost + 3) + 1` work! -/
theorem searchPairLoop_runs {H : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) :
    ∀ (h i : ℕ) (reg : Fin R → Word),
      PairInv tree x h i reg →
      ∃ (reg' : Fin R → Word) (work : ℕ),
        searchPairLoop.Runs ⟨reg, owned ∪ frame⟩ ⟨reg', owned ∪ frame⟩ work (owned ∪ frame).keys.card ∧
        (((∃ j, PairInv tree x 0 j reg') ∧ work ≤ h * (searchPairStep.cost + 3) + 1) ∨
          (∃ hS j, hS ≤ h ∧ SingleInv tree x hS j reg' ∧ reg' reg4 = .nil ∧
            work ≤ (h - hS) * (searchPairStep.cost + 3) + 1)) := by
  intro h
  induction h with
  | zero =>
      intro i reg hp
      exact ⟨reg, 1, whileNeq_done (by change reg reg4 = reg rNull; rw [hp.hguard0 rfl, hp.hnull]),
        .inl ⟨⟨i, hp⟩, by simp⟩⟩
  | succ k ih =>
      intro i reg hp
      have hne4 : (⟨reg, owned ∪ frame⟩ : Store24).reg reg4 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
        change reg reg4 ≠ reg rNull; rw [hp.hnull]; exact hp.hguardS (by omega)
      obtain ⟨reg1, hst, hpost⟩ := searchPairStep_exec (frame := frame) ctx hp
      have hstepRun := (searchPairStep.sound rGuard hst).1
      rw [searchPairStep_allocs, Nat.add_zero] at hstepRun
      rcases hpost with ⟨j, hp1⟩ | ⟨j, hs1, h41⟩
      · obtain ⟨regF, workR, hrestRun, hrestPost⟩ := ih j reg1 hp1
        have hfull := whileNeq_step hne4 hstepRun hrestRun
        rcases hrestPost with ⟨hpF, hwF⟩ | ⟨hS, j', hleS, hsF, h4F, hwF⟩
        · exact ⟨regF, searchPairStep.cost + 2 + workR,
            hfull.mono (by omega) (by simp only [Store.size, max_self]; exact le_rfl),
            .inl ⟨hpF, by rw [Nat.succ_mul]; omega⟩⟩
        · refine ⟨regF, searchPairStep.cost + 2 + workR,
            hfull.mono (by omega) (by simp only [Store.size, max_self]; exact le_rfl),
            .inr ⟨hS, j', by omega, hsF, h4F, ?_⟩⟩
          have hsub : k + 1 - hS = (k - hS) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]; omega
      · have hdone : searchPairLoop.Runs ⟨reg1, owned ∪ frame⟩ ⟨reg1, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
          whileNeq_done (by change reg1 reg4 = reg1 rNull; rw [h41, hs1.hnull])
        have hfull := whileNeq_step hne4 hstepRun hdone
        refine ⟨reg1, searchPairStep.cost + 2 + 1,
          hfull.mono (by omega) (by simp only [Store.size, max_self]; exact le_rfl),
          .inr ⟨k, j, by omega, hs1, h41, ?_⟩⟩
        have hsub : k + 1 - k = 1 := by omega
        rw [hsub, Nat.one_mul]; omega

/-- Helper: every item in `t.inOrder` is stored in `owned` under some host node. -/
theorem NTree.item_stored_of_mem_inOrder {owned : Rows} :
    ∀ {h par : ℕ} (t : NTree h), t.NodesStored owned par →
      ∀ it ∈ t.inOrder, ∃ host, ItemStored owned host it
  | 0, _, t, ⟨_, hits⟩, it, hit => ⟨t.addr, hits it hit⟩
  | k + 1, _, t, ⟨_, hits, hcs⟩, it, hit => by
      have hlen : (t.children.map NTree.inOrder).length = t.items.length + 1 := by simp [t.hlen]
      rcases mem_interleave_cases (t.children.map NTree.inOrder) t.items hlen hit with
          ⟨i, hiM, hmemC⟩ | ⟨i, hiI, rfl⟩
      · have hi : i < t.children.length := by simpa using hiM
        rw [List.getElem_map] at hmemC
        exact NTree.item_stored_of_mem_inOrder (t.children[i]'hi) (hcs _ (List.getElem_mem hi)) it hmemC
      · exact ⟨t.addr, hits _ (List.getElem_mem hiI)⟩

/-- Phase 4 execution: resolves height-0 pair `(L_0, R_0)` into `DoneInv`, or primes `reg4 := u.child0`
for single-node descent. -/
theorem searchPairFinishStep_exec {H hS : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg : Fin R → Word} (ctx : SearchCtx tree owned x)
    (hpre : DoneInv tree x reg ∨ (∃ j, PairInv tree x 0 j reg) ∨ (∃ j, SingleInv tree x hS j reg)) :
    ∃ reg',
      searchPairFinishStep.exec ⟨reg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
      (DoneInv tree x reg' ∨
        (∃ j, SingleInv tree x hS j reg' ∧
          (hS = 0 → reg' reg4 = .nil) ∧ (0 < hS → reg' reg4 ≠ .nil))) := by
  rcases hpre with hdone | ⟨j, hp⟩ | ⟨j, hs⟩
  · -- Already done (`reg5 = nil`)!
    exact ⟨reg, Step.exec_ifEq_true (by change reg reg5 = reg rNull; rw [hdone.hreg5, hdone.hnull]) rfl,
      .inl hdone⟩
  · -- Height-0 pair `(L, R)`: resolve `sep = L.lastItem.nextField`!
    have hj := hp.hi
    let L : NTree 0 := (tree.nodesAt 0)[j]'(by omega)
    let R : NTree 0 := (tree.nodesAt 0)[j + 1]'hj
    have hsepIdx : j < (tree.sepsAt 0).length := by have := tree.nodesAt_length_eq 0 (Nat.zero_le H); omega
    let sep : Item := (tree.sepsAt 0)[j]'hsepIdx
    have hLne : L.items ≠ [] := fun e => by have := L.hlo; simp [e] at this
    have hRne : R.items ≠ [] := fun e => by have := R.hlo; simp [e] at this
    have hsp := tree.inOrder_split_pair (Nat.zero_le H) hj
    have hLsp : L.inOrder = L.items.dropLast ++ [L.lastItem] := (List.dropLast_append_getLast hLne).symm
    have hRsp : R.inOrder = [R.firstItem] ++ R.items.tail := by
      change R.items = [R.items[0]'(by have := R.hlo; omega)] ++ R.items.tail
      rw [← List.head_eq_getElem hRne]; simp [List.cons_head_tail hRne]
    let preL := tree.leftOfAt 0 j ++ L.items.dropLast
    let sufR := R.items.tail ++ tree.rightOfAt 0 (j + 1)
    have hinSp : tree.inOrder = preL ++ [L.lastItem, sep, R.firstItem] ++ sufR := by
      change tree.inOrder = tree.leftOfAt 0 j ++ L.inOrder ++ [sep] ++ R.inOrder ++ tree.rightOfAt 0 (j + 1) at hsp
      rw [hsp, hLsp, hRsp]; simp [preL, sufR, List.append_assoc]
    obtain ⟨pL, hpLSt, _, _⟩ := tree.nodesAt_stored 0 tree.rootAddr (Nat.zero_le H) ctx.hnodes L (List.getElem_mem _)
    have hstLast := readLastItemStep_exec (rNode := reg5) (rDst := reg7) (reg := reg) (frame := frame)
      (by decide) (by decide) hp.hreg5 hp.hnull hpLSt
    let reg1 := Function.update reg reg7 (.ptr L.lastItem.addr)
    obtain ⟨rLL, hlLL, _, _, _, _, _, _, _, _⟩ := nodesAt_item_stored ctx (Nat.zero_le H) (by omega : j < (tree.nodesAt 0).length) (lastItem_mem_nodeItems L)
    -- Extract `rLL nextField = .ptr sep.addr` from `ctx.hdllI`!
    have hrLLNext : rLL nextField = .ptr sep.addr := by
      have hidxM : preL.length < (tree.inOrder.map Item.addr).length := by rw [hinSp]; simp
      obtain ⟨rx, hlx, _, hnx⟩ := ctx.hdllI preL.length hidxM
      have hgetL : (tree.inOrder.map Item.addr)[preL.length]'hidxM = L.lastItem.addr := by
        have hg : (tree.inOrder.map Item.addr)[preL.length]? = some L.lastItem.addr := by
          rw [hinSp]; simp only [List.map_append, List.map_cons, List.map_nil]
          rw [List.append_assoc (preL.map Item.addr), List.getElem?_append_right (by simp)]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hidxM).symm.trans hg)
      rw [hgetL] at hlx
      have hreq : rx = rLL := Option.some.inj (hlx.symm.trans hlLL)
      rw [← hreq, hnx]
      have hgN : (tree.inOrder.map Item.addr)[preL.length + 1]? = some sep.addr := by
        rw [hinSp]; simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.append_assoc (preL.map Item.addr), List.getElem?_append_right (by simp)]; simp
      rw [hgN]; rfl
    let reg2 := Function.update reg1 reg8 (.ptr sep.addr)
    have hstNext : (Step.read reg7 nextField reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg7 nextField reg8 (s := ⟨reg1, owned ∪ frame⟩)
        (by dsimp only [reg1]; eval_upd) (lookup_union_owned hlLL)
      rw [Store.put, hrLLNext] at h0; exact h0
    have hsepIn : sep ∈ tree.inOrder := by rw [hinSp]; simp
    obtain ⟨_, rSep, hlSep, _, _, _, _, _, hloSep, _, _⟩ := tree.item_stored_of_mem_inOrder ctx.hnodes sep hsepIn
    let reg3 := Function.update reg2 reg9 (.scalar sep.key)
    have hstK : (Step.read reg8 lowField reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg8 lowField reg9 (s := ⟨reg2, owned ∪ frame⟩)
        (by dsimp only [reg2]; eval_upd) (lookup_union_owned hlSep)
      rw [Store.put, hloSep] at h0; exact h0
    have h5Ne : (⟨reg, owned ∪ frame⟩ : Store24).reg reg5 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
      change reg reg5 ≠ reg rNull; rw [hp.hreg5, hp.hnull]; simp
    have h6Ne : (⟨reg, owned ∪ frame⟩ : Store24).reg reg6 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
      change reg reg6 ≠ reg rNull; rw [hp.hreg6, hp.hnull]; simp
    by_cases hltS : x < sep.key
    · -- Predecessor is `L.lastItem`!
      have hpred : predWord tree.inOrder x = .ptr L.lastItem.addr := by
        have hsp1 : tree.inOrder = preL ++ [L.lastItem] ++ (sep :: R.firstItem :: sufR) := by
          rw [hinSp]; simp [List.append_assoc]
        refine predWord_of_split ctx.hsorted hsp1 hp.hleft (fun z hz => ?_)
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hltS
        · have hsp2 : tree.inOrder = (preL ++ [L.lastItem]) ++ [sep] ++ (R.firstItem :: sufR) := by
            rw [hinSp]; simp [List.append_assoc]
          exact lt_trans hltS (pairwise_lt_append_right (hsp2 ▸ ctx.hsorted) z hz')
      let rA := Function.update reg3 rItem (.ptr L.lastItem.addr)
      let rB := Function.update rA reg5 .nil
      let rC := Function.update rB reg6 .nil
      let regF := Function.update rC reg4 .nil
      have hstEnd : (Step.seqList [.ifLt rKey reg9 (.copy reg7 rItem) (.copy reg8 rItem),
          .clear reg5, .clear reg6, .clear reg4]).exec ⟨reg3, owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
        have h7 : reg3 reg7 = .ptr L.lastItem.addr := by dsimp only [reg3, reg2, reg1]; eval_upd
        exact Step.exec_seq (u := ⟨rA, owned ∪ frame⟩)
          (Step.exec_ifLt_true (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hp.hkey)
            (by dsimp only [reg3]; eval_upd) hltS (by simp [Step.exec, Store.put, h7, rA]))
          (Step.exec_seq (u := ⟨rB, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rB])
            (Step.exec_seq (u := ⟨rC, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rC])
              (by simp [Step.seqList, Step.exec, Store.put, regF])))
      refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_ifEq_false h6Ne
          (Step.exec_seq hstLast (Step.exec_seq hstNext (Step.exec_seq hstK hstEnd)))),
        .inl ⟨by dsimp only [regF, rC, rB, rA, reg3, reg2, reg1]; eval_upd; exact hp.hnull,
          by dsimp only [regF, rC, rB, rA, reg3, reg2, reg1]; eval_upd; exact hp.hkey,
          by dsimp only [regF]; eval_upd,
          by dsimp only [regF, rC, rB]; eval_upd,
          by dsimp only [regF, rC]; eval_upd,
          by dsimp only [regF, rC, rB, rA]; eval_upd; exact hpred.symm⟩⟩
    · -- Predecessor is `sep` (`sep.key ≤ x < R.firstItem.key`)!
      have hgeS : sep.key ≤ x := not_lt.mp hltS
      have hpred : predWord tree.inOrder x = .ptr sep.addr := by
        have hsp1 : tree.inOrder = (preL ++ [L.lastItem]) ++ [sep] ++ (R.firstItem :: sufR) := by
          rw [hinSp]; simp [List.append_assoc]
        refine predWord_of_split ctx.hsorted hsp1 hgeS (fun z hz => ?_)
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hp.hright
        · have hsp2 : tree.inOrder = (preL ++ [L.lastItem, sep]) ++ [R.firstItem] ++ sufR := by
            rw [hinSp]; simp [List.append_assoc]
          exact lt_trans hp.hright (pairwise_lt_append_right (hsp2 ▸ ctx.hsorted) z hz')
      let rA := Function.update reg3 rItem (.ptr sep.addr)
      let rB := Function.update rA reg5 .nil
      let rC := Function.update rB reg6 .nil
      let regF := Function.update rC reg4 .nil
      have hstEnd : (Step.seqList [.ifLt rKey reg9 (.copy reg7 rItem) (.copy reg8 rItem),
          .clear reg5, .clear reg6, .clear reg4]).exec ⟨reg3, owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
        have h8 : reg3 reg8 = .ptr sep.addr := by dsimp only [reg3, reg2]; eval_upd
        exact Step.exec_seq (u := ⟨rA, owned ∪ frame⟩)
          (Step.exec_ifLt_false (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hp.hkey)
            (by dsimp only [reg3]; eval_upd) hltS (by simp [Step.exec, Store.put, h8, rA]))
          (Step.exec_seq (u := ⟨rB, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rB])
            (Step.exec_seq (u := ⟨rC, owned ∪ frame⟩) (by simp [Step.exec, Store.put, rC])
              (by simp [Step.seqList, Step.exec, Store.put, regF])))
      refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_ifEq_false h6Ne
          (Step.exec_seq hstLast (Step.exec_seq hstNext (Step.exec_seq hstK hstEnd)))),
        .inl ⟨by dsimp only [regF, rC, rB, rA, reg3, reg2, reg1]; eval_upd; exact hp.hnull,
          by dsimp only [regF, rC, rB, rA, reg3, reg2, reg1]; eval_upd; exact hp.hkey,
          by dsimp only [regF]; eval_upd,
          by dsimp only [regF, rC, rB]; eval_upd,
          by dsimp only [regF, rC]; eval_upd,
          by dsimp only [regF, rC, rB, rA]; eval_upd; exact hpred.symm⟩⟩
  · -- Single node `u = (tree.nodesAt hS)[j]`: read `reg4 := u.child0Field`!
    let u := (tree.nodesAt hS)[j]'hs.hi
    obtain ⟨pU, hpUSt, _, _⟩ := tree.nodesAt_stored hS tree.rootAddr hs.hle ctx.hnodes u (List.getElem_mem hs.hi)
    obtain ⟨rU, hlU, _, _, _, _, hc0Z, hc0Ne, _⟩ := u.node_row_stored hpUSt
    let regF := Function.update reg reg4 (rU child0Field)
    have hstC0 : (Step.read reg5 child0Field reg4).exec ⟨reg, owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg5 child0Field reg4 (s := ⟨reg, owned ∪ frame⟩) hs.hreg5 (lookup_union_owned hlU)
      rw [Store.put] at h0; exact h0
    have h5Ne : (⟨reg, owned ∪ frame⟩ : Store24).reg reg5 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
      change reg reg5 ≠ reg rNull; rw [hs.hreg5, hs.hnull]; simp
    have h6Eq : (⟨reg, owned ∪ frame⟩ : Store24).reg reg6 = (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
      change reg reg6 = reg rNull; rw [hs.hreg6, hs.hnull]
    refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_ifEq_true h6Eq hstC0),
      .inr ⟨j, ⟨hs.hle, hs.hi,
        by dsimp only [regF]; eval_upd; exact hs.hnull,
        by dsimp only [regF]; eval_upd; exact hs.hkey,
        by dsimp only [regF]; eval_upd; exact hs.hreg5,
        by dsimp only [regF]; eval_upd; exact hs.hreg6, hs.hleft, hs.hright⟩,
        fun hz => by dsimp only [regF]; eval_upd; exact hc0Z hz,
        fun hp => by dsimp only [regF]; eval_upd; cases hS with | zero => omega | succ m => exact hc0Ne m rfl⟩⟩

/-- Shared child-descent helper for `searchSingleStep_exec`: proves `SingleInv k j` for any child
`c` of `u = (tree.nodesAt (k + 1))[i]` given the adjacent bounding items in `u.items`! -/
private theorem singleDescend_child {H k i : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg regMid : Fin R → Word} (ctx : SearchCtx tree owned x)
    (hs : SingleInv tree x (k + 1) i reg)
    {c : NTree k} {lCs rCs : List (NTree k)}
    (hch : ((tree.nodesAt (k + 1))[i]'hs.hi).children = lCs ++ [c] ++ rCs)
    (hregNull : regMid rNull = .nil) (hregKey : regMid rKey = .scalar x)
    (hreg5 : regMid reg5 = .ptr c.rootAddr) (hreg6 : regMid reg6 = .nil)
    (hlBound : ∀ (hne : ((tree.nodesAt (k + 1))[i]'hs.hi).items.take lCs.length ≠ []),
      ((((tree.nodesAt (k + 1))[i]'hs.hi).items.take lCs.length).getLast hne).key ≤ x)
    (hrBound : ∀ (hne : ((tree.nodesAt (k + 1))[i]'hs.hi).items.drop lCs.length ≠ []),
      x < ((((tree.nodesAt (k + 1))[i]'hs.hi).items.drop lCs.length).head hne).key) :
    ∃ (j : ℕ) (regF : Fin R → Word),
      (Step.read reg5 child0Field reg4).exec ⟨regMid, owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ ∧
      SingleInv tree x k j regF ∧
      (k = 0 → regF reg4 = .nil) ∧ (0 < k → regF reg4 ≠ .nil) := by
  have hle := hs.hle
  let u := (tree.nodesAt (k + 1))[i]'hs.hi
  obtain ⟨j, hj, hgetC, hleftJ, hrightJ⟩ := tree.nodesAt_child_split hs.hle hs.hi hch
  obtain ⟨pC, hpCSt, _, _⟩ := tree.nodesAt_stored k tree.rootAddr (by omega) ctx.hnodes c (hgetC ▸ List.getElem_mem hj)
  obtain ⟨rC, hlC, _, _, _, _, hc0Z, hc0Ne, _⟩ := c.node_row_stored hpCSt
  let regF := Function.update regMid reg4 (rC child0Field)
  have hstC0 : (Step.read reg5 child0Field reg4).exec ⟨regMid, owned ∪ frame⟩ = some ⟨regF, owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg5 child0Field reg4 (s := ⟨regMid, owned ∪ frame⟩) hreg5 (lookup_union_owned hlC)
    rw [Store.put] at h0; exact h0
  have hloU := u.hlo
  have hdegU := u.hlen; rw [show u.children = lCs ++ [c] ++ rCs from hch] at hdegU; simp at hdegU
  have hspC := tree.inOrder_split_at (by omega : k ≤ H) hj
  rw [hgetC] at hspC
  have hleftOk : ∀ it ∈ tree.leftOfAt k j, it.key ≤ x := by
    intro it hit
    by_cases hne : u.items.take lCs.length = []
    · have hl0 : lCs = [] := List.eq_nil_of_length_eq_zero (by
        have hlen0 := congrArg List.length hne
        simp only [List.length_take, List.length_nil, Nat.min_eq_zero_iff] at hlen0
        omega)
      rw [hleftJ, hne, hl0] at hit; simp [interleavePrefix] at hit
      exact hs.hleft it hit
    · have hpw' := ctx.hsorted
      rw [hspC, hleftJ] at hpw'
      have hleLast := interleavePrefix_last_ge (cs := lCs.map NTree.inOrder) (its := u.items.take lCs.length)
        (by simp; omega) hne (pre := tree.leftOfAt (k + 1) i) (suf := c.inOrder ++ tree.rightOfAt k j)
        (by simpa [List.append_assoc] using hpw') it (by rw [hleftJ] at hit; exact hit)
      exact le_trans hleLast (hlBound hne)
  have hrightOk : ∀ it ∈ tree.rightOfAt k j, x < it.key := by
    intro it hit
    by_cases hne : u.items.drop lCs.length = []
    · have hr0 : rCs = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hne; simp at this; omega)
      rw [hrightJ, hne, hr0] at hit; simp [interleaveSuffix] at hit
      exact hs.hright it hit
    · have hpw' := ctx.hsorted
      rw [hspC, hrightJ] at hpw'
      have hgeFirst := interleaveSuffix_head_le (its := u.items.drop lCs.length) (cs := rCs.map NTree.inOrder)
        (by simp; omega) hne (pre := tree.leftOfAt k j ++ c.inOrder) (suf := tree.rightOfAt (k + 1) i)
        (by simpa [List.append_assoc] using hpw') it (by rw [hrightJ] at hit; exact hit)
      exact lt_of_lt_of_le (hrBound hne) hgeFirst
  exact ⟨j, regF, hstC0,
    ⟨by omega, hj,
      by dsimp only [regF]; eval_upd; exact hregNull,
      by dsimp only [regF]; eval_upd; exact hregKey,
      by dsimp only [regF]; eval_upd; rw [hreg5, hgetC],
      by dsimp only [regF]; eval_upd; exact hreg6,
      hleftOk, hrightOk⟩,
    fun hz => by dsimp only [regF]; eval_upd; exact hc0Z hz,
    fun hpk => by dsimp only [regF]; eval_upd; cases k with | zero => omega | succ m => exact hc0Ne m rfl⟩

/-- Phase 5 single-step execution: descends `SingleInv (k + 1) i` to `SingleInv k j`. -/
theorem searchSingleStep_exec {H k i : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg : Fin R → Word} (ctx : SearchCtx tree owned x)
    (hs : SingleInv tree x (k + 1) i reg) :
    ∃ (j : ℕ) (reg' : Fin R → Word),
      searchSingleStep.exec ⟨reg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
      SingleInv tree x k j reg' ∧
      (k = 0 → reg' reg4 = .nil) ∧ (0 < k → reg' reg4 ≠ .nil) := by
  let u : NTree (k + 1) := (tree.nodesAt (k + 1))[i]'hs.hi
  obtain ⟨pU, hpUSt, _, _⟩ := tree.nodesAt_stored (k + 1) tree.rootAddr hs.hle ctx.hnodes u (List.getElem_mem hs.hi)
  obtain ⟨⟨rU, hlU, _, hc0U, hc1U, hc2U, hc3U, hi0U, hi1U, hi2U⟩, hitsU, _⟩ := hpUSt
  have hloU := u.hlo; have hhiU := u.hhi; have hlenU := u.hlen
  -- Decompose `u.items` and `u.children` into 1..3 items and 2..4 children!
  have hneI : u.items ≠ [] := fun e => by simp [e] at hloU
  have hneC0 : u.children ≠ [] := fun e => by simp [e] at hlenU
  rcases List.exists_cons_of_ne_nil hneI with ⟨a0, itR1, hI0⟩
  rcases List.exists_cons_of_ne_nil hneC0 with ⟨c0, chR1, hC0⟩
  have hneC1 : chR1 ≠ [] := fun e => by rw [hC0, hI0, e] at hlenU; simp at hlenU
  rcases List.exists_cons_of_ne_nil hneC1 with ⟨c1, chR2, hC1⟩
  have hC01 : u.children = c0 :: c1 :: chR2 := by rw [hC0, hC1]
  obtain ⟨rA0, hlA0, _, _, _, _, _, hloA0, _, _⟩ := hitsU a0 (by rw [hI0]; simp)
  let reg1 := Function.update reg reg7 (.ptr a0.addr)
  let reg2 := Function.update reg1 reg8 (.scalar a0.key)
  have hst1 : (Step.read reg5 item0Field reg7).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg5 item0Field reg7 (s := ⟨reg, owned ∪ frame⟩) hs.hreg5 (lookup_union_owned hlU)
    rw [Store.put, hi0U, hI0] at h0; exact h0
  have hst2 : (Step.read reg7 lowField reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h0 := Step.exec_read reg7 lowField reg8 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd) (lookup_union_owned hlA0)
    rw [Store.put, hloA0] at h0; exact h0
  by_cases hlt0 : x < a0.key
  · -- Descend to `c0`!
    let regM := Function.update reg2 reg5 (.ptr c0.rootAddr)
    have hstC0 : (Step.read reg5 child0Field reg5).exec ⟨reg2, owned ∪ frame⟩ = some ⟨regM, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg5 child0Field reg5 (s := ⟨reg2, owned ∪ frame⟩)
        (by dsimp only [reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
      rw [Store.put, hc0U, hC01] at h0; exact h0
    obtain ⟨j, regF, hstF, hsF, h4Z, h4Ne⟩ := singleDescend_child (regMid := regM) ctx hs (lCs := []) (c := c0) (rCs := c1 :: chR2)
      (by simpa using hC01) (by dsimp only [regM, reg2, reg1]; eval_upd; exact hs.hnull)
      (by dsimp only [regM, reg2, reg1]; eval_upd; exact hs.hkey)
      (by dsimp only [regM]; eval_upd) (by dsimp only [regM, reg2, reg1]; eval_upd; exact hs.hreg6)
      (fun hne => (hne rfl).elim) (fun _ => by change ((u.items).head _).key > x; simp only [hI0, List.head_cons]; exact hlt0)
    exact ⟨j, regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq
      (Step.exec_ifLt_true (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0 hstC0)
      hstF)), hsF, h4Z, h4Ne⟩
  · -- `a0.key ≤ x`: inspect `item1Field` (`itR1`)!
    have hge0 : a0.key ≤ x := not_lt.mp hlt0
    let reg3 := Function.update reg2 reg9 (optPtr (itR1[0]?.map Item.addr))
    have hst3 : (Step.read reg5 item1Field reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg5 item1Field reg9 (s := ⟨reg2, owned ∪ frame⟩)
        (by dsimp only [reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
      rw [Store.put, hi1U, hI0] at h0; exact h0
    cases hR1 : itR1 with
    | nil =>
        have hch2Nil : chR2 = [] := by rw [hC01, hI0, hR1] at hlenU; simpa using hlenU
        have h9Eq : reg3 reg9 = reg3 rNull := by dsimp only [reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR1]; rfl
        let regM := Function.update reg3 reg5 (.ptr c1.rootAddr)
        have hstC1 : (Step.read reg5 child1Field reg5).exec ⟨reg3, owned ∪ frame⟩ = some ⟨regM, owned ∪ frame⟩ := by
          have h0 := Step.exec_read reg5 child1Field reg5 (s := ⟨reg3, owned ∪ frame⟩)
            (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
          rw [Store.put, hc1U, hC01] at h0; exact h0
        obtain ⟨j, regF, hstF, hsF, h4Z, h4Ne⟩ := singleDescend_child (regMid := regM) ctx hs (lCs := [c0]) (c := c1) (rCs := [])
          (by rw [hC01, hch2Nil]; rfl) (by dsimp only [regM, reg3, reg2, reg1]; eval_upd; exact hs.hnull)
          (by dsimp only [regM, reg3, reg2, reg1]; eval_upd; exact hs.hkey)
          (by dsimp only [regM]; eval_upd) (by dsimp only [regM, reg3, reg2, reg1]; eval_upd; exact hs.hreg6)
          (fun _ => by change ((u.items.take 1).getLast _).key ≤ x; simp [hI0, hR1, hge0])
          (fun hne => by exfalso; apply hne; change u.items.drop 1 = []; simp [hI0, hR1])
        exact ⟨j, regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq
          (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
            (Step.exec_seq hst3 (Step.exec_ifEq_true h9Eq hstC1))) hstF)), hsF, h4Z, h4Ne⟩
    | cons a1 itR2 =>
        have hneC2 : chR2 ≠ [] := fun e => by rw [hC01, hI0, hR1, e] at hlenU; simp at hlenU
        rcases List.exists_cons_of_ne_nil hneC2 with ⟨c2, chR3, hC2⟩
        have hC012 : u.children = c0 :: c1 :: c2 :: chR3 := by rw [hC01, hC2]
        have h9Ne : reg3 reg9 ≠ reg3 rNull := by dsimp only [reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR1]; simp [optPtr]
        obtain ⟨rA1, hlA1, _, _, _, _, _, hloA1, _, _⟩ := hitsU a1 (by rw [hI0, hR1]; simp)
        let reg4' := Function.update reg3 reg10 (.scalar a1.key)
        have hst4 : (Step.read reg9 lowField reg10).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
          have h0 := Step.exec_read reg9 lowField reg10 (s := ⟨reg3, owned ∪ frame⟩)
            (by dsimp only [reg3]; eval_upd; rw [hR1]; rfl) (lookup_union_owned hlA1)
          rw [Store.put, hloA1] at h0; exact h0
        by_cases hlt1 : x < a1.key
        · let regM := Function.update reg4' reg5 (.ptr c1.rootAddr)
          have hstC1 : (Step.read reg5 child1Field reg5).exec ⟨reg4', owned ∪ frame⟩ = some ⟨regM, owned ∪ frame⟩ := by
            have h0 := Step.exec_read reg5 child1Field reg5 (s := ⟨reg4', owned ∪ frame⟩)
              (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
            rw [Store.put, hc1U, hC012] at h0; exact h0
          obtain ⟨j, regF, hstF, hsF, h4Z, h4Ne⟩ := singleDescend_child (regMid := regM) ctx hs (lCs := [c0]) (c := c1) (rCs := c2 :: chR3)
            (by rw [hC012]; rfl) (by dsimp only [regM, reg4', reg3, reg2, reg1]; eval_upd; exact hs.hnull)
            (by dsimp only [regM, reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
            (by dsimp only [regM]; eval_upd) (by dsimp only [regM, reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg6)
            (fun _ => by change ((u.items.take 1).getLast _).key ≤ x; simp [hI0, hR1, hge0])
            (fun _ => by change x < ((u.items.drop 1).head _).key; simp [hI0, hR1, hlt1])
          exact ⟨j, regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq
            (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
              (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                (Step.exec_ifLt_true (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                  (by dsimp only [reg4']; eval_upd) hlt1 hstC1))))) hstF)), hsF, h4Z, h4Ne⟩
        · have hge1 : a1.key ≤ x := not_lt.mp hlt1
          let reg5' := Function.update reg4' reg11 (optPtr (itR2[0]?.map Item.addr))
          have hst5 : (Step.read reg5 item2Field reg11).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
            have h0 := Step.exec_read reg5 item2Field reg11 (s := ⟨reg4', owned ∪ frame⟩)
              (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
            rw [Store.put, hi2U, hI0, hR1] at h0; exact h0
          cases hR2 : itR2 with
          | nil =>
              have hch3Nil : chR3 = [] := by rw [hC012, hI0, hR1, hR2] at hlenU; simpa using hlenU
              have h11Eq : reg5' reg11 = reg5' rNull := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR2]; rfl
              let regM := Function.update reg5' reg5 (.ptr c2.rootAddr)
              have hstC2 : (Step.read reg5 child2Field reg5).exec ⟨reg5', owned ∪ frame⟩ = some ⟨regM, owned ∪ frame⟩ := by
                have h0 := Step.exec_read reg5 child2Field reg5 (s := ⟨reg5', owned ∪ frame⟩)
                  (by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
                rw [Store.put, hc2U, hC012] at h0; exact h0
              obtain ⟨j, regF, hstF, hsF, h4Z, h4Ne⟩ := singleDescend_child (regMid := regM) ctx hs (lCs := [c0, c1]) (c := c2) (rCs := [])
                (by rw [hC012, hch3Nil]; rfl) (by dsimp only [regM, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hnull)
                (by dsimp only [regM, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                (by dsimp only [regM]; eval_upd) (by dsimp only [regM, reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg6)
                (fun _ => by change ((u.items.take 2).getLast _).key ≤ x; simp [hI0, hR1, hR2, hge1])
                (fun hne => by exfalso; apply hne; change u.items.drop 2 = []; simp [hI0, hR1, hR2])
              exact ⟨j, regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq
                (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
                  (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                    (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                      (by dsimp only [reg4']; eval_upd) hlt1
                      (Step.exec_seq hst5 (Step.exec_ifEq_true h11Eq hstC2))))))) hstF)), hsF, h4Z, h4Ne⟩
          | cons a2 itR3 =>
              have hR3Nil : itR3 = [] := List.eq_nil_of_length_eq_zero (by rw [hI0, hR1, hR2] at hhiU; simp at hhiU; omega)
              have hneC3 : chR3 ≠ [] := fun e => by rw [hC012, hI0, hR1, hR2, e] at hlenU; simp at hlenU
              rcases List.exists_cons_of_ne_nil hneC3 with ⟨c3, chR4, hC3⟩
              have hch4Nil : chR4 = [] := by rw [hC012, hC3, hI0, hR1, hR2, hR3Nil] at hlenU; simpa using hlenU
              have hC0123 : u.children = [c0, c1, c2, c3] := by rw [hC012, hC3, hch4Nil]
              have h11Ne : reg5' reg11 ≠ reg5' rNull := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR2]; simp [optPtr]
              obtain ⟨rA2, hlA2, _, _, _, _, _, hloA2, _, _⟩ := hitsU a2 (by rw [hI0, hR1, hR2]; simp)
              let reg6' := Function.update reg5' reg12 (.scalar a2.key)
              have hst6 : (Step.read reg11 lowField reg12).exec ⟨reg5', owned ∪ frame⟩ = some ⟨reg6', owned ∪ frame⟩ := by
                have h0 := Step.exec_read reg11 lowField reg12 (s := ⟨reg5', owned ∪ frame⟩)
                  (by dsimp only [reg5']; eval_upd; rw [hR2]; rfl) (lookup_union_owned hlA2)
                rw [Store.put, hloA2] at h0; exact h0
              by_cases hlt2 : x < a2.key
              · let regM := Function.update reg6' reg5 (.ptr c2.rootAddr)
                have hstC2 : (Step.read reg5 child2Field reg5).exec ⟨reg6', owned ∪ frame⟩ = some ⟨regM, owned ∪ frame⟩ := by
                  have h0 := Step.exec_read reg5 child2Field reg5 (s := ⟨reg6', owned ∪ frame⟩)
                    (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
                  rw [Store.put, hc2U, hC0123] at h0; exact h0
                obtain ⟨j, regF, hstF, hsF, h4Z, h4Ne⟩ := singleDescend_child (regMid := regM) ctx hs (lCs := [c0, c1]) (c := c2) (rCs := [c3])
                  (by rw [hC0123]; rfl) (by dsimp only [regM, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hnull)
                  (by dsimp only [regM, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                  (by dsimp only [regM]; eval_upd) (by dsimp only [regM, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg6)
                  (fun _ => by change ((u.items.take 2).getLast _).key ≤ x; simp [hI0, hR1, hR2, hge1])
                  (fun _ => by change x < ((u.items.drop 2).head _).key; simp [hI0, hR1, hR2, hlt2])
                exact ⟨j, regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq
                  (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
                    (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                      (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                        (by dsimp only [reg4']; eval_upd) hlt1
                        (Step.exec_seq hst5 (Step.exec_ifEq_false h11Ne (Step.exec_seq hst6
                          (Step.exec_ifLt_true (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                            (by dsimp only [reg6']; eval_upd) hlt2 hstC2))))))))) hstF)), hsF, h4Z, h4Ne⟩
              · have hge2 : a2.key ≤ x := not_lt.mp hlt2
                let regM := Function.update reg6' reg5 (.ptr c3.rootAddr)
                have hstC3 : (Step.read reg5 child3Field reg5).exec ⟨reg6', owned ∪ frame⟩ = some ⟨regM, owned ∪ frame⟩ := by
                  have h0 := Step.exec_read reg5 child3Field reg5 (s := ⟨reg6', owned ∪ frame⟩)
                    (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlU)
                  rw [Store.put, hc3U, hC0123] at h0; exact h0
                obtain ⟨j, regF, hstF, hsF, h4Z, h4Ne⟩ := singleDescend_child (regMid := regM) ctx hs (lCs := [c0, c1, c2]) (c := c3) (rCs := [])
                  (by rw [hC0123]; rfl) (by dsimp only [regM, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hnull)
                  (by dsimp only [regM, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                  (by dsimp only [regM]; eval_upd) (by dsimp only [regM, reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg6)
                  (fun _ => by change ((u.items.take 3).getLast _).key ≤ x; simp [hI0, hR1, hR2, hR3Nil, hge2])
                  (fun hne => by exfalso; apply hne; change u.items.drop 3 = []; simp [hI0, hR1, hR2, hR3Nil])
                exact ⟨j, regF, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq
                  (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
                    (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                      (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                        (by dsimp only [reg4']; eval_upd) hlt1
                        (Step.exec_seq hst5 (Step.exec_ifEq_false h11Ne (Step.exec_seq hst6
                          (Step.exec_ifLt_false (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                            (by dsimp only [reg6']; eval_upd) hlt2 hstC3))))))))) hstF)), hsF, h4Z, h4Ne⟩

/-- Phase 5 loop verification: descends `SingleInv hS j` to `SingleInv 0 j0` in `≤ hS * (cost + 3) + 1` work! -/
theorem searchSingleLoop_runs {H : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    (ctx : SearchCtx tree owned x) :
    ∀ (hS j : ℕ) (reg : Fin R → Word),
      SingleInv tree x hS j reg →
      (hS = 0 → reg reg4 = .nil) → (0 < hS → reg reg4 ≠ .nil) →
      ∃ (j0 : ℕ) (reg' : Fin R → Word) (work : ℕ),
        searchSingleLoop.Runs ⟨reg, owned ∪ frame⟩ ⟨reg', owned ∪ frame⟩ work (owned ∪ frame).keys.card ∧
        SingleInv tree x 0 j0 reg' ∧
        work ≤ hS * (searchSingleStep.cost + 3) + 1 := by
  intro hS
  induction hS with
  | zero =>
      intro j reg hs h4Z _
      exact ⟨j, reg, 1, whileNeq_done (by change reg reg4 = reg rNull; rw [h4Z rfl, hs.hnull]), hs, by simp⟩
  | succ k ih =>
      intro j reg hs _ h4Ne
      have hne4 : (⟨reg, owned ∪ frame⟩ : Store24).reg reg4 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
        change reg reg4 ≠ reg rNull; rw [hs.hnull]; exact h4Ne (by omega)
      obtain ⟨j1, reg1, hst, hs1, h41Z, h41Ne⟩ := searchSingleStep_exec (frame := frame) ctx hs
      have hstepRun := (searchSingleStep.sound rGuard hst).1
      rw [searchSingleStep_allocs, Nat.add_zero] at hstepRun
      obtain ⟨j0, regF, workR, hrestRun, hsF, hwF⟩ := ih j1 reg1 hs1 h41Z h41Ne
      have hfull := whileNeq_step hne4 hstepRun hrestRun
      exact ⟨j0, regF, searchSingleStep.cost + 2 + workR,
        hfull.mono (by omega) (by simp only [Store.size, max_self]; exact le_rfl),
        hsF, by rw [Nat.succ_mul]; omega⟩

/-- Phase 6 execution: extracts exact `predWord tree.inOrder x` from `DoneInv` or `SingleInv 0 j`! -/
theorem searchSingleFinishStep_exec {H : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg : Fin R → Word} (ctx : SearchCtx tree owned x)
    (hpre : DoneInv tree x reg ∨ ∃ j, SingleInv tree x 0 j reg) :
    ∃ reg',
      searchSingleFinishStep.exec ⟨reg, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ ∧
      reg' rItem = predWord tree.inOrder x := by
  rcases hpre with hdone | ⟨j, hs⟩
  · exact ⟨reg, Step.exec_ifEq_true (by change reg reg5 = reg rNull; rw [hdone.hreg5, hdone.hnull]) rfl, hdone.hres⟩
  · let leaf : NTree 0 := (tree.nodesAt 0)[j]'hs.hi
    obtain ⟨pL, hpLSt, _, _⟩ := tree.nodesAt_stored 0 tree.rootAddr (Nat.zero_le H) ctx.hnodes leaf (List.getElem_mem hs.hi)
    obtain ⟨⟨rL, hlL, _, _, _, _, _, hi0L, hi1L, hi2L⟩, hitsL⟩ := hpLSt
    have hloL := leaf.hlo; have hhiL := leaf.hhi
    have hneL : leaf.items ≠ [] := fun e => by simp [e] at hloL
    rcases List.exists_cons_of_ne_nil hneL with ⟨a0, itR1, hI0⟩
    obtain ⟨rA0, hlA0, _, _, _, _, _, hloA0, _, _⟩ := hitsL a0 (by rw [hI0]; simp)
    have h5Ne : (⟨reg, owned ∪ frame⟩ : Store24).reg reg5 ≠ (⟨reg, owned ∪ frame⟩ : Store24).reg rNull := by
      change reg reg5 ≠ reg rNull; rw [hs.hreg5, hs.hnull]; simp
    let reg1 := Function.update reg reg7 (.ptr a0.addr)
    let reg2 := Function.update reg1 reg8 (.scalar a0.key)
    have hst1 : (Step.read reg5 item0Field reg7).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg5 item0Field reg7 (s := ⟨reg, owned ∪ frame⟩) hs.hreg5 (lookup_union_owned hlL)
      rw [Store.put, hi0L, hI0] at h0; exact h0
    have hst2 : (Step.read reg7 lowField reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
      have h0 := Step.exec_read reg7 lowField reg8 (s := ⟨reg1, owned ∪ frame⟩)
        (by dsimp only [reg1]; eval_upd) (lookup_union_owned hlA0)
      rw [Store.put, hloA0] at h0; exact h0
    have hspL := tree.inOrder_split_at (Nat.zero_le H) hs.hi
    change tree.inOrder = tree.leftOfAt 0 j ++ leaf.items ++ tree.rightOfAt 0 j at hspL
    by_cases hlt0 : x < a0.key
    · -- `x < a0.key`: predecessor is `a0.prevField` (or `.nil` if `a0` is global minimum)!
      have hidxA0 : (tree.leftOfAt 0 j).length < (tree.inOrder.map Item.addr).length := by
        rw [hspL, hI0]; simp
      obtain ⟨rx, hlx, hpx, _⟩ := ctx.hdllI (tree.leftOfAt 0 j).length hidxA0
      have hget0 : (tree.inOrder.map Item.addr)[(tree.leftOfAt 0 j).length]'hidxA0 = a0.addr := by
        have hg : (tree.inOrder.map Item.addr)[(tree.leftOfAt 0 j).length]? = some a0.addr := by
          rw [hspL, hI0]; simp only [List.map_append, List.map_cons]
          rw [List.append_assoc ((tree.leftOfAt 0 j).map Item.addr), List.getElem?_append_right (by simp)]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hidxA0).symm.trans hg)
      rw [hget0] at hlx
      have hreq : rx = rA0 := Option.some.inj (hlx.symm.trans hlA0)
      rw [hreq] at hpx
      by_cases hleftNil : tree.leftOfAt 0 j = []
      · -- Global minimum (`leftOfAt = []`): `a0.prev = a0` → clear `rItem` to `.nil`!
        have hrPrev : rA0 prevField = .ptr a0.addr := by
          rw [hpx, hleftNil, List.length_nil, Nat.zero_sub, List.getElem?_eq_getElem (by rw [hspL, hI0, hleftNil]; simp)]
          have hg : (tree.inOrder.map Item.addr)[0]'(by rw [hspL, hI0, hleftNil]; simp) = a0.addr := by
            simp [hspL, hI0, hleftNil]
          rw [hg]; rfl
        let reg3 := Function.update reg2 reg9 (.ptr a0.addr)
        let regF := Function.update reg3 rItem .nil
        have hst3 : (Step.read reg7 prevField reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
          have h0 := Step.exec_read reg7 prevField reg9 (s := ⟨reg2, owned ∪ frame⟩)
            (by dsimp only [reg2, reg1]; eval_upd) (lookup_union_owned hlA0)
          rw [Store.put, hrPrev] at h0; exact h0
        have hpred : predWord tree.inOrder x = .nil := by
          refine predWord_nil_of_all_gt (fun z hz => ?_)
          have hsp0 : tree.inOrder = [] ++ [a0] ++ (itR1 ++ tree.rightOfAt 0 j) := by
            rw [hspL, hleftNil, hI0]; simp
          rw [hsp0] at hz
          rcases List.mem_append.mp hz with h1 | h2
          · rw [List.nil_append, List.mem_singleton] at h1; subst h1; exact hlt0
          · exact lt_trans hlt0 (pairwise_lt_append_right (hsp0 ▸ ctx.hsorted) z h2)
        refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_seq hst1 (Step.exec_seq hst2
          (Step.exec_ifLt_true (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
            (Step.exec_seq hst3 (Step.exec_ifEq_true (by dsimp only [reg3, reg2, reg1]; eval_upd)
              (by simp [Step.exec, Store.put, regF])))))),
          by dsimp only [regF]; eval_upd; exact hpred.symm⟩
      · -- Non-empty `leftOfAt = front ++ [prv]`: `a0.prev = prv ≠ a0` → return `prv`!
        let prv := (tree.leftOfAt 0 j).getLast hleftNil
        have hleftSp : tree.leftOfAt 0 j = (tree.leftOfAt 0 j).dropLast ++ [prv] :=
          (List.dropLast_append_getLast hleftNil).symm
        have hspPrv : tree.inOrder = (tree.leftOfAt 0 j).dropLast ++ [prv, a0] ++ (itR1 ++ tree.rightOfAt 0 j) := by
          rw [hspL, hleftSp, hI0]; simp [List.append_assoc]
        have hrPrev : rA0 prevField = .ptr prv.addr := by
          rw [hpx]
          have hlenL : (tree.leftOfAt 0 j).length = (tree.leftOfAt 0 j).dropLast.length + 1 := by
            rw [hleftSp]; simp
          rw [hlenL, Nat.add_sub_cancel]
          have hg : (tree.inOrder.map Item.addr)[(tree.leftOfAt 0 j).dropLast.length]? = some prv.addr := by
            rw [hspPrv]; simp only [List.map_append, List.map_cons]
            rw [List.append_assoc ((tree.leftOfAt 0 j).dropLast.map Item.addr), List.getElem?_append_right (by simp)]; simp
          rw [hg]; rfl
        have hnePrv : prv.addr ≠ a0.addr := by
          have hndA : (tree.inOrder.map Item.addr).Nodup := (List.nodup_append.mp ctx.hnd).1
          rw [hspPrv] at hndA
          have h2 : ([prv.addr, a0.addr]).Nodup := by
            simp only [List.map_append, List.map_cons, List.map_nil] at hndA
            exact (List.nodup_append.mp (List.nodup_append.mp hndA).1).2.1
          simpa using (List.nodup_cons.mp h2).1
        let reg3 := Function.update reg2 reg9 (.ptr prv.addr)
        let regF := Function.update reg3 rItem (.ptr prv.addr)
        have hst3 : (Step.read reg7 prevField reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
          have h0 := Step.exec_read reg7 prevField reg9 (s := ⟨reg2, owned ∪ frame⟩)
            (by dsimp only [reg2, reg1]; eval_upd) (lookup_union_owned hlA0)
          rw [Store.put, hrPrev] at h0; exact h0
        have hpred : predWord tree.inOrder x = .ptr prv.addr := by
          have hsp1 : tree.inOrder = (tree.leftOfAt 0 j).dropLast ++ [prv] ++ (a0 :: (itR1 ++ tree.rightOfAt 0 j)) := by
            rw [hspPrv]; simp [List.append_assoc]
          refine predWord_of_split ctx.hsorted hsp1 (hs.hleft prv (List.getLast_mem hleftNil)) (fun z hz => ?_)
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hlt0
          · have hsp2 : tree.inOrder = ((tree.leftOfAt 0 j).dropLast ++ [prv]) ++ [a0] ++ (itR1 ++ tree.rightOfAt 0 j) := by
              rw [hspPrv]; simp [List.append_assoc]
            exact lt_trans hlt0 (pairwise_lt_append_right (hsp2 ▸ ctx.hsorted) z hz')
        refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_seq hst1 (Step.exec_seq hst2
          (Step.exec_ifLt_true (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
            (Step.exec_seq hst3 (Step.exec_ifEq_false
              (by dsimp only [reg3, reg2, reg1]; eval_upd; exact fun e => hnePrv (Word.ptr.inj e))
              (by have h9 : reg3 reg9 = .ptr prv.addr := by dsimp only [reg3]; eval_upd
                  simp [Step.exec, Store.put, h9, regF])))))),
          by dsimp only [regF]; eval_upd; exact hpred.symm⟩
    · -- `a0.key ≤ x`: check `item1`, `item2`!
      have hge0 : a0.key ≤ x := not_lt.mp hlt0
      let reg3 := Function.update reg2 reg9 (optPtr (itR1[0]?.map Item.addr))
      have hst3 : (Step.read reg5 item1Field reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
        have h0 := Step.exec_read reg5 item1Field reg9 (s := ⟨reg2, owned ∪ frame⟩)
          (by dsimp only [reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlL)
        rw [Store.put, hi1L, hI0] at h0; exact h0
      cases hR1 : itR1 with
      | nil =>
          have h9Eq : reg3 reg9 = reg3 rNull := by dsimp only [reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR1]; rfl
          let regF := Function.update reg3 rItem (.ptr a0.addr)
          have hpred : predWord tree.inOrder x = .ptr a0.addr :=
            predWord_of_split ctx.hsorted (by rw [hspL, hI0, hR1]) hge0 hs.hright
          refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_seq hst1 (Step.exec_seq hst2
            (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
              (Step.exec_seq hst3 (Step.exec_ifEq_true h9Eq
                (by have h7 : reg3 reg7 = .ptr a0.addr := by dsimp only [reg3, reg2, reg1]; eval_upd
                    simp [Step.exec, Store.put, h7, regF])))))),
            by dsimp only [regF]; eval_upd; exact hpred.symm⟩
      | cons a1 itR2 =>
          have h9Ne : reg3 reg9 ≠ reg3 rNull := by dsimp only [reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR1]; simp [optPtr]
          obtain ⟨rA1, hlA1, _, _, _, _, _, hloA1, _, _⟩ := hitsL a1 (by rw [hI0, hR1]; simp)
          let reg4' := Function.update reg3 reg10 (.scalar a1.key)
          have hst4 : (Step.read reg9 lowField reg10).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
            have h0 := Step.exec_read reg9 lowField reg10 (s := ⟨reg3, owned ∪ frame⟩)
              (by dsimp only [reg3]; eval_upd; rw [hR1]; rfl) (lookup_union_owned hlA1)
            rw [Store.put, hloA1] at h0; exact h0
          by_cases hlt1 : x < a1.key
          · let regF := Function.update reg4' rItem (.ptr a0.addr)
            have hpred : predWord tree.inOrder x = .ptr a0.addr := by
              have hsp1 : tree.inOrder = tree.leftOfAt 0 j ++ [a0] ++ (a1 :: (itR2 ++ tree.rightOfAt 0 j)) := by
                rw [hspL, hI0, hR1]; simp [List.append_assoc]
              refine predWord_of_split ctx.hsorted hsp1 hge0 (fun z hz => ?_)
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hlt1
              · have hsp2 : tree.inOrder = (tree.leftOfAt 0 j ++ [a0]) ++ [a1] ++ (itR2 ++ tree.rightOfAt 0 j) := by
                  rw [hspL, hI0, hR1]; simp [List.append_assoc]
                exact lt_trans hlt1 (pairwise_lt_append_right (hsp2 ▸ ctx.hsorted) z hz')
            refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_seq hst1 (Step.exec_seq hst2
              (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
                (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                  (Step.exec_ifLt_true (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                    (by dsimp only [reg4']; eval_upd) hlt1
                    (by have h7 : reg4' reg7 = .ptr a0.addr := by dsimp only [reg4', reg3, reg2, reg1]; eval_upd
                        simp [Step.exec, Store.put, h7, regF])))))))),
              by dsimp only [regF]; eval_upd; exact hpred.symm⟩
          · have hge1 : a1.key ≤ x := not_lt.mp hlt1
            let reg5' := Function.update reg4' reg11 (optPtr (itR2[0]?.map Item.addr))
            have hst5 : (Step.read reg5 item2Field reg11).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
              have h0 := Step.exec_read reg5 item2Field reg11 (s := ⟨reg4', owned ∪ frame⟩)
                (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hreg5) (lookup_union_owned hlL)
              rw [Store.put, hi2L, hI0, hR1] at h0; exact h0
            cases hR2 : itR2 with
            | nil =>
                have h11Eq : reg5' reg11 = reg5' rNull := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR2]; rfl
                let regF := Function.update reg5' rItem (.ptr a1.addr)
                have hpred : predWord tree.inOrder x = .ptr a1.addr := by
                  have hsp1 : tree.inOrder = (tree.leftOfAt 0 j ++ [a0]) ++ [a1] ++ tree.rightOfAt 0 j := by
                    rw [hspL, hI0, hR1, hR2]; simp [List.append_assoc]
                  exact predWord_of_split ctx.hsorted hsp1 hge1 hs.hright
                refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_seq hst1 (Step.exec_seq hst2
                  (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
                    (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                      (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                        (by dsimp only [reg4']; eval_upd) hlt1
                        (Step.exec_seq hst5 (Step.exec_ifEq_true h11Eq
                          (by have h9 : reg5' reg9 = .ptr a1.addr := by dsimp only [reg5', reg4', reg3]; eval_upd; rw [hR1]; rfl
                              simp [Step.exec, Store.put, h9, regF])))))))))),
                  by dsimp only [regF]; eval_upd; exact hpred.symm⟩
            | cons a2 itR3 =>
                have hR3Nil : itR3 = [] := List.eq_nil_of_length_eq_zero (by rw [hI0, hR1, hR2] at hhiL; simp at hhiL; omega)
                have h11Ne : reg5' reg11 ≠ reg5' rNull := by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hs.hnull, hR2]; simp [optPtr]
                obtain ⟨rA2, hlA2, _, _, _, _, _, hloA2, _, _⟩ := hitsL a2 (by rw [hI0, hR1, hR2]; simp)
                let reg6' := Function.update reg5' reg12 (.scalar a2.key)
                have hst6 : (Step.read reg11 lowField reg12).exec ⟨reg5', owned ∪ frame⟩ = some ⟨reg6', owned ∪ frame⟩ := by
                  have h0 := Step.exec_read reg11 lowField reg12 (s := ⟨reg5', owned ∪ frame⟩)
                    (by dsimp only [reg5']; eval_upd; rw [hR2]; rfl) (lookup_union_owned hlA2)
                  rw [Store.put, hloA2] at h0; exact h0
                by_cases hlt2 : x < a2.key
                · let regF := Function.update reg6' rItem (.ptr a1.addr)
                  have hpred : predWord tree.inOrder x = .ptr a1.addr := by
                    have hsp1 : tree.inOrder = (tree.leftOfAt 0 j ++ [a0]) ++ [a1] ++ (a2 :: tree.rightOfAt 0 j) := by
                      rw [hspL, hI0, hR1, hR2, hR3Nil]; simp [List.append_assoc]
                    refine predWord_of_split ctx.hsorted hsp1 hge1 (fun z hz => ?_)
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact hlt2
                    · have hsp2 : tree.inOrder = (tree.leftOfAt 0 j ++ [a0, a1]) ++ [a2] ++ tree.rightOfAt 0 j := by
                        rw [hspL, hI0, hR1, hR2, hR3Nil]; simp [List.append_assoc]
                      exact lt_trans hlt2 (pairwise_lt_append_right (hsp2 ▸ ctx.hsorted) z hz')
                  refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_seq hst1 (Step.exec_seq hst2
                    (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
                      (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                        (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                          (by dsimp only [reg4']; eval_upd) hlt1
                          (Step.exec_seq hst5 (Step.exec_ifEq_false h11Ne (Step.exec_seq hst6
                            (Step.exec_ifLt_true (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                              (by dsimp only [reg6']; eval_upd) hlt2
                              (by have h9 : reg6' reg9 = .ptr a1.addr := by dsimp only [reg6', reg5', reg4', reg3]; eval_upd; rw [hR1]; rfl
                                  simp [Step.exec, Store.put, h9, regF])))))))))))),
                    by dsimp only [regF]; eval_upd; exact hpred.symm⟩
                · have hge2 : a2.key ≤ x := not_lt.mp hlt2
                  let regF := Function.update reg6' rItem (.ptr a2.addr)
                  have hpred : predWord tree.inOrder x = .ptr a2.addr := by
                    have hsp1 : tree.inOrder = (tree.leftOfAt 0 j ++ [a0, a1]) ++ [a2] ++ tree.rightOfAt 0 j := by
                      rw [hspL, hI0, hR1, hR2, hR3Nil]; simp [List.append_assoc]
                    exact predWord_of_split ctx.hsorted hsp1 hge2 hs.hright
                  refine ⟨regF, Step.exec_ifEq_false h5Ne (Step.exec_seq hst1 (Step.exec_seq hst2
                    (Step.exec_ifLt_false (by dsimp only [reg2, reg1]; eval_upd; exact hs.hkey) (by dsimp only [reg2]; eval_upd) hlt0
                      (Step.exec_seq hst3 (Step.exec_ifEq_false h9Ne (Step.exec_seq hst4
                        (Step.exec_ifLt_false (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                          (by dsimp only [reg4']; eval_upd) hlt1
                          (Step.exec_seq hst5 (Step.exec_ifEq_false h11Ne (Step.exec_seq hst6
                            (Step.exec_ifLt_false (by dsimp only [reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hs.hkey)
                              (by dsimp only [reg6']; eval_upd) hlt2
                              (by have h11 : reg6' reg11 = .ptr a2.addr := by dsimp only [reg6', reg5']; eval_upd; rw [hR2]; rfl
                                  simp [Step.exec, Store.put, h11, regF])))))))))))),
                    by dsimp only [regF]; eval_upd; exact hpred.symm⟩

/-- Main Paper Theorem 20 (Finger Search): read-only `O(1 + log d)` worst-case finger search from
any item `items[idx]` for target key `x : ℝ`. Leaves the heap completely unchanged (`t.heap = s.heap`,
`peak = s.size`), returns `predWord items x` in `rItem`, and runs in
`work ≤ C_search * (1 + Nat.log 2 (Nat.dist idx (predIdx items x) + 1))`! -/
theorem fingerSearchRoutine_runs {root phi idx : ℕ} {items : List Item} {owned frame : Rows}
    {s : Store24} {x : ℝ}
    (hmod : Tree24Model root items phi owned)
    (hheap : s.heap = owned ∪ frame)
    (hidx : idx < items.length)
    (hregItem : s.reg rItem = .ptr (items[idx]'hidx).addr)
    (hregKey : s.reg rKey = .scalar x) :
    ∃ (fin : Fin R → Word) (work : ℕ),
      fingerSearchRoutine.Runs s ⟨fin, s.heap⟩ work s.size ∧
      fin rItem = predWord items x ∧
      work ≤ C_search * (1 + Nat.log 2 (Nat.dist idx (predIdx items x) + 1)) := by
  cases s with | mk reg hp =>
  dsimp only at hheap hregItem hregKey; subst hp
  obtain ⟨H, tree, _, hinOrder, hndTree, hsorted, _, hnodes, hdllI, hdllN, _⟩ := hmod
  subst hinOrder
  let ctx : SearchCtx tree owned x := ⟨hndTree, hsorted, hnodes, hdllI, hdllN⟩
  let d := Nat.dist idx (predIdx tree.inOrder x)
  let logD := Nat.log 2 (d + 1)
  have hsz : (⟨reg, owned ∪ frame⟩ : Store24).size = (owned ∪ frame).keys.card := rfl
  -- Phase 0: `searchInitStep`
  obtain ⟨idx', i0, reg1, hst0, hdist01, hasc0⟩ := searchInitStep_exec (frame := frame) ctx hidx hregItem hregKey
  have hrun0 := (searchInitStep.sound rGuard hst0).1
  rw [searchInitStep_allocs, Nat.add_zero] at hrun0
  have hdistLe : Nat.dist idx' (predIdx tree.inOrder x) ≤ d + 1 := by
    dsimp only [d]; unfold Nat.dist at hdist01 ⊢; omega
  -- Phase 1: `searchAscendLoop`
  obtain ⟨hTop, iTop, reg2, w1, hrun1, hbr, _, hlogOr, hw1⟩ :=
    searchAscendLoop_runs (frame := frame) ctx (H - 0) 0 i0 reg1 rfl hasc0
  have hTopLe : hTop ≤ logD + 1 := by
    rcases hlogOr with rfl | hlb
    · omega
    · have hmono : Nat.log 2 (Nat.dist idx' (predIdx tree.inOrder x)) ≤ logD :=
        Nat.log_mono_right hdistLe
      omega
  -- Phase 2: `searchEnterStep`
  obtain ⟨reg3, hst2, hent⟩ := searchEnterStep_exec (frame := frame) ctx hbr
  have hrun2 := (searchEnterStep.sound rGuard hst2).1
  rw [searchEnterStep_allocs, Nat.add_zero] at hrun2
  -- Phases 3–6: combine cleanly via `hpost3` (`DoneInv ∨ PairInv 0 ∨ SingleInv hS`)!
  have htail : ∃ (fin : Fin R → Word) (wTail : ℕ),
      (Routine.seq rGuard searchPairLoop
        (Routine.seq rGuard (searchPairFinishStep.toRoutine rGuard)
          (Routine.seq rGuard searchSingleLoop (searchSingleFinishStep.toRoutine rGuard)))).Runs
        ⟨reg3, owned ∪ frame⟩ ⟨fin, owned ∪ frame⟩ wTail (owned ∪ frame).keys.card ∧
      fin rItem = predWord tree.inOrder x ∧
      wTail ≤ hTop * (searchPairStep.cost + 3) + hTop * (searchSingleStep.cost + 3) +
        searchPairFinishStep.cost + searchSingleFinishStep.cost + 10 := by
    -- Helper running Phases 4–6 from `DoneInv ∨ PairInv 0 ∨ SingleInv hS`!
    have hrun456 : ∀ (hS : ℕ) (rg4 : Fin R → Word),
        (DoneInv tree x rg4 ∨ (∃ j, PairInv tree x 0 j rg4) ∨ (∃ j, SingleInv tree x hS j rg4)) →
        ∃ (fin : Fin R → Word) (w456 : ℕ),
          (Routine.seq rGuard (searchPairFinishStep.toRoutine rGuard)
            (Routine.seq rGuard searchSingleLoop (searchSingleFinishStep.toRoutine rGuard))).Runs
            ⟨rg4, owned ∪ frame⟩ ⟨fin, owned ∪ frame⟩ w456 (owned ∪ frame).keys.card ∧
          fin rItem = predWord tree.inOrder x ∧
          w456 ≤ hS * (searchSingleStep.cost + 3) + searchPairFinishStep.cost + searchSingleFinishStep.cost + 6 := by
      intro hS rg4 hpre4
      obtain ⟨rg5, hst4, hpost4⟩ := searchPairFinishStep_exec (frame := frame) ctx hpre4
      have hrun4 := (searchPairFinishStep.sound rGuard hst4).1
      rw [searchPairFinishStep_allocs, Nat.add_zero] at hrun4
      rcases hpost4 with hdone5 | ⟨j, hs5, h4Z, h4Ne⟩
      · have hrun5 : searchSingleLoop.Runs ⟨rg5, owned ∪ frame⟩ ⟨rg5, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
          whileNeq_done (by change rg5 reg4 = rg5 rNull; rw [hdone5.hreg4, hdone5.hnull])
        obtain ⟨fin, hst6, hres6⟩ := searchSingleFinishStep_exec (frame := frame) ctx (.inl hdone5)
        have hrun6 := (searchSingleFinishStep.sound rGuard hst6).1
        rw [searchSingleFinishStep_allocs, Nat.add_zero] at hrun6
        have h56 := Routine.seq_runs rGuard hrun5 hrun6
        have h456 := Routine.seq_runs rGuard hrun4 h56
        exact ⟨fin, searchPairFinishStep.cost + 1 + (1 + 1 + searchSingleFinishStep.cost),
          h456.mono le_rfl (by simp only [Store.size, max_self]; exact le_rfl), hres6, by omega⟩
      · obtain ⟨j0, rg6, w5, hrun5, hs6, hw5⟩ := searchSingleLoop_runs (frame := frame) ctx hS j rg5 hs5 h4Z h4Ne
        obtain ⟨fin, hst6, hres6⟩ := searchSingleFinishStep_exec (frame := frame) ctx (.inr ⟨j0, hs6⟩)
        have hrun6 := (searchSingleFinishStep.sound rGuard hst6).1
        rw [searchSingleFinishStep_allocs, Nat.add_zero] at hrun6
        have h56 := Routine.seq_runs rGuard hrun5 hrun6
        have h456 := Routine.seq_runs rGuard hrun4 h56
        exact ⟨fin, searchPairFinishStep.cost + 1 + (w5 + 1 + searchSingleFinishStep.cost),
          h456.mono le_rfl (by simp only [Store.size, max_self]; exact le_rfl), hres6, by omega⟩
    rcases hent with hdone3 | ⟨jP, hp3⟩ | ⟨hs3, h43⟩
    · have hrun3 : searchPairLoop.Runs ⟨reg3, owned ∪ frame⟩ ⟨reg3, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
        whileNeq_done (by change reg3 reg4 = reg3 rNull; rw [hdone3.hreg4, hdone3.hnull])
      obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 0 reg3 (.inl hdone3)
      have hfull := Routine.seq_runs rGuard hrun3 hr456
      exact ⟨fin, 1 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
    · obtain ⟨rg4, w3, hrun3, hpost3⟩ := searchPairLoop_runs (frame := frame) ctx hTop jP reg3 hp3
      rcases hpost3 with ⟨hp4, hw3⟩ | ⟨hS, jS, hleS, hs4, _, hw3⟩
      · obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 0 rg4 (.inr (.inl hp4))
        have hfull := Routine.seq_runs rGuard hrun3 hr456
        exact ⟨fin, w3 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
      · obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 hS rg4 (.inr (.inr ⟨jS, hs4⟩))
        have hfull := Routine.seq_runs rGuard hrun3 hr456
        have hmul1 : (hTop - hS) * (searchPairStep.cost + 3) ≤ hTop * (searchPairStep.cost + 3) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have hmul2 : hS * (searchSingleStep.cost + 3) ≤ hTop * (searchSingleStep.cost + 3) :=
          Nat.mul_le_mul_right _ hleS
        exact ⟨fin, w3 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
    · have hrun3 : searchPairLoop.Runs ⟨reg3, owned ∪ frame⟩ ⟨reg3, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
        whileNeq_done (by change reg3 reg4 = reg3 rNull; rw [h43, hs3.hnull])
      obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 hTop reg3 (.inr (.inr ⟨iTop, hs3⟩))
      have hfull := Routine.seq_runs rGuard hrun3 hr456
      exact ⟨fin, 1 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
  obtain ⟨fin, wTail, hrunTail, hresFin, hwTail⟩ := htail
  have h2T := Routine.seq_runs rGuard hrun2 hrunTail
  have h12T := Routine.seq_runs rGuard hrun1 h2T
  have h012T := Routine.seq_runs rGuard hrun0 h12T
  refine ⟨fin, searchInitStep.cost + 1 + (w1 + 1 + (searchEnterStep.cost + 1 + wTail)),
    h012T.mono le_rfl (by simp only [Store.size, max_self]; exact le_rfl), hresFin, ?_⟩
  -- Final `O(1 + log d)` arithmetic bound!
  have hA1 : (hTop - 0 + 1) * (searchAscendStep.cost + 3) ≤ (logD + 2) * (searchAscendStep.cost + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have hA2 : (logD + 2) * (searchAscendStep.cost + 3) ≤ (1 + logD) * (2 * (searchAscendStep.cost + 3)) := by
    have : (1 + logD) * (2 * (searchAscendStep.cost + 3)) =
        (2 + 2 * logD) * (searchAscendStep.cost + 3) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have hP1 : hTop * (searchPairStep.cost + 3) ≤ (1 + logD) * (searchPairStep.cost + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have hS1 : hTop * (searchSingleStep.cost + 3) ≤ (1 + logD) * (searchSingleStep.cost + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have hC : C_search * (1 + logD) =
      (1 + logD) * searchInitStep.cost + (1 + logD) * (2 * (searchAscendStep.cost + 3)) +
      (1 + logD) * searchEnterStep.cost + (1 + logD) * (searchPairStep.cost + 3) +
      (1 + logD) * searchPairFinishStep.cost + (1 + logD) * (searchSingleStep.cost + 3) +
      (1 + logD) * searchSingleFinishStep.cost + (1 + logD) * 20 := by
    unfold C_search; ring
  have hpos : 1 ≤ 1 + logD := by omega
  have h1le : ∀ c : ℕ, c ≤ (1 + logD) * c := fun c => by
    have := Nat.mul_le_mul_right c hpos; simpa using this
  have hi0 := h1le searchInitStep.cost
  have hi2 := h1le searchEnterStep.cost
  have hi4 := h1le searchPairFinishStep.cost
  have hi6 := h1le searchSingleFinishStep.cost
  have hiC := h1le 20
  change _ ≤ C_search * (1 + logD)
  rw [hC]; omega

end DCH.Unified.Merger.FingerTree24Mut
