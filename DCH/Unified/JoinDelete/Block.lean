module

public import DCH.Unified.JoinDelete.Layout
import Mathlib.Tactic

/-! Historical base table (`BaseTable`), full block representation (`BlockRep`),
all structural properties of `PhysJoinDelete`, plus verified `makeSet` and
zero-allocation stack-less `reclaim` routines. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- Amortized machine-work multiplier per credit unit: covers `M.create`, `M.replace`,
`M.reclaim` inside `CheckExtractor`, and all local pointer-machine bookkeeping. -/
def unitWeight (M : PhysMerger) : ℕ := 4 * M.C * (M.C + 1) + 400

theorem rows_erase_insert_of_notMem {F : ℕ} {h : Rows F} {a : ℕ} {r : Fin F → Word}
    (ha : a ∉ h) : (h.insert a r).erase a = h := by
  apply Finmap.ext_lookup; intro x
  by_cases hx : x = a
  · subst hx; rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr ha]
  · rw [Finmap.lookup_erase_ne hx, Finmap.lookup_insert_of_ne _ hx]

theorem rows_insert_insert {F : ℕ} (h : Rows F) (a : ℕ) (r1 r2 : Fin F → Word) :
    (h.insert a r1).insert a r2 = h.insert a r2 := by
  apply Finmap.ext_lookup; intro x
  by_cases hx : x = a
  · subst hx; simp
  · simp [Finmap.lookup_insert_of_ne _ hx]

/-! ### Historical `BaseTable` (pointwise invariant for all `intBase` rows) -/

def nextInList : List Elem → ℕ → Option ℕ
  | [], _ => none
  | [_], _ => none
  | (b, _) :: (b', p') :: rest, x =>
      if x = b then some b' else nextInList ((b', p') :: rest) x

theorem nextInList_mem {bs : List Elem} {x a : ℕ} (h : nextInList bs x = some a) :
    a ∈ bs.map Prod.fst := by
  induction bs with
  | nil => simp [nextInList] at h
  | cons e1 rest ih =>
    cases rest with
    | nil => simp [nextInList] at h
    | cons e2 tail =>
      simp only [nextInList] at h
      split_ifs at h with eq
      · obtain rfl := Option.some.inj h
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (ih h)

theorem nextInList_append_left {bs1 bs2 : List Elem} {h2 : Elem} {x : ℕ}
    (hne : bs1 ≠ []) (hnd : (bs1.map Prod.fst).Nodup)
    (hx : x ∈ bs1.map Prod.fst) :
    nextInList (bs1 ++ h2 :: bs2) x =
      if x = (bs1.getLast hne).1 then some h2.1 else nextInList bs1 x := by
  induction bs1 with
  | nil => exact (hne rfl).elim
  | cons e1 rest ih =>
    cases rest with
    | nil =>
      have eq : x = e1.1 := by simpa using hx
      subst eq
      simp [nextInList]
    | cons e2 tail =>
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hne2 : (e2 :: tail) ≠ [] := List.cons_ne_nil e2 tail
      have hlast : (e1 :: e2 :: tail).getLast hne = (e2 :: tail).getLast hne2 := by simp
      rw [hlast]
      by_cases eq : x = e1.1
      · subst eq
        have hnelast : e1.1 ≠ ((e2 :: tail).getLast hne2).1 := fun h =>
          hnot (h ▸ List.mem_map_of_mem (List.getLast_mem hne2))
        simp [nextInList, hnelast]
      · have hx' : x ∈ (e2 :: tail).map Prod.fst := by
          rw [List.map_cons, List.mem_cons] at hx
          exact hx.resolve_left eq
        simp only [List.cons_append, nextInList, eq, ↓reduceIte]
        exact ih hne2 hnd' hx'

theorem nextInList_append_right {bs1 bs2 : List Elem} {x : ℕ}
    (hnot : x ∉ bs1.map Prod.fst) :
    nextInList (bs1 ++ bs2) x = nextInList bs2 x := by
  induction bs1 with
  | nil => rfl
  | cons e1 rest ih =>
    have hne : x ≠ e1.1 := fun eq => hnot (eq ▸ List.mem_cons_self ..)
    have hnot' : x ∉ rest.map Prod.fst := fun m => hnot (List.mem_cons_of_mem _ m)
    cases rest with
    | nil =>
      cases bs2 with
      | nil => simp [nextInList]
      | cons e2 tail => simp [nextInList, hne]
    | cons e2 tail =>
      simp only [List.cons_append, nextInList, hne, ↓reduceIte]
      exact ih hnot'

def BaseTable (d : Directory) (live rootVis : ℕ → Bool)
    (rootCellMap : ℕ → Option ℕ) (leafMap : ℕ → Option (ℕ × ℕ))
    (locTopMap : ℕ → Option ℕ) (bs : List Elem) (h : Rows 10) : Prop :=
  (bs.map Prod.fst).Nodup ∧
  h.keys = (bs.map Prod.fst).toFinset ∧
  ∀ e ∈ bs,
    let extB := if live e.1 then some (d.base e.2) else none
    let lp := (leafMap e.1).map Prod.fst
    let lc := (leafMap e.1).map Prod.snd
    h.lookup e.1 = some (baseRow e.2 extB (live e.1) (rootVis e.1) (rootCellMap e.1)
      lp lc (locTopMap e.1) (nextInList bs e.1))

theorem BaseTable.card_eq {d live rootVis rootCellMap leafMap locTopMap bs h}
    (hb : BaseTable d live rootVis rootCellMap leafMap locTopMap bs h) :
    h.keys.card = bs.length := by
  rw [hb.2.1, List.toFinset_card_of_nodup hb.1, List.length_map]

theorem BaseTable.to_spine {d live rootVis rootCellMap leafMap locTopMap bs h}
    (hb : BaseTable d live rootVis rootCellMap leafMap locTopMap bs h) :
    Spine 9 h (optPtr (bs.head?.map Prod.fst)) (bs.map Prod.fst) := by
  obtain ⟨hnd, _, hlk⟩ := hb
  have aux : ∀ (suf : List Elem), (suf.map Prod.fst).Nodup →
      (∀ e ∈ suf, ∃ row, h.lookup e.1 = some row ∧ row 9 = optPtr (nextInList suf e.1)) →
      Spine 9 h (optPtr (suf.head?.map Prod.fst)) (suf.map Prod.fst) := by
    intro suf
    induction suf with
    | nil => intro _ _; rfl
    | cons e rest ih =>
      intro hnds hrow
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnds
      obtain ⟨row, lk, r9⟩ := hrow e (.head _)
      refine ⟨rfl, row, lk, ?_⟩
      cases rest with
      | nil =>
        simp only [nextInList] at r9
        rw [r9]; rfl
      | cons e2 tail =>
        have h9 : nextInList (e :: e2 :: tail) e.1 = some e2.1 := by simp [nextInList]
        rw [h9] at r9
        rw [r9]
        apply ih hnd'
        intro x hx
        obtain ⟨rx, lkx, rx9⟩ := hrow x (.tail _ hx)
        have hne : x.1 ≠ e.1 := fun eq => hnot (eq ▸ List.mem_map_of_mem hx)
        simp only [nextInList, hne, ↓reduceIte] at rx9
        exact ⟨rx, lkx, rx9⟩
  exact aux bs hnd (fun e he => ⟨_, hlk e he, by simp [baseRow, mkRow]⟩)

theorem BaseTable.dirStored10 {d live rootVis rootCellMap leafMap locTopMap bs h}
    (hb : BaseTable d live rootVis rootCellMap leafMap locTopMap bs h)
    {intDir : Directory} {P : Finset Point}
    (hmem : ∀ p ∈ P, (intDir.base p, p) ∈ bs)
    (hinj : Set.InjOn intDir.base (↑P : Set Point)) :
    DirStored10 intDir h P := by
  refine ⟨fun p hp => ?_, hinj⟩
  exact ⟨_, hb.2.2 (intDir.base p, p) (hmem p hp), rfl, rfl⟩

theorem BaseTable.lookup_of_mem {d live rootVis rootCellMap leafMap locTopMap bs h}
    (hb : BaseTable d live rootVis rootCellMap leafMap locTopMap bs h)
    {i : ℕ} {row : Fin 10 → Word} (hl : h.lookup i = some row) :
    ∃ p, (i, p) ∈ bs ∧
      row = baseRow p (if live i then some (d.base p) else none) (live i) (rootVis i)
        (rootCellMap i) ((leafMap i).map Prod.fst) ((leafMap i).map Prod.snd)
        (locTopMap i) (nextInList bs i) := by
  have hi : i ∈ (bs.map Prod.fst) := List.mem_toFinset.mp (hb.2.1 ▸ Finmap.mem_of_lookup_eq_some hl)
  obtain ⟨⟨b, p⟩, hmem, rfl⟩ := List.mem_map.mp hi
  have hl2 := hb.2.2 (b, p) hmem
  exact ⟨p, hmem, Option.some.inj (hl.symm.trans hl2)⟩

/-! ### Tombstone Separation Invariant (`TreeClean`) & Dual-Shrink Peak Algebra -/

/-- Across every internal fork `fork l r`, visible vertices of one child are disjoint
from live points of the other child, and all live elements in the tree have distinct points.
This guarantees that even when a deleted hidden tombstone in one block shares coordinates
with a newly inserted live point in another block, `Disjoint (vertexFinset l.pts) (vertexFinset r.pts)`
is preserved forever across all `join`, `delete`, `CleanRun`, and `CheckExtractor` steps! -/
def TreeClean {M : PhysMerger} (live : ℕ → Bool) : TNode M → Prop
  | .leaf _ => True
  | .fork l r _ _ _ _ =>
      TreeClean live l ∧ TreeClean live r ∧
      Disjoint (vertexFinset l.pts) (r.livePts live) ∧
      Disjoint (vertexFinset r.pts) (l.livePts live)

theorem TreeClean.mark {M : PhysMerger} {live : ℕ → Bool} {t : TNode M}
    (hc : TreeClean live t) (b : ℕ) : TreeClean (TNode.markAddr live b) t := by
  induction t with
  | leaf _ => trivial
  | fork l r _ _ _ _ ihL ihR =>
    obtain ⟨hl, hr, d1, d2⟩ := hc
    have hsubL : l.livePts (TNode.markAddr live b) ⊆ l.livePts live := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := mem_image.mp hq
      obtain ⟨hme, hle⟩ := mem_filter.mp he
      have hne : e.1 ≠ b := fun h => by simp [TNode.markAddr, h] at hle
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨hme, by simpa [TNode.markAddr, hne] using hle⟩, rfl⟩
    have hsubR : r.livePts (TNode.markAddr live b) ⊆ r.livePts live := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := mem_image.mp hq
      obtain ⟨hme, hle⟩ := mem_filter.mp he
      have hne : e.1 ≠ b := fun h => by simp [TNode.markAddr, h] at hle
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨hme, by simpa [TNode.markAddr, hne] using hle⟩, rfl⟩
    exact ⟨ihL hl, ihR hr, d1.mono_right hsubR, d2.mono_right hsubL⟩

theorem TreeClean.fork_after_left {M : PhysMerger} {live : ℕ → Bool}
    {l l' r : TNode M} {dir loc phi own}
    (hdisV : Disjoint (vertexFinset l.pts) (vertexFinset r.pts))
    (hdisLive : Disjoint (l.livePts live) (r.livePts live))
    (hdLR : Disjoint (vertexFinset l.pts) (r.livePts live))
    (hdRL : Disjoint (vertexFinset r.pts) (l.livePts live))
    (hsub : l'.elems ⊆ l.elems)
    (hnewLive : ∀ q ∈ newlyVisible l.pts l'.pts, l'.liveAt live q = true)
    (hcL' : TreeClean live l') (hcR : TreeClean live r) :
    Disjoint (vertexFinset l'.pts) (vertexFinset r.pts) ∧
    TreeClean live (.fork l' r dir loc phi own) := by
  have hsubLive : l'.livePts live ⊆ l.livePts live :=
    image_subset_image (fun e he => mem_filter.mpr ⟨hsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  have hnew_in_live : ∀ q ∈ vertexFinset l'.pts, q ∉ vertexFinset l.pts → q ∈ l.livePts live := by
    intro q hq hnot
    have hqN : q ∈ newlyVisible l.pts l'.pts :=
      List.mem_filter.mpr ⟨mem_upperChain.mpr (mem_vertexFinset.mp hq), by
        have : q ∉ UpperChain l.pts := fun m => hnot (mem_vertexFinset.mpr (mem_upperChain.mp m))
        simp [this]⟩
    have hql := hnewLive q hqN
    have hm := TNode.handleOf_mem (t := l') (upperVertices_subset _ (mem_vertexFinset.mp hq))
    exact hsubLive (mem_image.mpr ⟨(l'.handleOf q, q), mem_filter.mpr ⟨hm, hql⟩, rfl⟩)
  refine ⟨Finset.disjoint_left.mpr fun q hqL' hqR => ?_,
    hcL', hcR, Finset.disjoint_left.mpr fun q hqL' hqR => ?_, hdRL.mono_right hsubLive⟩
  · by_cases hqL : q ∈ vertexFinset l.pts
    · exact Finset.disjoint_left.mp hdisV hqL hqR
    · exact Finset.disjoint_left.mp hdRL hqR (hnew_in_live q hqL' hqL)
  · by_cases hqL : q ∈ vertexFinset l.pts
    · exact Finset.disjoint_left.mp hdLR hqL hqR
    · exact Finset.disjoint_left.mp hdisLive (hnew_in_live q hqL' hqL) hqR

/-- Dual-shrink inductive peak-space algebra: handles BOTH children shrinking (`ea' ≤ ea`, `eb' ≤ eb`),
closing `PathRun`, `CleanRun`, AND `MoveRun` at any proper fork `fork (fork a b) (leaf X)`! -/
theorem peak_fork_step_both {K L α β c0 c1 c3 na nb ea ea' eb eb' ex va va' vb vb' vt : ℕ}
    (hsubA : ea' ≤ ea) (hsubB : eb' ≤ eb)
    (hva' : va' ≤ ea') (hvb' : vb' ≤ eb')
    (hdens : 2 * vt ≤ va + vb + 3 * ex)
    (hshrinkA : va ≤ (ea - ea') + va')
    (hshrinkB : vb ≤ (eb - eb') + vb')
    (hα : 2 * β ≤ α)
    (hL : 2 * α + 7 * c1 + c3 ≤ L)
    (hK : 4 * c0 + c3 ≤ K)
    (hnb : 1 ≤ nb) :
    (K * na + L * ea' - α * va') + (4 * c0 * nb + 7 * c1 * eb') +
      (c3 + β * (va' + vb' + ex + (ea - ea') + (eb - eb'))) + α * vt ≤
    K * (na + nb) + L * (ea + eb + ex) := by
  have hαva : α * va' ≤ K * na + L * ea' := by
    have : α * va' ≤ L * ea' := Nat.mul_le_mul (by omega) hva'
    omega
  zify [hsubA, hsubB, hαva]
  zify [hsubA] at hshrinkA
  zify [hsubB] at hshrinkB
  zify at hva' hvb' hdens hα hL hK hnb
  nlinarith

/-! ### Full Block Representation (`BlockRep`) -/

/-- Exact representation of a Join–Delete block rooted at `root` in `owned`. -/
structure BlockState (M : PhysMerger) (d : Directory) (root : ℕ) (handle : Point → ℕ)
    (H S : Finset Point) (weight phi : ℕ) (owned : Rows 10) where
  form : Form
  tree : TNode M
  live : ℕ → Bool
  treeRoot : ℕ
  headOpt : Option ℕ
  topIn : ℕ → Option ℕ
  leafMap : ℕ → Option (ℕ × ℕ)
  treeHeap : Rows 10
  bs : List Elem
  blHead : ℕ
  blTail : ℕ
  baseRows : Rows 10
  rcHead : Option ℕ
  rcCells : List (ℕ × Point)
  rcRows : Rows 10
  -- Logical invariants
  hH : H = S
  hGen : Generated form weight
  hValid : tree.Valid M
  hClean : TreeClean live tree
  hFits : TNode.Fits form true tree
  hRootLive : tree.RootLive live
  hLivePts : tree.livePts live = S
  -- Historical base list invariants
  hBsLen : bs.length = weight
  hBsNe : bs ≠ []
  hBlHead : (bs.head hBsNe).1 = blHead
  hBlTail : (bs.getLast hBsNe).1 = blTail
  hTreeSubBs : ∀ e ∈ tree.elems, e ∈ bs
  hBsLiveMatch : ∀ e ∈ bs, live e.1 = true ↔ e ∈ tree.liveElems live
  hHandleSpec : ∀ p ∈ S, (handle p, p) ∈ tree.liveElems live
  hLiveInjPt : ∀ e1 ∈ tree.liveElems live, ∀ e2 ∈ tree.liveElems live, e1.2 = e2.2 → e1 = e2
  -- Directory invariants
  hBaseDisj : ∀ p ∈ S, d.base p ∉ owned.keys
  hBaseInj : Set.InjOn d.base (↑S : Set Point)
  -- Physical heap representations
  hTreeRep : TreeRep M form tree treeRoot (fun _ => none) topIn leafMap headOpt treeHeap
  hRcMatch : rcCells.map Prod.snd = UpperChain S
  hRcDll : DLL (fun q n p => rootCellRow (d.base q) n p (tree.handleOf q)) rcRows none rcHead rcCells
  hBaseTable : BaseTable d live
    (fun b => decide (∃ q ∈ UpperChain S, tree.handleOf q = b))
    (fun b => (rcCells.find? (fun cp => tree.handleOf cp.2 == b)).map Prod.fst)
    leafMap topIn bs baseRows
  -- Disjoint decomposition of `owned`
  hDisTB : treeHeap.Disjoint baseRows
  hDisTR : treeHeap.Disjoint rcRows
  hDisBR : baseRows.Disjoint rcRows
  hRootNotIn : root ∉ (rcRows ∪ baseRows ∪ treeHeap)
  hOwnedEq : owned = (rcRows ∪ baseRows ∪ treeHeap).insert root (headerRow rcHead treeRoot blHead blTail)
  -- Exact potential
  hPhi : phi = tree.mergerPhi + unitWeight M * (tree.totalCredit live).toNat

/-- Representation predicate for `PhysJoinDelete M`. -/
def BlockRep (M : PhysMerger) (d : Directory) (root : ℕ) (handle : Point → ℕ)
    (H S : Finset Point) (weight phi : ℕ) (owned : Rows 10) : Prop :=
  Nonempty (BlockState M d root handle H S weight phi owned)

/-- Global constant `C` for `PhysJoinDelete M`. -/
def jdConst (M : PhysMerger) : ℕ := 200 * unitWeight M + 100 * M.C + 2000

theorem jdConst_pos (M : PhysMerger) : 0 < jdConst M := by unfold jdConst; omega

/-! ### Structural properties of `BlockRep` -/

theorem BlockRep.live_sub_hist {M d root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned) : S ⊆ H := by
  obtain ⟨st⟩ := hr; rw [st.hH]

theorem BlockRep.hist_le_weight {M d root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned) : H.card ≤ weight := by
  obtain ⟨st⟩ := hr
  rw [st.hH, ← st.hLivePts]
  have h1 : (st.tree.livePts st.live).card ≤ (st.tree.liveElems st.live).card := Finset.card_image_le
  have h2 : (st.tree.liveElems st.live).card ≤ st.tree.elems.card := card_le_card (filter_subset ..)
  have h3 : st.tree.elems.card ≤ st.bs.toFinset.card :=
    card_le_card (fun e he => List.mem_toFinset.mpr (st.hTreeSubBs e he))
  have h4 : st.bs.toFinset.card ≤ st.bs.length := List.toFinset_card_le _
  have h5 := st.hBsLen
  omega

theorem BlockRep.live_space {M d root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned) :
    owned.keys.card ≤ jdConst M * (1 + weight) := by
  obtain ⟨st⟩ := hr
  have d1 : (st.rcRows ∪ st.baseRows).Disjoint st.treeHeap :=
    rows_disjoint_union_left.mpr ⟨rows_disjoint_comm st.hDisTR, rows_disjoint_comm st.hDisTB⟩
  have hcard : owned.keys.card = 1 + st.rcRows.keys.card + st.baseRows.keys.card + st.treeHeap.keys.card := by
    conv_lhs => rw [st.hOwnedEq]
    rw [keys_insert_card_of_notMem _ (fun m => st.hRootNotIn (Finmap.mem_keys.mp m)),
      rows_union_card d1, rows_union_card (rows_disjoint_comm st.hDisBR)]
    omega
  have hrc : st.rcRows.keys.card ≤ weight := by
    rw [st.hRcDll.card_eq]
    have hlen : st.rcCells.length = (UpperChain S).length := by
      simpa using congrArg List.length st.hRcMatch
    rw [hlen, chain_length]
    have hsub : vertexFinset S ⊆ S := fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)
    have hS : S.card ≤ weight := by
      have := BlockRep.hist_le_weight ⟨st⟩; rwa [st.hH] at this
    exact (card_le_card hsub).trans hS
  have hbs : st.baseRows.keys.card = weight := by rw [st.hBaseTable.card_eq, st.hBsLen]
  have htree : st.treeHeap.keys.card ≤ 11 * (M.C + 1) * weight := by
    rw [st.hTreeRep.card_eq]
    obtain ⟨hnodes, hentries⟩ := TNode.generated_entries st.hGen st.tree st.hValid st.hFits
    have hcache := TNode.cache_space st.hValid
    have helems : st.tree.elems.card ≤ weight := by
      have h3 : st.tree.elems.card ≤ st.bs.toFinset.card :=
        card_le_card (fun e he => List.mem_toFinset.mpr (st.hTreeSubBs e he))
      have h4 : st.bs.toFinset.card ≤ st.bs.length := List.toFinset_card_le _
      have h5 := st.hBsLen
      omega
    have hne : st.tree.nodes + st.tree.entries ≤ 11 * weight := by omega
    have hmul := Nat.mul_le_mul_left M.C hne
    nlinarith
  unfold jdConst unitWeight
  nlinarith

theorem BlockRep.base_disjoint {M d root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned) :
    (∀ p ∈ H, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑H : Set Point) := by
  obtain ⟨st⟩ := hr
  rw [st.hH]
  exact ⟨st.hBaseDisj, st.hBaseInj⟩

theorem BlockRep.handle_mem {M d root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned) :
    (∀ p ∈ S, handle p ∈ owned.keys) ∧ Set.InjOn handle (↑S : Set Point) := by
  obtain ⟨st⟩ := hr
  refine ⟨fun p hp => ?_, fun p1 hp1 p2 hp2 eq => ?_⟩
  · have hmem : (handle p, p) ∈ st.bs := st.hTreeSubBs _ (mem_filter.mp (st.hHandleSpec p hp)).1
    have hbk : handle p ∈ st.baseRows.keys := st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem)
    rw [st.hOwnedEq, keys_insert_eq]
    exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, hbk])
  · have h1 := (mem_filter.mp (st.hHandleSpec p1 (Finset.mem_coe.mp hp1))).1
    have h2 := (mem_filter.mp (st.hHandleSpec p2 (Finset.mem_coe.mp hp2))).1
    exact congrArg Prod.snd (st.hValid.addr_unique h1 h2 eq)

theorem BlockRep.rep_congr_dir {M d d' root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned)
    (hagree : ∀ p ∈ H, d'.base p = d.base p) :
    BlockRep M d' root handle H S weight phi owned := by
  obtain ⟨st⟩ := hr
  have hS : ∀ p ∈ S, d'.base p = d.base p := fun p hp => hagree p (st.hH ▸ hp)
  refine ⟨{ st with
    hBaseDisj := fun p hp => (hS p hp).symm ▸ st.hBaseDisj p hp
    hBaseInj := fun p1 h1 p2 h2 eq =>
      st.hBaseInj h1 h2 ((hS p1 (Finset.mem_coe.mp h1)).symm.trans (eq.trans (hS p2 (Finset.mem_coe.mp h2))))
    hRcDll := by
      have hconv : ∀ (h : Rows 10) (prevOpt headOpt : Option ℕ) (xs : List (ℕ × Point)),
          (∀ x ∈ xs, x.2 ∈ S) →
          DLL (fun q n p => rootCellRow (d.base q) n p (st.tree.handleOf q)) h prevOpt headOpt xs →
          DLL (fun q n p => rootCellRow (d'.base q) n p (st.tree.handleOf q)) h prevOpt headOpt xs := by
        intro h prevOpt headOpt xs
        induction xs generalizing h prevOpt headOpt with
        | nil => intro _ hd; exact hd
        | cons ax rest ih =>
          intro hsub hd
          obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hd
          refine ⟨rfl, restH, hnot, ?_, ih restH (some ax.1) (rest.head?.map Prod.fst) (fun x hx => hsub x (.tail _ hx)) hrest⟩
          dsimp only
          rw [hS ax.2 (hsub ax (.head _))]
      apply hconv _ _ _ _ (fun x hx => ?_) st.hRcDll
      have hmem : x.2 ∈ UpperChain S := st.hRcMatch ▸ List.mem_map_of_mem hx
      exact upperVertices_subset _ (mem_upperChain.mp hmem)
    hBaseTable := by
      refine ⟨st.hBaseTable.1, st.hBaseTable.2.1, fun e he => ?_⟩
      have hl := st.hBaseTable.2.2 e he
      cases hlive : st.live e.1 with
      | true =>
        have heS : e.2 ∈ S := by
          rw [← st.hLivePts]
          exact mem_image.mpr ⟨e, (st.hBsLiveMatch e he).mp hlive, rfl⟩
        simpa only [hlive, ↓reduceIte, hS e.2 heS] using hl
      | false =>
        simpa only [hlive, Bool.false_eq_true, ↓reduceIte] using hl
  }⟩

theorem BlockRep.closed_ptrs {M d root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned) :
    ∀ i row, owned.lookup i = some row →
      ∀ f : Fin 10, ∀ addr, row f = .ptr addr →
        addr ∈ owned.keys ∨ ∃ p ∈ H, addr = d.base p := by
  obtain ⟨st⟩ := hr
  have hmem_rc : ∀ a ∈ st.rcRows.keys, a ∈ owned.keys := fun a ha => by
    rw [st.hOwnedEq, keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, ha])
  have hmem_base : ∀ a ∈ st.baseRows.keys, a ∈ owned.keys := fun a ha => by
    rw [st.hOwnedEq, keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, ha])
  have hmem_tree : ∀ a ∈ st.treeHeap.keys, a ∈ owned.keys := fun a ha => by
    rw [st.hOwnedEq, keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, ha])
  intro i row lk f addr hptr
  rw [st.hOwnedEq] at lk
  by_cases eq : i = root
  · subst eq
    rw [Finmap.lookup_insert] at lk; obtain rfl := Option.some.inj lk
    fin_cases f <;> simp [headerRow, mkRow] at hptr
    · cases hrc : st.rcHead with
      | none => simp [hrc, optPtr] at hptr
      | some a =>
        simp [hrc, optPtr] at hptr; subst hptr
        cases hcells : st.rcCells with
        | nil =>
          have hd := st.hRcDll
          rw [hcells] at hd
          rw [hd.1] at hrc; cases hrc
        | cons c cs =>
          have hd := st.hRcDll
          rw [hcells] at hd
          obtain ⟨hsome, _, _, hEq, _⟩ := hd
          rw [hrc] at hsome; obtain rfl := Option.some.inj hsome
          exact .inl (hmem_rc _ (by rw [hEq, keys_insert_eq]; exact Finset.mem_insert_self ..))
    · subst hptr; exact .inl (hmem_tree _ st.hTreeRep.root_mem)
    · subst hptr
      have hm : st.blHead ∈ st.bs.map Prod.fst := st.hBlHead ▸ List.mem_map_of_mem (List.head_mem st.hBsNe)
      exact .inl (hmem_base _ (st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr hm))
    · subst hptr
      have hm : st.blTail ∈ st.bs.map Prod.fst := st.hBlTail ▸ List.mem_map_of_mem (List.getLast_mem st.hBsNe)
      exact .inl (hmem_base _ (st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr hm))
  · rw [Finmap.lookup_insert_of_ne _ eq] at lk
    by_cases hiR : i ∈ st.rcRows
    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hiR)),
        Finmap.lookup_union_left hiR] at lk
      obtain ⟨q, n, p, hmem, rfl, hn, hp⟩ := st.hRcDll.lookup_mem lk
      have hqU : q ∈ UpperChain S := st.hRcMatch ▸ List.mem_map_of_mem hmem
      have hqS : q ∈ S := upperVertices_subset _ (mem_upperChain.mp hqU)
      fin_cases f <;> simp [rootCellRow, mkRow] at hptr
      · subst hptr; exact .inr ⟨q, st.hH ▸ hqS, rfl⟩
      · cases n with
        | none => simp [optPtr] at hptr
        | some a => simp [optPtr] at hptr; subst hptr; exact .inl (hmem_rc a (hn a rfl))
      · cases p with
        | none => simp [optPtr] at hptr
        | some a =>
          simp [optPtr] at hptr; subst hptr
          rcases hp a rfl with hmk | hnone
          · exact .inl (hmem_rc a hmk)
          · cases hnone
      · subst hptr
        have hqT : q ∈ UpperChain st.tree.pts := by
          rw [st.hRootLive.chain_eq_livePts, st.hLivePts]; exact hqU
        have hmT := TNode.handleOf_mem (t := st.tree) (upperVertices_subset _ (mem_upperChain.mp hqT))
        have hmB := st.hTreeSubBs _ hmT
        exact .inl (hmem_base _ (st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmB)))
    · by_cases hiB : i ∈ st.baseRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hiB)),
          Finmap.lookup_union_right hiR] at lk
        obtain ⟨p, hmem, rfl⟩ := st.hBaseTable.lookup_of_mem lk
        fin_cases f <;> simp [baseRow, mkRow] at hptr
        · split_ifs at hptr with hlive
          · simp [optPtr] at hptr; subst hptr
            have hpS : p ∈ S := by
              rw [← st.hLivePts]
              exact mem_image.mpr ⟨(i, p), (st.hBsLiveMatch (i, p) hmem).mp hlive, rfl⟩
            exact .inr ⟨p, st.hH ▸ hpS, rfl⟩
          · simp [optPtr] at hptr
        · split_ifs at hptr
        · split_ifs at hptr
        · cases hfind : st.rcCells.find? (fun cp => st.tree.handleOf cp.2 == i) with
          | none => simp [hfind, optPtr] at hptr
          | some cp =>
            simp [hfind, optPtr] at hptr; subst hptr
            have hmc := List.mem_of_find?_eq_some hfind
            exact .inl (hmem_rc _ (st.hRcDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmc)))
        · cases hlm : st.leafMap i with
          | none => simp [hlm, optPtr] at hptr
          | some pair =>
            simp [hlm, optPtr] at hptr; subst hptr
            exact .inl (hmem_tree _ (st.hTreeRep.leafMap_mem i pair.1 pair.2 hlm).1)
        · cases hlm : st.leafMap i with
          | none => simp [hlm, optPtr] at hptr
          | some pair =>
            simp [hlm, optPtr] at hptr; subst hptr
            exact .inl (hmem_tree _ (st.hTreeRep.leafMap_mem i pair.1 pair.2 hlm).2)
        · cases htp : st.topIn i with
          | none => simp [htp, optPtr] at hptr
          | some a =>
            simp [htp, optPtr] at hptr; subst hptr
            exact .inl (hmem_tree _ (st.hTreeRep.topIn_mem i a htp))
        · cases hnx : nextInList st.bs i with
          | none => simp [hnx, optPtr] at hptr
          | some a =>
            simp [hnx, optPtr] at hptr; subst hptr
            exact .inl (hmem_base _ (st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (nextInList_mem hnx)))
      · have hnRB : i ∉ st.rcRows ∪ st.baseRows := fun m => (Finmap.mem_union.mp m).elim hiR hiB
        rw [Finmap.lookup_union_right hnRB] at lk
        rcases st.hTreeRep.closed_ptrs st.hValid i row lk f addr hptr with hinT | hinA | ⟨_, hnone⟩
        · exact .inl (hmem_tree addr hinT)
        · obtain ⟨e, he, rfl⟩ := mem_image.mp hinA
          have hmB := st.hTreeSubBs e he
          exact .inl (hmem_base _ (st.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmB)))
        · cases hnone

theorem BlockRep.root_chain {M d root handle H S weight phi owned}
    (hr : BlockRep M d root handle H S weight phi owned) :
    ∃ row, owned.lookup root = some row ∧ UpperChainList10 d owned S (row 0) := by
  obtain ⟨st⟩ := hr
  refine ⟨headerRow st.rcHead st.treeRoot st.blHead st.blTail, ?_, ?_⟩
  · exact (congrArg (Finmap.lookup root) st.hOwnedEq).trans (Finmap.lookup_insert _)
  · refine ⟨st.rcCells.map Prod.fst, st.hRcDll.keys_eq.2, ?_⟩
    have hpkt : Packet10 d st.rcRows (optPtr st.rcHead) (st.rcCells.map (fun ax => id ax.2)) (st.rcCells.map Prod.fst) :=
      st.hRcDll.to_packet10 (pt := id) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    have hmap : st.rcCells.map (fun ax => id ax.2) = UpperChain S := st.hRcMatch
    rw [hmap] at hpkt
    change Packet10 d owned (optPtr st.rcHead) (UpperChain S) (st.rcCells.map Prod.fst)
    have lift : ∀ {ps : List Point} {as_ : List ℕ} {w : Word},
        Packet10 d st.rcRows w ps as_ →
        (∀ a ∈ as_, owned.lookup a = st.rcRows.lookup a) →
        Packet10 d owned w ps as_ := by
      intro ps
      induction ps with
      | nil => intro as_ w hp _; cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
      | cons q qs ih =>
        intro as_ w hp heq
        cases as_ with
        | nil => exact hp.elim
        | cons a rest =>
          obtain ⟨rfl, row, lk, r0, tail⟩ := hp
          exact ⟨rfl, row, (heq a (.head _)).trans lk, r0, ih tail (fun b hb => heq b (.tail _ hb))⟩
    apply lift hpkt
    intro a ha
    have hmR : a ∈ st.rcRows := Finmap.mem_keys.mp (st.hRcDll.keys_eq.1 ▸ List.mem_toFinset.mpr ha)
    have hne : a ≠ root := fun eq => by
      have hm : a ∈ st.rcRows ∪ st.baseRows ∪ st.treeHeap :=
        Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hmR)))
      exact st.hRootNotIn ((congrArg (fun k => k ∈ st.rcRows ∪ st.baseRows ∪ st.treeHeap) eq).mp hm)
    exact (congrArg (Finmap.lookup a) st.hOwnedEq).trans (by
      rw [Finmap.lookup_insert_of_ne _ hne,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hmR)),
        Finmap.lookup_union_left hmR])

/-! ### `makeSet` Routine & Verification -/

/-- `makeSet` routine (`reg 0 = ptr (d.base p)`):
allocates `hnd` (intBase), `lf` (leaf), `lc` (leafCell), `rc` (rootCell), `root` (header),
returning `reg 9 = ptr root`, `reg 8 = ptr hnd`. -/
def makeSetCode (M : PhysMerger) : Routine (Regs M) 10 :=
  let rExt := pubReg M 0
  let rHnd := pubReg M 8
  let rRoot := pubReg M 9
  let rX := cReg M 0
  let rY := cReg M 1
  let rLf := cReg M 2
  let rLc := cReg M 3
  let rRc := cReg M 4
  let rZero := cReg M 5
  let rOne := cReg M 6
  let pre := seqList rZero [
    rRead rExt 0 rX, rRead rExt 1 rY, rConst 0 rZero, rConst 1 rOne,
    rAlloc rHnd, rAlloc rLf, rAlloc rLc, rAlloc rRc, rAlloc rRoot]
  let fillHnd := seqList rZero [
    rWrite rHnd 0 rX, rWrite rHnd 1 rY, rWrite rHnd 2 rExt,
    rWrite rHnd 4 rOne, rWrite rHnd 5 rRc, rWrite rHnd 6 rLf, rWrite rHnd 7 rLc]
  let fillLf := seqList rZero [rWrite rLf 0 rZero, rWrite rLf 1 rOne, rWrite rLf 2 rLc]
  let fillLc := rWrite rLc 0 rHnd
  let fillRc := seqList rZero [rWrite rRc 0 rExt, rWrite rRc 3 rHnd]
  let fillRt := seqList rZero [rWrite rRoot 0 rRc, rWrite rRoot 1 rLf, rWrite rRoot 2 rHnd, rWrite rRoot 3 rHnd]
  seqList rZero [pre, fillHnd, fillLf, fillLc, fillRc, fillRt]

theorem singleton_upperChain (p : Point) : UpperChain ({p} : Finset Point) = [p] := by
  have hv : vertexFinset ({p} : Finset Point) = {p} := by
    ext q; rw [mem_vertexFinset, Finset.mem_singleton]
    constructor
    · exact fun h => Finset.mem_singleton.mp (upperVertices_subset _ h)
    · rintro rfl
      exact (upperVertex_iff_erase (Finset.mem_singleton_self q)).mpr (by simp)
  simp [UpperChain, hv]

theorem seqList_pair {R F : ℕ} (g : Fin R) {P Q : Routine R F}
    {s t u : Store R F} {k1 p1 k2 p2 : ℕ}
    (h1 : P.Runs s t k1 p1) (h2 : Q.Runs t u k2 p2) :
    (seqList g [P, Q]).Runs s u (k1 + 1 + k2) (max p1 p2) :=
  Routine.seq_runs g h1 h2

theorem seqList_cons {R F : ℕ} (g : Fin R) {P Q : Routine R F} {Ps : List (Routine R F)}
    {s t u : Store R F} {k1 p1 k2 p2 : ℕ}
    (h1 : P.Runs s t k1 p1) (h2 : (seqList g (Q :: Ps)).Runs t u k2 p2) :
    (seqList g (P :: Q :: Ps)).Runs s u (k1 + 1 + k2) (max p1 p2) :=
  Routine.seq_runs g h1 h2

theorem makeSet_runs (M : PhysMerger) (d : Directory) (p : Point)
    (s : Store (Regs M) 10) (frame : Rows 10)
    (hheap : s.heap = frame)
    (hdir : DirStored10 d frame {p})
    (hr0 : s.reg (pubReg M 0) = .ptr (d.base p)) :
    ∃ t owned root hnd phi work,
      (makeSetCode M).Runs s t work (jdConst M + frame.keys.card) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg (pubReg M 9) = .ptr root ∧
      t.reg (pubReg M 8) = .ptr hnd ∧
      BlockRep M d root (fun _ => hnd) {p} {p} 1 phi owned ∧
      work + phi ≤ jdConst M := by
  obtain ⟨extRow, hExtLk, hExt0, hExt1⟩ := hdir.1 p (Finset.mem_singleton_self p)
  let rExt := pubReg M 0
  let rHnd := pubReg M 8
  let rRoot := pubReg M 9
  let rX := cReg M 0; let rY := cReg M 1; let rLf := cReg M 2
  let rLc := cReg M 3; let rRc := cReg M 4; let rZero := cReg M 5; let rOne := cReg M 6
  have hne : ∀ (a b : Fin (Regs M)), a.val ≠ b.val → a ≠ b := fun _ _ h eq => h (congrArg Fin.val eq)
  have s1_r := rRead_runs s rExt 0 rX hr0 (hheap.symm ▸ hExtLk)
  let s1 := s.put rX (.scalar p.1)
  have h1 : s.put rX (extRow 0) = s1 := by simp [s1, hExt0]
  rw [h1] at s1_r
  have s2_r := rRead_runs s1 rExt 1 rY (by simp [s1, Store.put, rExt, rX, pubReg_ne_cReg, hr0]) (hheap.symm ▸ hExtLk)
  let s2 := s1.put rY (.scalar p.2)
  have h2 : s1.put rY (extRow 1) = s2 := by simp [s2, hExt1]
  rw [h2] at s2_r
  have s3_r := rConst_runs s2 0 rZero
  let s3 := s2.put rZero (.scalar 0)
  have s4_r := rConst_runs s3 1 rOne
  let s4 := s3.put rOne (.scalar 1)
  have s5_r := rAlloc_runs s4 rHnd
  let hnd := s4.heap.keys.sup Nat.succ
  let s5 : Store (Regs M) 10 := ⟨Function.update s4.reg rHnd (.ptr hnd), s4.heap.insert hnd (fun _ => .nil)⟩
  have hhndF : hnd ∉ frame.keys := by simpa [s4, s3, s2, s1, Store.put, hheap, hnd] using fresh_notMem s4.heap
  have s6_r := rAlloc_runs s5 rLf
  let lf := s5.heap.keys.sup Nat.succ
  let s6 : Store (Regs M) 10 := ⟨Function.update s5.reg rLf (.ptr lf), s5.heap.insert lf (fun _ => .nil)⟩
  have hlf5 : lf ∉ s5.heap.keys := fresh_notMem s5.heap
  have hlfF : lf ∉ frame.keys := fun m => hlf5 (by simp [s5, s4, s3, s2, s1, Store.put, hheap, keys_insert_eq, m])
  have hlfH : lf ≠ hnd := fun e => hlf5 (by rw [e]; simp [s5, keys_insert_eq])
  have s7_r := rAlloc_runs s6 rLc
  let lc := s6.heap.keys.sup Nat.succ
  let s7 : Store (Regs M) 10 := ⟨Function.update s6.reg rLc (.ptr lc), s6.heap.insert lc (fun _ => .nil)⟩
  have hlc6 : lc ∉ s6.heap.keys := fresh_notMem s6.heap
  have hlcF : lc ∉ frame.keys := fun m => hlc6 (by simp [s6, s5, s4, s3, s2, s1, Store.put, hheap, keys_insert_eq, m])
  have hlcH : lc ≠ hnd := fun e => hlc6 (by rw [e]; simp [s6, s5, keys_insert_eq])
  have hlcL : lc ≠ lf := fun e => hlc6 (by rw [e]; simp [s6, keys_insert_eq])
  have s8_r := rAlloc_runs s7 rRc
  let rc := s7.heap.keys.sup Nat.succ
  let s8 : Store (Regs M) 10 := ⟨Function.update s7.reg rRc (.ptr rc), s7.heap.insert rc (fun _ => .nil)⟩
  have hrc7 : rc ∉ s7.heap.keys := fresh_notMem s7.heap
  have hrcF : rc ∉ frame.keys := fun m => hrc7 (by simp [s7, s6, s5, s4, s3, s2, s1, Store.put, hheap, keys_insert_eq, m])
  have hrcH : rc ≠ hnd := fun e => hrc7 (by rw [e]; simp [s7, s6, s5, keys_insert_eq])
  have hrcL : rc ≠ lf := fun e => hrc7 (by rw [e]; simp [s7, s6, keys_insert_eq])
  have hrcC : rc ≠ lc := fun e => hrc7 (by rw [e]; simp [s7, keys_insert_eq])
  have s9_r := rAlloc_runs s8 rRoot
  let root := s8.heap.keys.sup Nat.succ
  let s9 : Store (Regs M) 10 := ⟨Function.update s8.reg rRoot (.ptr root), s8.heap.insert root (fun _ => .nil)⟩
  have hrt8 : root ∉ s8.heap.keys := fresh_notMem s8.heap
  have hrtF : root ∉ frame.keys := fun m => hrt8 (by simp [s8, s7, s6, s5, s4, s3, s2, s1, Store.put, hheap, keys_insert_eq, m])
  have hrtH : root ≠ hnd := fun e => hrt8 (by rw [e]; simp [s8, s7, s6, s5, keys_insert_eq])
  have hrtL : root ≠ lf := fun e => hrt8 (by rw [e]; simp [s8, s7, s6, keys_insert_eq])
  have hrtC : root ≠ lc := fun e => hrt8 (by rw [e]; simp [s8, s7, keys_insert_eq])
  have hrtR : root ≠ rc := fun e => hrt8 (by rw [e]; simp [s8, keys_insert_eq])
  have hneC : ∀ (i j : Fin 24), i ≠ j → cReg M i ≠ cReg M j := fun _ _ h e => h (cReg_inj M e)
  have hRgExt : s9.reg rExt = .ptr (d.base p) := by
    have h08 : rExt ≠ rHnd := hne _ _ (by simp [rExt, rHnd, pubReg])
    have h09 : rExt ≠ rRoot := hne _ _ (by simp [rExt, rRoot, pubReg])
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put,
      Function.update_of_ne h09, Function.update_of_ne (pubReg_ne_cReg M 0 4),
      Function.update_of_ne (pubReg_ne_cReg M 0 3), Function.update_of_ne (pubReg_ne_cReg M 0 2),
      Function.update_of_ne h08, Function.update_of_ne (pubReg_ne_cReg M 0 6),
      Function.update_of_ne (pubReg_ne_cReg M 0 5), Function.update_of_ne (pubReg_ne_cReg M 0 1),
      Function.update_of_ne (pubReg_ne_cReg M 0 0), rExt, rHnd, rRoot, rX, rY, rLf, rLc, rRc, rZero, rOne]
    exact hr0
  have hRgHnd : s9.reg rHnd = .ptr hnd := by
    have h89 : rHnd ≠ rRoot := hne _ _ (by simp [rHnd, rRoot, pubReg])
    simp only [s9, s8, s7, s6, s5,
      Function.update_of_ne h89, Function.update_of_ne (pubReg_ne_cReg M 8 4),
      Function.update_of_ne (pubReg_ne_cReg M 8 3), Function.update_of_ne (pubReg_ne_cReg M 8 2),
      Function.update_self, rHnd, rRoot, rLf, rLc, rRc]
  have hRgRoot : s9.reg rRoot = .ptr root := by simp [s9]
  have hRgX : s9.reg rX = .scalar p.1 := by
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put,
      Function.update_of_ne (pubReg_ne_cReg M 9 0).symm, Function.update_of_ne (hneC 0 4 (by decide)),
      Function.update_of_ne (hneC 0 3 (by decide)), Function.update_of_ne (hneC 0 2 (by decide)),
      Function.update_of_ne (pubReg_ne_cReg M 8 0).symm, Function.update_of_ne (hneC 0 6 (by decide)),
      Function.update_of_ne (hneC 0 5 (by decide)), Function.update_of_ne (hneC 0 1 (by decide)),
      Function.update_self, rX, rY, rLf, rLc, rRc, rZero, rOne, rHnd, rRoot]
  have hRgY : s9.reg rY = .scalar p.2 := by
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, Store.put,
      Function.update_of_ne (pubReg_ne_cReg M 9 1).symm, Function.update_of_ne (hneC 1 4 (by decide)),
      Function.update_of_ne (hneC 1 3 (by decide)), Function.update_of_ne (hneC 1 2 (by decide)),
      Function.update_of_ne (pubReg_ne_cReg M 8 1).symm, Function.update_of_ne (hneC 1 6 (by decide)),
      Function.update_of_ne (hneC 1 5 (by decide)), Function.update_self,
      rY, rLf, rLc, rRc, rZero, rOne, rHnd, rRoot]
  have hRgZero : s9.reg rZero = .scalar 0 := by
    simp only [s9, s8, s7, s6, s5, s4, s3, Store.put,
      Function.update_of_ne (pubReg_ne_cReg M 9 5).symm, Function.update_of_ne (hneC 5 4 (by decide)),
      Function.update_of_ne (hneC 5 3 (by decide)), Function.update_of_ne (hneC 5 2 (by decide)),
      Function.update_of_ne (pubReg_ne_cReg M 8 5).symm, Function.update_of_ne (hneC 5 6 (by decide)),
      Function.update_self, rLf, rLc, rRc, rZero, rOne, rHnd, rRoot]
  have hRgOne : s9.reg rOne = .scalar 1 := by
    simp only [s9, s8, s7, s6, s5, s4, Store.put,
      Function.update_of_ne (pubReg_ne_cReg M 9 6).symm, Function.update_of_ne (hneC 6 4 (by decide)),
      Function.update_of_ne (hneC 6 3 (by decide)), Function.update_of_ne (hneC 6 2 (by decide)),
      Function.update_of_ne (pubReg_ne_cReg M 8 6).symm, Function.update_self,
      rLf, rLc, rRc, rOne, rHnd, rRoot]
  have hRgLf : s9.reg rLf = .ptr lf := by
    simp only [s9, s8, s7, s6,
      Function.update_of_ne (pubReg_ne_cReg M 9 2).symm, Function.update_of_ne (hneC 2 4 (by decide)),
      Function.update_of_ne (hneC 2 3 (by decide)), Function.update_self, rLf, rLc, rRc, rRoot]
  have hRgLc : s9.reg rLc = .ptr lc := by
    simp only [s9, s8, s7,
      Function.update_of_ne (pubReg_ne_cReg M 9 3).symm, Function.update_of_ne (hneC 3 4 (by decide)),
      Function.update_self, rLc, rRc, rRoot]
  have hRgRc : s9.reg rRc = .ptr rc := by
    simp only [s9, s8, Function.update_of_ne (pubReg_ne_cReg M 9 4).symm, Function.update_self, rRc, rRoot]
  have hsz4 : s4.size = frame.keys.card := by simp [s4, s3, s2, s1, Store.size, Store.put, hheap]
  have hsz5 : s5.size = frame.keys.card + 1 := by
    change (s4.heap.insert hnd _).keys.card = _
    rw [keys_insert_card_of_notMem _ (fresh_notMem s4.heap)]; exact congrArg (· + 1) hsz4
  have hsz6 : s6.size = frame.keys.card + 2 := by
    change (s5.heap.insert lf _).keys.card = _
    rw [keys_insert_card_of_notMem _ hlf5]; exact congrArg (· + 1) hsz5
  have hsz7 : s7.size = frame.keys.card + 3 := by
    change (s6.heap.insert lc _).keys.card = _
    rw [keys_insert_card_of_notMem _ hlc6]; exact congrArg (· + 1) hsz6
  have hsz8 : s8.size = frame.keys.card + 4 := by
    change (s7.heap.insert rc _).keys.card = _
    rw [keys_insert_card_of_notMem _ hrc7]; exact congrArg (· + 1) hsz7
  have hsz9 : s9.size = frame.keys.card + 5 := by
    change (s8.heap.insert root _).keys.card = _
    rw [keys_insert_card_of_notMem _ hrt8]; exact congrArg (· + 1) hsz8
  have hlkHnd9 : s9.heap.lookup hnd = some (fun _ => .nil) := by
    simp [s9, s8, s7, s6, s5, Finmap.lookup_insert_of_ne _ hrtH.symm,
      Finmap.lookup_insert_of_ne _ hrcH.symm, Finmap.lookup_insert_of_ne _ hlcH.symm,
      Finmap.lookup_insert_of_ne _ hlfH.symm]
  let rowH := baseRow p (some (d.base p)) true true (some rc) (some lf) (some lc) none none
  let rowLf := leafNodeRow 1 (some lc)
  let rowLc := leafCellRow hnd none none
  let rowRc := rootCellRow (d.base p) none none hnd
  let rowRt := headerRow (some rc) lf hnd hnd
  have hhp : ∀ (h : Rows 10) a r1 r2, (h.insert a r1).insert a r2 = h.insert a r2 := by
    intro h a r1 r2; ext i; simp
  have wHnd : (seqList rZero [rWrite rHnd 0 rX, rWrite rHnd 1 rY, rWrite rHnd 2 rExt,
      rWrite rHnd 4 rOne, rWrite rHnd 5 rRc, rWrite rHnd 6 rLf, rWrite rHnd 7 rLc]).Runs
      s9 ⟨s9.reg, s9.heap.insert hnd rowH⟩ 13 s9.size := by
    let rw0 : Fin 10 → Word := fun _ => .nil
    let rw1 := Function.update rw0 0 (s9.reg rX)
    let rw2 := Function.update rw1 1 (s9.reg rY)
    let rw3 := Function.update rw2 2 (s9.reg rExt)
    let rw4 := Function.update rw3 4 (s9.reg rOne)
    let rw5 := Function.update rw4 5 (s9.reg rRc)
    let rw6 := Function.update rw5 6 (s9.reg rLf)
    let rw7 := Function.update rw6 7 (s9.reg rLc)
    have e1 := rWrite_runs s9 rHnd 0 rX hRgHnd hlkHnd9
    have e2 := rWrite_runs ⟨s9.reg, s9.heap.insert hnd rw1⟩ rHnd 1 rY hRgHnd (Finmap.lookup_insert _)
    rw [hhp] at e2
    have e3 := rWrite_runs ⟨s9.reg, s9.heap.insert hnd rw2⟩ rHnd 2 rExt hRgHnd (Finmap.lookup_insert _)
    rw [hhp] at e3
    have e4 := rWrite_runs ⟨s9.reg, s9.heap.insert hnd rw3⟩ rHnd 4 rOne hRgHnd (Finmap.lookup_insert _)
    rw [hhp] at e4
    have e5 := rWrite_runs ⟨s9.reg, s9.heap.insert hnd rw4⟩ rHnd 5 rRc hRgHnd (Finmap.lookup_insert _)
    rw [hhp] at e5
    have e6 := rWrite_runs ⟨s9.reg, s9.heap.insert hnd rw5⟩ rHnd 6 rLf hRgHnd (Finmap.lookup_insert _)
    rw [hhp] at e6
    have e7 := rWrite_runs ⟨s9.reg, s9.heap.insert hnd rw6⟩ rHnd 7 rLc hRgHnd (Finmap.lookup_insert _)
    rw [hhp] at e7
    have hrow : rw7 = rowH := by
      funext k; fin_cases k <;> simp [rw7, rw6, rw5, rw4, rw3, rw2, rw1, rw0, rowH, baseRow, mkRow, optPtr, hRgX, hRgY, hRgExt, hRgOne, hRgRc, hRgLf, hRgLc]
    have hcomb := seqList_cons rZero e1 (seqList_cons rZero e2 (seqList_cons rZero e3 (seqList_cons rZero e4
      (seqList_cons rZero e5 (seqList_pair rZero e6 e7)))))
    have hcomb' : (seqList rZero [rWrite rHnd 0 rX, rWrite rHnd 1 rY, rWrite rHnd 2 rExt,
        rWrite rHnd 4 rOne, rWrite rHnd 5 rRc, rWrite rHnd 6 rLf, rWrite rHnd 7 rLc]).Runs
        s9 ⟨s9.reg, s9.heap.insert hnd rw7⟩ _ _ := hcomb
    rw [hrow] at hcomb'
    have hsz : ∀ r, (⟨s9.reg, s9.heap.insert hnd r⟩ : Store (Regs M) 10).size = s9.size := fun r =>
      keys_insert_card_of_mem r (Finmap.mem_of_lookup_eq_some hlkHnd9)
    simpa only [hsz, max_self] using hcomb'.mono (by omega) le_rfl
  let sH : Store (Regs M) 10 := ⟨s9.reg, s9.heap.insert hnd rowH⟩
  have hszH : sH.size = s9.size := keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkHnd9)
  have hlkLfH : sH.heap.lookup lf = some (fun _ => .nil) := by
    simp [sH, s9, s8, s7, s6, Finmap.lookup_insert_of_ne _ hlfH,
      Finmap.lookup_insert_of_ne _ hrtL.symm, Finmap.lookup_insert_of_ne _ hrcL.symm,
      Finmap.lookup_insert_of_ne _ hlcL.symm]
  have wLf : (seqList rZero [rWrite rLf 0 rZero, rWrite rLf 1 rOne, rWrite rLf 2 rLc]).Runs
      sH ⟨s9.reg, sH.heap.insert lf rowLf⟩ 5 s9.size := by
    let rw0 : Fin 10 → Word := fun _ => .nil
    let rw1 := Function.update rw0 0 (s9.reg rZero)
    let rw2 := Function.update rw1 1 (s9.reg rOne)
    let rw3 := Function.update rw2 2 (s9.reg rLc)
    have e1 := rWrite_runs sH rLf 0 rZero hRgLf hlkLfH
    have e2 := rWrite_runs ⟨s9.reg, sH.heap.insert lf rw1⟩ rLf 1 rOne hRgLf (Finmap.lookup_insert _)
    rw [hhp] at e2
    have e3 := rWrite_runs ⟨s9.reg, sH.heap.insert lf rw2⟩ rLf 2 rLc hRgLf (Finmap.lookup_insert _)
    rw [hhp] at e3
    have hrow : rw3 = rowLf := by
      funext k; fin_cases k <;> simp [rw3, rw2, rw1, rw0, rowLf, leafNodeRow, mkRow, optPtr, hRgZero, hRgOne, hRgLc]
    have hcomb := seqList_cons rZero e1 (seqList_pair rZero e2 e3)
    have hcomb' : (seqList rZero [rWrite rLf 0 rZero, rWrite rLf 1 rOne, rWrite rLf 2 rLc]).Runs
        sH ⟨s9.reg, sH.heap.insert lf rw3⟩ _ _ := hcomb
    rw [hrow] at hcomb'
    have hsz : ∀ r, (⟨s9.reg, sH.heap.insert lf r⟩ : Store (Regs M) 10).size = s9.size := fun r =>
      (keys_insert_card_of_mem r (Finmap.mem_of_lookup_eq_some hlkLfH)).trans hszH
    simpa only [hszH, hsz, max_self] using hcomb'.mono (by omega) le_rfl
  let sL : Store (Regs M) 10 := ⟨s9.reg, sH.heap.insert lf rowLf⟩
  have hszL : sL.size = s9.size := (keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkLfH)).trans hszH
  have hlkLcL : sL.heap.lookup lc = some (fun _ => .nil) := by
    simp [sL, sH, s9, s8, s7, Finmap.lookup_insert_of_ne _ hlcL,
      Finmap.lookup_insert_of_ne _ hlcH, Finmap.lookup_insert_of_ne _ hrtC.symm,
      Finmap.lookup_insert_of_ne _ hrcC.symm]
  have wLc : (rWrite rLc 0 rHnd).Runs sL ⟨s9.reg, sL.heap.insert lc rowLc⟩ 1 s9.size := by
    have e1 := rWrite_runs sL rLc 0 rHnd hRgLc hlkLcL
    have hrow : Function.update (fun _ : Fin 10 => Word.nil) 0 (s9.reg rHnd) = rowLc := by
      funext k; fin_cases k <;> simp [rowLc, leafCellRow, mkRow, optPtr, hRgHnd]
    rw [hrow, hszL] at e1; exact e1
  let sC : Store (Regs M) 10 := ⟨s9.reg, sL.heap.insert lc rowLc⟩
  have hszC : sC.size = s9.size := (keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkLcL)).trans hszL
  have hlkRcC : sC.heap.lookup rc = some (fun _ => .nil) := by
    simp [sC, sL, sH, s9, s8, Finmap.lookup_insert_of_ne _ hrcC,
      Finmap.lookup_insert_of_ne _ hrcL, Finmap.lookup_insert_of_ne _ hrcH,
      Finmap.lookup_insert_of_ne _ hrtR.symm]
  have wRc : (seqList rZero [rWrite rRc 0 rExt, rWrite rRc 3 rHnd]).Runs
      sC ⟨s9.reg, sC.heap.insert rc rowRc⟩ 3 s9.size := by
    let rw0 : Fin 10 → Word := fun _ => .nil
    let rw1 := Function.update rw0 0 (s9.reg rExt)
    let rw2 := Function.update rw1 3 (s9.reg rHnd)
    have e1 := rWrite_runs sC rRc 0 rExt hRgRc hlkRcC
    have e2 := rWrite_runs ⟨s9.reg, sC.heap.insert rc rw1⟩ rRc 3 rHnd hRgRc (Finmap.lookup_insert _)
    rw [hhp] at e2
    have hrow : rw2 = rowRc := by
      funext k; fin_cases k <;> simp [rw2, rw1, rw0, rowRc, rootCellRow, mkRow, optPtr, hRgExt, hRgHnd]
    have hcomb := seqList_pair rZero e1 e2
    have hcomb' : (seqList rZero [rWrite rRc 0 rExt, rWrite rRc 3 rHnd]).Runs
        sC ⟨s9.reg, sC.heap.insert rc rw2⟩ _ _ := hcomb
    rw [hrow] at hcomb'
    have hsz : ∀ r, (⟨s9.reg, sC.heap.insert rc r⟩ : Store (Regs M) 10).size = s9.size := fun r =>
      (keys_insert_card_of_mem r (Finmap.mem_of_lookup_eq_some hlkRcC)).trans hszC
    simpa only [hszC, hsz, max_self] using hcomb'.mono (by omega) le_rfl
  let sR : Store (Regs M) 10 := ⟨s9.reg, sC.heap.insert rc rowRc⟩
  have hszR : sR.size = s9.size := (keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkRcC)).trans hszC
  have hlkRtR : sR.heap.lookup root = some (fun _ => .nil) := by
    simp [sR, sC, sL, sH, s9, Finmap.lookup_insert_of_ne _ hrtR,
      Finmap.lookup_insert_of_ne _ hrtC, Finmap.lookup_insert_of_ne _ hrtL,
      Finmap.lookup_insert_of_ne _ hrtH]
  have wRt : (seqList rZero [rWrite rRoot 0 rRc, rWrite rRoot 1 rLf, rWrite rRoot 2 rHnd, rWrite rRoot 3 rHnd]).Runs
      sR ⟨s9.reg, sR.heap.insert root rowRt⟩ 7 s9.size := by
    let rw0 : Fin 10 → Word := fun _ => .nil
    let rw1 := Function.update rw0 0 (s9.reg rRc)
    let rw2 := Function.update rw1 1 (s9.reg rLf)
    let rw3 := Function.update rw2 2 (s9.reg rHnd)
    let rw4 := Function.update rw3 3 (s9.reg rHnd)
    have e1 := rWrite_runs sR rRoot 0 rRc hRgRoot hlkRtR
    have e2 := rWrite_runs ⟨s9.reg, sR.heap.insert root rw1⟩ rRoot 1 rLf hRgRoot (Finmap.lookup_insert _)
    rw [hhp] at e2
    have e3 := rWrite_runs ⟨s9.reg, sR.heap.insert root rw2⟩ rRoot 2 rHnd hRgRoot (Finmap.lookup_insert _)
    rw [hhp] at e3
    have e4 := rWrite_runs ⟨s9.reg, sR.heap.insert root rw3⟩ rRoot 3 rHnd hRgRoot (Finmap.lookup_insert _)
    rw [hhp] at e4
    have hrow : rw4 = rowRt := by
      funext k; fin_cases k <;> simp [rw4, rw3, rw2, rw1, rw0, rowRt, headerRow, mkRow, optPtr, hRgRc, hRgLf, hRgHnd]
    have hcomb := seqList_cons rZero e1 (seqList_cons rZero e2 (seqList_pair rZero e3 e4))
    have hcomb' : (seqList rZero [rWrite rRoot 0 rRc, rWrite rRoot 1 rLf, rWrite rRoot 2 rHnd, rWrite rRoot 3 rHnd]).Runs
        sR ⟨s9.reg, sR.heap.insert root rw4⟩ _ _ := hcomb
    rw [hrow] at hcomb'
    have hsz : ∀ r, (⟨s9.reg, sR.heap.insert root r⟩ : Store (Regs M) 10).size = s9.size := fun r =>
      (keys_insert_card_of_mem r (Finmap.mem_of_lookup_eq_some hlkRtR)).trans hszR
    simpa only [hszR, hsz, max_self] using hcomb'.mono (by omega) le_rfl
  let t : Store (Regs M) 10 := ⟨s9.reg, sR.heap.insert root rowRt⟩
  have hPre : (seqList rZero [rRead rExt 0 rX, rRead rExt 1 rY, rConst 0 rZero, rConst 1 rOne,
      rAlloc rHnd, rAlloc rLf, rAlloc rLc, rAlloc rRc, rAlloc rRoot]).Runs s s9 17 (frame.keys.card + 5) := by
    dsimp only at s5_r s6_r s7_r s8_r s9_r
    have c := seqList_cons rZero s1_r (seqList_cons rZero s2_r (seqList_cons rZero s3_r (seqList_cons rZero s4_r
      (seqList_cons rZero s5_r (seqList_cons rZero s6_r (seqList_cons rZero s7_r (seqList_pair rZero s8_r s9_r)))))))
    have hsz1 : s1.size = frame.keys.card := by simp [s1, Store.size, Store.put, hheap]
    have hsz2 : s2.size = frame.keys.card := by simp [s2, s1, Store.size, Store.put, hheap]
    have hsz3 : s3.size = frame.keys.card := by simp [s3, s2, s1, Store.size, Store.put, hheap]
    have hsz0 : s.size = frame.keys.card := by simp [Store.size, hheap]
    exact c.mono (by omega) (by omega)
  have hWhole : (makeSetCode M).Runs s t 51 (frame.keys.card + 5) := by
    have c := seqList_cons rZero hPre (seqList_cons rZero wHnd (seqList_cons rZero wLf (seqList_cons rZero wLc (seqList_pair rZero wRc wRt))))
    exact c.mono (by omega) (by rw [hsz9]; omega)
  let rcRows : Rows 10 := (∅ : Rows 10).insert rc rowRc
  let baseRows : Rows 10 := (∅ : Rows 10).insert hnd rowH
  let cellRows : Rows 10 := (∅ : Rows 10).insert lc rowLc
  let treeHeap : Rows 10 := cellRows.insert lf rowLf
  let owned : Rows 10 := (rcRows ∪ baseRows ∪ treeHeap).insert root rowRt
  have hDisOwnF : owned.Disjoint frame := by
    intro a ha hf
    have hfk : a ∈ frame.keys := Finmap.mem_keys.mpr hf
    have hak : a ∈ owned.keys := Finmap.mem_keys.mpr ha
    simp only [owned, rcRows, baseRows, treeHeap, cellRows, keys_insert_eq, Finmap.keys_union,
      Finset.mem_insert, Finset.mem_union, Finmap.keys_empty, Finset.notMem_empty, or_false] at hak
    rcases hak with rfl | (rfl | rfl) | rfl | rfl
    · exact hrtF hfk
    · exact hrcF hfk
    · exact hhndF hfk
    · exact hlfF hfk
    · exact hlcF hfk
  have hHeapEq : t.heap = owned ∪ frame := by
    apply Finmap.ext_lookup; intro a
    by_cases e1 : a = root
    · subst e1
      have hm : root ∈ owned := Finmap.mem_insert.mpr (.inl rfl)
      simp [t, owned, Finmap.lookup_union_left hm]
    · by_cases e2 : a = rc
      · subst e2
        have hmR : rc ∈ rcRows := Finmap.mem_insert.mpr (.inl rfl)
        have hmO : rc ∈ owned := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hmR)))))
        simp [t, sR, owned, rcRows, e1, Finmap.lookup_insert_of_ne, Finmap.lookup_union_left hmO,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hmR)), Finmap.lookup_union_left hmR]
      · by_cases e3 : a = lc
        · subst e3
          have hnR : lc ∉ rcRows := fun h => by rcases Finmap.mem_insert.mp h with h1 | h2; exact e2 h1; exact Finmap.notMem_empty h2
          have hnB : lc ∉ baseRows := fun h => by rcases Finmap.mem_insert.mp h with h1 | h2; exact hlcH h1; exact Finmap.notMem_empty h2
          have hmT : lc ∈ treeHeap := Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))
          have hmO : lc ∈ owned := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hmT)))
          have hnRB : lc ∉ rcRows ∪ baseRows := fun m => (Finmap.mem_union.mp m).elim hnR hnB
          simp [t, sR, sC, owned, treeHeap, cellRows, e1, e2, hlcL, Finmap.lookup_insert_of_ne,
            Finmap.lookup_union_left hmO, Finmap.lookup_union_right hnRB]
        · by_cases e4 : a = lf
          · subst e4
            have hnR : lf ∉ rcRows := fun h => by rcases Finmap.mem_insert.mp h with h1 | h2; exact e2 h1; exact Finmap.notMem_empty h2
            have hnB : lf ∉ baseRows := fun h => by rcases Finmap.mem_insert.mp h with h1 | h2; exact hlfH h1; exact Finmap.notMem_empty h2
            have hmT : lf ∈ treeHeap := Finmap.mem_insert.mpr (.inl rfl)
            have hmO : lf ∈ owned := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hmT)))
            have hnRB : lf ∉ rcRows ∪ baseRows := fun m => (Finmap.mem_union.mp m).elim hnR hnB
            simp [t, sR, sC, sL, owned, treeHeap, e1, e2, e3, Finmap.lookup_insert_of_ne,
              Finmap.lookup_union_left hmO, Finmap.lookup_union_right hnRB]
          · by_cases e5 : a = hnd
            · subst e5
              have hnR : hnd ∉ rcRows := fun h => by rcases Finmap.mem_insert.mp h with h1 | h2; exact e2 h1; exact Finmap.notMem_empty h2
              have hmB : hnd ∈ baseRows := Finmap.mem_insert.mpr (.inl rfl)
              have hmO : hnd ∈ owned := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hmB)))))
              simp [t, sR, sC, sL, sH, owned, baseRows, e1, e2, e3, e4, Finmap.lookup_insert_of_ne,
                Finmap.lookup_union_left hmO, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hmB)),
                Finmap.lookup_union_right hnR]
            · have hnO : a ∉ owned := by
                intro hm; rw [← Finmap.mem_keys] at hm
                simp [owned, rcRows, baseRows, treeHeap, cellRows, keys_insert_eq, Finmap.keys_union,
                  e1, e2, e3, e4, e5] at hm
              simp [t, sR, sC, sL, sH, s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put, hheap,
                e1, e2, e3, e4, e5, Finmap.lookup_insert_of_ne, Finmap.lookup_union_right hnO]
  let tr : TNode M := .leaf [(hnd, p)]
  have htrValid : tr.Valid M := ⟨by simp [singleton_upperChain], List.nodup_singleton hnd⟩
  have htrHandle : tr.handleOf p = hnd :=
    (htrValid.handleOf_eq
      (by dsimp only [tr]; rw [TNode.pts_leaf]; exact mem_vertexFinset.mpr (mem_upperChain.mp (by simp [singleton_upperChain])))
      (by simp [tr, TNode.elems])).symm
  have htrCredit : tr.totalCredit (fun _ => true) = 6 := by
    have hlc := TNode.leaf_credit_value (M := M) (fun _ => true) (xs := [(hnd, p)]) htrValid
    simp [tr, TNode.totalCredit, TNode.internalCredit, hlc]
  let phi : ℕ := unitWeight M * 6
  have hPhiEq : phi = tr.mergerPhi + unitWeight M * (tr.totalCredit (fun _ => true)).toNat := by
    simp [phi, tr, TNode.mergerPhi, htrCredit]
  have hDisTB : treeHeap.Disjoint baseRows := by
    intro a ha hb
    have h1 : a = lf ∨ a = lc := by
      rcases Finmap.mem_insert.mp ha with rfl | h'
      · exact .inl rfl
      · rcases Finmap.mem_insert.mp h' with rfl | h''
        · exact .inr rfl
        · exact (Finmap.notMem_empty h'').elim
    have h2 : a = hnd := by
      rcases Finmap.mem_insert.mp hb with rfl | h'
      · rfl
      · exact (Finmap.notMem_empty h').elim
    rcases h1 with rfl | rfl
    · exact hlfH h2
    · exact hlcH h2
  have hDisTR : treeHeap.Disjoint rcRows := by
    intro a ha hb
    have h1 : a = lf ∨ a = lc := by
      rcases Finmap.mem_insert.mp ha with rfl | h'
      · exact .inl rfl
      · rcases Finmap.mem_insert.mp h' with rfl | h''
        · exact .inr rfl
        · exact (Finmap.notMem_empty h'').elim
    have h2 : a = rc := by
      rcases Finmap.mem_insert.mp hb with rfl | h'
      · rfl
      · exact (Finmap.notMem_empty h').elim
    rcases h1 with rfl | rfl
    · exact hrcL h2.symm
    · exact hrcC h2.symm
  have hDisBR : baseRows.Disjoint rcRows := by
    intro a ha hb
    have h1 : a = hnd := by
      rcases Finmap.mem_insert.mp ha with rfl | h'
      · rfl
      · exact (Finmap.notMem_empty h').elim
    have h2 : a = rc := by
      rcases Finmap.mem_insert.mp hb with rfl | h'
      · rfl
      · exact (Finmap.notMem_empty h').elim
    exact hrcH (h2.symm.trans h1)
  have hRootNotIn : root ∉ (rcRows ∪ baseRows ∪ treeHeap) := by
    intro hm; rw [← Finmap.mem_keys] at hm
    simp [rcRows, baseRows, treeHeap, cellRows, keys_insert_eq, Finmap.keys_union, hrtR, hrtH, hrtL, hrtC] at hm
  have hBlock : BlockRep M d root (fun _ => hnd) {p} {p} 1 phi owned := ⟨{
    form := .leaf
    tree := tr
    live := fun _ => true
    treeRoot := lf
    headOpt := some lc
    topIn := fun _ => none
    leafMap := fun b => ([(lc, (hnd, p))].find? (fun ce => ce.2.1 == b)).map (fun ce => (lf, ce.1))
    treeHeap := treeHeap
    bs := [(hnd, p)]
    blHead := hnd
    blTail := hnd
    baseRows := baseRows
    rcHead := some rc
    rcCells := [(rc, p)]
    rcRows := rcRows
    hH := rfl
    hGen := .singleton
    hValid := htrValid
    hClean := trivial
    hFits := trivial
    hRootLive := fun _ _ => rfl
    hLivePts := by simp [tr, TNode.livePts, TNode.liveElems, TNode.elems]
    hBsLen := rfl
    hBsNe := List.cons_ne_nil (hnd, p) []
    hBlHead := rfl
    hBlTail := rfl
    hTreeSubBs := fun e he => by simpa [tr, TNode.elems] using he
    hBsLiveMatch := fun e he => by
      have : e = (hnd, p) := List.mem_singleton.mp he
      subst this; simp [tr, TNode.liveElems, TNode.elems]
    hHandleSpec := fun q hq => by
      obtain rfl := Finset.mem_singleton.mp hq
      simp [tr, TNode.liveElems, TNode.elems]
    hLiveInjPt := fun e1 h1 e2 h2 _ => by
      have h1' : e1 = (hnd, p) := by simpa [tr, TNode.liveElems, TNode.elems] using h1
      have h2' : e2 = (hnd, p) := by simpa [tr, TNode.liveElems, TNode.elems] using h2
      exact h1'.trans h2'.symm
    hBaseDisj := fun q hq hm => by
      obtain rfl := Finset.mem_singleton.mp hq
      exact hDisOwnF (d.base q) (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hExtLk))
    hBaseInj := hdir.2
    hTreeRep := TreeRep.leaf [(hnd, p)] [(lc, (hnd, p))] lf (fun _ => none) (some lc) cellRows
      rfl ⟨rfl, ∅, Finmap.notMem_empty, rfl, ⟨rfl, rfl⟩⟩
      (fun h => by rcases Finmap.mem_insert.mp h with h1 | h2; exact hlcL h1.symm; exact Finmap.notMem_empty h2)
      (fun _ h => (h rfl).elim)
    hRcMatch := by simp [singleton_upperChain]
    hRcDll := ⟨rfl, ∅, Finmap.notMem_empty, by simp [rcRows, rowRc, htrHandle], ⟨rfl, rfl⟩⟩
    hBaseTable := by
      refine ⟨List.nodup_singleton hnd, by simp [baseRows, keys_insert_eq], fun e he => ?_⟩
      obtain rfl := List.mem_singleton.mp he
      simp [baseRows, rowH, nextInList, singleton_upperChain, htrHandle]
    hDisTB := hDisTB
    hDisTR := hDisTR
    hDisBR := hDisBR
    hRootNotIn := hRootNotIn
    hOwnedEq := rfl
    hPhi := hPhiEq
  }⟩
  refine ⟨t, owned, root, hnd, phi, 51,
    hWhole.mono le_rfl (by unfold jdConst unitWeight; omega),
    hHeapEq, hDisOwnF, hRgRoot, hRgHnd, hBlock, ?_⟩
  unfold phi jdConst unitWeight; omega

/-! ### Zero-Allocation Stack-less Tree Destruction & `reclaim` -/

/-- Abstract tree view used by `freeTreeCode` during zero-allocation right-rotation destruction. -/
inductive RawTree (M : PhysMerger) where
  | nil
  | node (addr : ℕ) (isFork : Bool) (chainAddrs : List ℕ)
      (mData : Option (Directory × ℕ × Inputs × LocatorTable × ℕ × Rows 10))
      (left right : RawTree M)

namespace RawTree
variable {M : PhysMerger}

def size : RawTree M → ℕ
  | .nil => 0
  | .node _ _ _ _ l r => 1 + l.size + r.size

def rSpine : RawTree M → ℕ
  | .nil => 0
  | .node _ _ _ _ _ r => 1 + r.rSpine

theorem rSpine_le_size (rt : RawTree M) : rt.rSpine ≤ rt.size := by
  induction rt with
  | nil => exact le_rfl
  | node _ _ _ _ _ _ _ ihR => simp only [rSpine, size]; omega

def headWord : RawTree M → Word
  | .nil => .nil
  | .node a _ _ _ _ _ => .ptr a

/-- Heap representation of a `RawTree` (only inspects fields `0, 2, 3, 4, 5` of tree nodes,
plus the singly-linked spine along field `1` of each node's chain and any merger `ownM`). -/
inductive Rep (M : PhysMerger) : RawTree M → Rows 10 → Prop where
  | nil : Rep M .nil ∅
  | node {addr : ℕ} {isFork : Bool} {chainAddrs : List ℕ}
      {mData : Option (Directory × ℕ × Inputs × LocatorTable × ℕ × Rows 10)}
      {left right : RawTree M}
      {row : Fin 10 → Word} {chainRows mRows lRows rRows : Rows 10}
      (hTag : row 0 = .scalar (if isFork then 1 else 0) ∨ (isFork = true ∧ row 0 = .scalar 2))
      (hL : row 3 = left.headWord)
      (hR : row 4 = right.headWord)
      (hChKeys : chainRows.keys = chainAddrs.toFinset)
      (hChNd : chainAddrs.Nodup)
      (hChSp : Spine 1 chainRows (row 2) chainAddrs)
      (hM : match isFork, mData with
        | false, none => mRows = ∅
        | true, some (d, dir, I, loc, phiM, ownM) =>
            mRows = ownM ∧ row 5 = .ptr dir ∧ M.Rep d dir I loc phiM ownM
        | _, _ => False)
      (hRepL : Rep M left lRows) (hRepR : Rep M right rRows)
      (hDisLR : lRows.Disjoint rRows)
      (hDisML : mRows.Disjoint lRows) (hDisMR : mRows.Disjoint rRows)
      (hDisCL : chainRows.Disjoint lRows) (hDisCR : chainRows.Disjoint rRows)
      (hDisCM : chainRows.Disjoint mRows)
      (hNotIn : addr ∉ (chainRows ∪ mRows ∪ lRows ∪ rRows)) :
      Rep M (.node addr isFork chainAddrs mData left right)
        ((chainRows ∪ mRows ∪ lRows ∪ rRows).insert addr row)

theorem Rep.size_le_card {rt : RawTree M} {h : Rows 10} (hr : Rep M rt h) :
    rt.size ≤ h.keys.card := by
  induction hr with
  | nil => exact le_rfl
  | @node addr _ _ _ left right _ chainRows mRows lRows rRows _ _ _ _ _ _ _ _ _
      hDisLR hDisML hDisMR hDisCL hDisCR hDisCM hNotIn ihL ihR =>
    have d1 : (chainRows ∪ mRows ∪ lRows).Disjoint rRows :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisCR, hDisMR⟩, hDisLR⟩
    have d2 : (chainRows ∪ mRows).Disjoint lRows :=
      rows_disjoint_union_left.mpr ⟨hDisCL, hDisML⟩
    rw [keys_insert_card_of_notMem _ (fun m => hNotIn (Finmap.mem_keys.mp m)),
      rows_union_card d1, rows_union_card d2, rows_union_card hDisCM]
    simp only [size]; omega

/-- Any `TreeRep` immediately yields a `RawTree.Rep` with the EXACT same `treeHeap`. -/
theorem of_treeRep {f : Form} {t : TNode M} {rNode : ℕ} {above topIn leafMap headOpt th}
    (hv : t.Valid M)
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∃ rt : RawTree M, rt.headWord = .ptr rNode ∧ Rep M rt th := by
  induction hr with
  | leaf xs cells leafNode _ headOpt cellRows _ hDll hNotIn _ =>
    refine ⟨.node leafNode false (cells.map Prod.fst) none .nil .nil, rfl, ?_⟩
    have hEq : cellRows ∪ ∅ ∪ ∅ ∪ ∅ = cellRows := by ext i; simp
    have hnot : leafNode ∉ (cellRows ∪ ∅ ∪ ∅ ∪ ∅) := by rwa [hEq]
    have hrep := Rep.node (M := M) (addr := leafNode) (isFork := false)
      (chainAddrs := cells.map Prod.fst) (mData := none) (left := .nil) (right := .nil)
      (row := leafNodeRow xs.length headOpt) (chainRows := cellRows) (mRows := ∅) (lRows := ∅) (rRows := ∅)
      (.inl rfl) rfl rfl hDll.keys_eq.1 hDll.keys_eq.2
      (hDll.to_spine (fun _ _ _ => rfl)) rfl .nil .nil
      (fun _ h _ => (Finmap.notMem_empty h).elim)
      (fun _ h _ => (Finmap.notMem_empty h).elim)
      (fun _ h _ => (Finmap.notMem_empty h).elim)
      (fun _ _ h => (Finmap.notMem_empty h).elim)
      (fun _ _ h => (Finmap.notMem_empty h).elim)
      (fun _ _ h => (Finmap.notMem_empty h).elim) hnot
    simpa only [hEq] using hrep
  | fork isProper fl fr l r dir loc phiM ownM forkNode lNode rNode _ _ _ _ _ _ _ headOpt
      leftHeap rightHeap entryRows entries _ hDll _ _ _ hDisLR hDisML hDisMR
      hDisEL hDisER hDisEM hNotIn _ ihL ihR =>
    obtain ⟨hlv, hrv, _, _, hrepM⟩ := hv
    obtain ⟨rtL, hhdL, hrL⟩ := ihL hlv
    obtain ⟨rtR, hhdR, hrR⟩ := ihR hrv
    refine ⟨.node forkNode true (entries.map Prod.fst)
      (some (TNode.forkDir l r, dir, inputsAt false l.pts r.pts, loc, phiM, ownM)) rtL rtR, rfl, ?_⟩
    refine Rep.node
      (by cases isProper <;> simp [forkNodeRow, mkRow])
      (by simp [forkNodeRow, mkRow, hhdL])
      (by simp [forkNodeRow, mkRow, hhdR])
      hDll.keys_eq.1 hDll.keys_eq.2
      (hDll.to_spine (fun _ _ _ => rfl))
      ⟨rfl, rfl, hrepM⟩ hrL hrR hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn

end RawTree

/-- Stack-less zero-allocation tree destruction via right-rotation (input `cReg M 0 = rt.headWord`). -/
def freeTreeCode (M : PhysMerger) : Routine (Regs M) 10 :=
  let rCur := cReg M 0
  let rL := cReg M 1
  let rLr := cReg M 2
  let rNxt := cReg M 3
  let rCh := cReg M 4
  let rTag := cReg M 5
  let rZero := cReg M 6
  let rNil := cReg M 7
  let rTmp := cReg M 8
  let rDir := pubReg M 9
  seqList rNil [
    rClear rNil,
    rConst 0 rZero,
    repeatWhileNeq rCur rNil rNil (
      .seq rNil (rRead rCur 3 rL)
        (ifEq rL rNil
          (seqList rNil [
            rRead rCur 4 rNxt,
            rRead rCur 2 rCh,
            rRead rCur 0 rTag,
            rRead rCur 5 rDir,
            freeSpine 1 rCh rTmp rNil,
            ifEq rTag rZero (.skip (Regs M) 10) (M.reclaim.bank 24),
            rFree rCur,
            rCopy rNxt rCur
          ])
          (seqList rNil [
            rRead rL 4 rLr,
            rWrite rCur 3 rLr,
            rWrite rL 4 rCur,
            rCopy rL rCur
          ]))
    )
  ]

private theorem rotate_heap_eq
    {P Q lr r fr : Rows 10} {addr lAddr : ℕ} {row newRow lRow newLRow : Fin 10 → Word}
    (hneLA : lAddr ≠ addr)
    (hDisQP : Q.Disjoint P)
    (hNotInP : addr ∉ P)
    (hAddrNotF : addr ∉ fr) (hlAddrNotF : lAddr ∉ fr) :
    ((((Q ∪ ((P ∪ lr).insert lAddr lRow) ∪ r).insert addr row) ∪ fr).insert addr newRow).insert lAddr newLRow =
      ((P ∪ ((Q ∪ lr ∪ r).insert addr newRow)).insert lAddr newLRow) ∪ fr := by
  rw [rows_insert_union hAddrNotF, rows_insert_insert, rows_insert_union hlAddrNotF]
  congr 1
  apply Finmap.ext_lookup; intro x
  by_cases hL : x = lAddr
  · subst hL; simp
  · rw [Finmap.lookup_insert_of_ne _ hL, Finmap.lookup_insert_of_ne _ hL]
    by_cases hA : x = addr
    · subst hA
      rw [Finmap.lookup_insert, Finmap.lookup_union_right hNotInP, Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hA]
      have h1 : (Q ∪ ((P ∪ lr).insert lAddr lRow) ∪ r).lookup x = (Q ∪ (P ∪ lr) ∪ r).lookup x := by
        by_cases hQ : x ∈ Q
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hQ)),
            Finmap.lookup_union_left hQ,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hQ)),
            Finmap.lookup_union_left hQ]
        · by_cases hPL : x ∈ P ∪ lr
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inr hPL)))),
              Finmap.lookup_union_right hQ, Finmap.lookup_insert_of_ne _ hL,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hPL)),
              Finmap.lookup_union_right hQ]
          · have hn1 : x ∉ Q ∪ ((P ∪ lr).insert lAddr lRow) := fun m =>
              (Finmap.mem_union.mp m).elim hQ (fun m2 => (Finmap.mem_insert.mp m2).elim hL hPL)
            have hn2 : x ∉ Q ∪ (P ∪ lr) := fun m => (Finmap.mem_union.mp m).elim hQ hPL
            rw [Finmap.lookup_union_right hn1, Finmap.lookup_union_right hn2]
      have h2 : (P ∪ ((Q ∪ lr ∪ r).insert addr newRow)).lookup x = (P ∪ (Q ∪ lr ∪ r)).lookup x := by
        by_cases hP : x ∈ P
        · rw [Finmap.lookup_union_left hP, Finmap.lookup_union_left hP]
        · rw [Finmap.lookup_union_right hP, Finmap.lookup_union_right hP, Finmap.lookup_insert_of_ne _ hA]
      rw [h1, h2]
      have hPerm : Q ∪ (P ∪ lr) ∪ r = P ∪ (Q ∪ lr ∪ r) := by
        rw [← rows_union_assoc Q P lr, rows_union_comm hDisQP,
          rows_union_assoc P Q lr, rows_union_assoc P (Q ∪ lr) r]
      rw [hPerm]

theorem freeTree_runs (M : PhysMerger) {rt : RawTree M} {treeHeap frame : Rows 10}
    (hr : RawTree.Rep M rt treeHeap) {s : Store (Regs M) 10}
    (hheap : s.heap = treeHeap ∪ frame) (hdis : treeHeap.Disjoint frame)
    (hcur : s.reg (cReg M 0) = rt.headWord) :
    ∃ t work,
      (freeTreeCode M).Runs s t work s.size ∧
      t.heap = frame ∧
      work ≤ (2 * M.C + 70) * (1 + treeHeap.keys.card) := by
  let rCur := cReg M 0; let rL := cReg M 1; let rLr := cReg M 2
  let rNxt := cReg M 3; let rCh := cReg M 4; let rTag := cReg M 5
  let rZero := cReg M 6; let rNil := cReg M 7; let rTmp := cReg M 8
  let rDir := pubReg M 9
  let popBranch : Routine (Regs M) 10 := seqList rNil [
    rRead rCur 4 rNxt, rRead rCur 2 rCh, rRead rCur 0 rTag, rRead rCur 5 rDir,
    freeSpine 1 rCh rTmp rNil,
    ifEq rTag rZero (.skip (Regs M) 10) (M.reclaim.bank 24),
    rFree rCur, rCopy rNxt rCur]
  let rotBranch : Routine (Regs M) 10 := seqList rNil [rRead rL 4 rLr, rWrite rCur 3 rLr, rWrite rL 4 rCur, rCopy rL rCur]
  let body := Routine.seq rNil (rRead rCur 3 rL) (ifEq rL rNil popBranch rotBranch)
  let loop := repeatWhileNeq rCur rNil rNil body
  have hneC : ∀ (i j : Fin 24), i ≠ j → cReg M i ≠ cReg M j := fun _ _ h e => h (cReg_inj M e)
  -- Measure induction on `m = 2 * rt.size - rt.rSpine`
  have hloop : ∀ (m : ℕ) (rt : RawTree M) (th : Rows 10) (st : Store (Regs M) 10),
      2 * rt.size - rt.rSpine = m →
      RawTree.Rep M rt th →
      st.heap = th ∪ frame → th.Disjoint frame →
      st.reg rCur = rt.headWord → st.reg rZero = .scalar 0 → st.reg rNil = .nil →
      ∃ t work,
        loop.Runs st t work st.size ∧
        t.heap = frame ∧
        work ≤ (M.C + 35) * th.keys.card + 16 * (2 * rt.size - rt.rSpine) + 1 := by
    intro m
    induction m with
    | zero =>
      intro rt th st hm hr hh hd hc _ hn
      cases rt with
      | nil =>
        cases hr
        have hh' : st.heap = frame := by rw [hh]; ext i; simp
        exact ⟨st, 1, whileNeq_done (hc.trans hn.symm), hh', by omega⟩
      | node _ _ _ _ l r =>
        have h1 := l.rSpine_le_size; have h2 := r.rSpine_le_size
        simp only [RawTree.size, RawTree.rSpine] at hm; omega
    | succ m ih =>
      intro rt th st hm hr hh hd hc hz hn
      cases hr with
      | nil => simp [RawTree.size, RawTree.rSpine] at hm
      | @node addr isFork chAddrs mData left right row chRows mRows lRows rRows
          hTag hL hR hChKeys hChNd hChSp hM hRepL hRepR hDisLR hDisML hDisMR hDisCL hDisCR hDisCM hNotIn =>
        have hneCurNil : st.reg rCur ≠ st.reg rNil := by rw [hc, hn]; simp [RawTree.headWord]
        have haTh : addr ∈ ((chRows ∪ mRows ∪ lRows ∪ rRows).insert addr row) := Finmap.mem_insert.mpr (.inl rfl)
        have haF : addr ∉ frame := fun m => hd addr haTh m
        have hlkCur : st.heap.lookup addr = some row := by
          rw [hh, Finmap.lookup_union_left haTh, Finmap.lookup_insert]
        -- Step 1: read L := cur[3]
        have r1 := rRead_runs st rCur 3 rL hc hlkCur
        let st1 := st.put rL left.headWord
        have hst1Eq : st.put rL (row 3) = st1 := by simp [st1, hL]
        rw [hst1Eq] at r1
        cases hRepL with
        | nil =>
          -- POP branch: L == nil
          have hLnil : st1.reg rL = st1.reg rNil := by
            simp only [st1, Store.put, RawTree.headWord, Function.update_self,
              Function.update_of_ne (hneC 7 1 (by decide)), rL, rNil]
            exact hn.symm
          have hcur1 : st1.reg rCur = .ptr addr := by
            simp only [st1, Store.put, Function.update_of_ne (hneC 0 1 (by decide)), rCur, rL]; exact hc
          have p1 := rRead_runs st1 rCur 4 rNxt hcur1 hlkCur
          let st2 := st1.put rNxt right.headWord
          have hp1eq : st1.put rNxt (row 4) = st2 := by simp [st2, hR]
          rw [hp1eq] at p1
          have hcur2 : st2.reg rCur = .ptr addr := by
            simp only [st2, Store.put, Function.update_of_ne (hneC 0 3 (by decide)), rCur, rNxt]; exact hcur1
          have p2 := rRead_runs st2 rCur 2 rCh hcur2 hlkCur
          let st3 := st2.put rCh (row 2)
          have hcur3 : st3.reg rCur = .ptr addr := by
            simp only [st3, Store.put, Function.update_of_ne (hneC 0 4 (by decide)), rCur, rCh]; exact hcur2
          have p3 := rRead_runs st3 rCur 0 rTag hcur3 hlkCur
          let st4 := st3.put rTag (row 0)
          have hcur4 : st4.reg rCur = .ptr addr := by
            simp only [st4, Store.put, Function.update_of_ne (hneC 0 5 (by decide)), rCur, rTag]; exact hcur3
          have p4 := rRead_runs st4 rCur 5 rDir hcur4 hlkCur
          let st5 := st4.put rDir (row 5)
          -- Free chRows via freeSpine 1
          let restAfterCh := ((mRows ∪ rRows).insert addr row) ∪ frame
          have hdChRest : chRows.Disjoint restAfterCh := by
            have hd1 : chRows.Disjoint (mRows ∪ rRows) := rows_disjoint_union_right.mpr ⟨hDisCM, hDisCR⟩
            have haNotCh : addr ∉ chRows := fun hm => hNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm))))))
            have hd2 : chRows.Disjoint ((mRows ∪ rRows).insert addr row) :=
              rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm hd1) haNotCh)
            have hd3 : chRows.Disjoint frame := fun i hi hf =>
              hd i (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hi)))))))) hf
            exact rows_disjoint_union_right.mpr ⟨hd2, hd3⟩
          have hh5 : st5.heap = chRows ∪ restAfterCh := by
            change st.heap = _
            rw [hh]
            have hsimp : chRows ∪ mRows ∪ ∅ ∪ rRows = chRows ∪ (mRows ∪ rRows) := by
              have h0 : (∅ : Rows 10) ∪ rRows = rRows := by
                apply Finmap.ext_lookup; intro i; exact Finmap.lookup_union_right Finmap.notMem_empty
              rw [rows_union_assoc, h0, rows_union_assoc]
            rw [hsimp]
            have haNotCh : addr ∉ chRows := fun hm => hNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm))))))
            rw [rows_union_comm (rows_disjoint_union_right.mpr ⟨hDisCM, hDisCR⟩),
              rows_insert_union haNotCh,
              rows_union_comm (rows_disjoint_insert_left (rows_disjoint_comm (rows_disjoint_union_right.mpr ⟨hDisCM, hDisCR⟩)) haNotCh),
              rows_union_assoc]
          have hch5 : st5.reg rCh = row 2 := by
            simp only [st5, st4, st3, Store.put, Function.update_of_ne (pubReg_ne_cReg M 9 4).symm,
              Function.update_of_ne (hneC 4 5 (by decide)), Function.update_self, rCh, rTag, rDir]
          obtain ⟨st6, p5, hh6, _, hnil6, hreg6⟩ :=
            freeSpine_runs 1 rCh rTmp rNil (hneC 4 8 (by decide)) (hneC 4 7 (by decide)) (hneC 8 7 (by decide))
              hh5 hdChRest hChKeys hChNd (hch5.symm ▸ hChSp)
          have hsz5 : st5.size = st.size := rfl
          have hsz6 : st6.size ≤ st.size := by rw [← hsz5]; exact p5.output_size
          -- Reclaim merger if isFork = true
          have htag6 : st6.reg rTag = row 0 := by
            rw [hreg6 rTag (hneC 5 4 (by decide)) (hneC 5 8 (by decide)) (hneC 5 7 (by decide))]
            simp only [st5, st4, Store.put, Function.update_of_ne (pubReg_ne_cReg M 9 5).symm,
              Function.update_self, rTag, rDir]
          have hzero6 : st6.reg rZero = .scalar 0 := by
            rw [hreg6 rZero (hneC 6 4 (by decide)) (hneC 6 8 (by decide)) (hneC 6 7 (by decide))]
            simp only [st5, st4, st3, st2, st1, Store.put,
              Function.update_of_ne (pubReg_ne_cReg M 9 6).symm,
              Function.update_of_ne (hneC 6 5 (by decide)), Function.update_of_ne (hneC 6 4 (by decide)),
              Function.update_of_ne (hneC 6 3 (by decide)), Function.update_of_ne (hneC 6 1 (by decide)),
              rZero, rTag, rCh, rNxt, rL, rDir]
            exact hz
          have hcur6 : st6.reg rCur = .ptr addr := by
            rw [hreg6 rCur (hneC 0 4 (by decide)) (hneC 0 8 (by decide)) (hneC 0 7 (by decide))]
            simp only [st5, Store.put, Function.update_of_ne (pubReg_ne_cReg M 9 0).symm, rCur, rDir]
            exact hcur4
          have hnxt6 : st6.reg rNxt = right.headWord := by
            rw [hreg6 rNxt (hneC 3 4 (by decide)) (hneC 3 8 (by decide)) (hneC 3 7 (by decide))]
            simp only [st5, st4, st3, st2, Store.put,
              Function.update_of_ne (pubReg_ne_cReg M 9 3).symm,
              Function.update_of_ne (hneC 3 5 (by decide)), Function.update_of_ne (hneC 3 4 (by decide)),
              Function.update_self, rNxt, rTag, rCh, rDir]
          have hdir6 : st6.reg rDir = row 5 := by
            rw [hreg6 rDir (pubReg_ne_cReg M 9 4) (pubReg_ne_cReg M 9 8) (pubReg_ne_cReg M 9 7)]
            simp [st5, Store.put]
          let afterM := (rRows.insert addr row) ∪ frame
          have haNotM : addr ∉ mRows := fun hm => hNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hm))))))
          have hdMAfter : mRows.Disjoint afterM := by
            have hd1 : mRows.Disjoint (rRows.insert addr row) :=
              rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm hDisMR) haNotM)
            have hd2 : mRows.Disjoint frame := fun i hi hf =>
              hd i (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hi)))))))) hf
            exact rows_disjoint_union_right.mpr ⟨hd1, hd2⟩
          have hh6Split : st6.heap = mRows ∪ afterM := by
            rw [hh6]
            change ((mRows ∪ rRows).insert addr row) ∪ frame = mRows ∪ ((rRows.insert addr row) ∪ frame)
            rw [rows_union_comm hDisMR, rows_insert_union haNotM,
              rows_union_comm (rows_disjoint_insert_left (rows_disjoint_comm hDisMR) haNotM), rows_union_assoc]
          have hReclaimM : ∃ st7 workM,
              (ifEq rTag rZero (.skip (Regs M) 10) (M.reclaim.bank 24)).Runs st6 st7 workM st6.size ∧
              st7.heap = afterM ∧
              workM ≤ M.C * (1 + mRows.keys.card) + 1 ∧
              st7.reg rCur = .ptr addr ∧ st7.reg rNxt = right.headWord ∧
              st7.reg rZero = .scalar 0 ∧ st7.reg rNil = .nil := by
            cases isFork with
            | false =>
              cases mData with
              | some _ => exact hM.elim
              | none =>
                have htag0 : st6.reg rTag = st6.reg rZero := by
                  rcases hTag with ht | ⟨hf, _⟩
                  · rw [htag6, hzero6, ht]; simp
                  · cases hf
                have hEq6 : st6.heap = afterM := by rw [hh6Split, hM]; ext i; simp
                exact ⟨st6, 1, (ifEq_true htag0 (Routine.skip_runs st6)).mono le_rfl (by simp),
                  hEq6, by omega, hcur6, hnxt6, hzero6, hnil6⟩
            | true =>
              cases mData with
              | none => exact hM.elim
              | some d5 =>
                rcases d5 with ⟨dm, dirm, Im, locm, phim, ownm⟩
                obtain ⟨rfl, hrow5, hrepm⟩ := hM
                have htagNe : st6.reg rTag ≠ st6.reg rZero := by
                  rw [htag6, hzero6]
                  rcases hTag with ht | ⟨_, ht⟩ <;> rw [ht] <;> simp
                have hdirB : st6.base.reg ⟨9, by have := M.hregs; omega⟩ = .ptr dirm := by
                  change st6.reg (pubReg M 9) = .ptr dirm; rw [hdir6, hrow5]
                obtain ⟨tb, wm, hrunM, htbHeap, hwm⟩ :=
                  M.reclaim_runs dm dirm Im locm phim st6.base mRows afterM hrepm hh6Split hdMAfter hdirB
                have hbank := Routine.bank_runs M.reclaim st6.extra hrunM
                rw [Store.extend_base] at hbank
                let st7 := tb.extend st6.extra
                have hextra : ∀ i : Fin 24, st7.reg (cReg M i) = st6.reg (cReg M i) := fun i => by
                  simp [st7, cReg, Store.extend, Store.extra]
                exact ⟨st7, wm + 1, (ifEq_false htagNe hbank).mono le_rfl (by simp [Store.size, Store.base]),
                  htbHeap, by omega,
                  (hextra 0).trans hcur6, (hextra 3).trans hnxt6,
                  (hextra 6).trans hzero6, (hextra 7).trans hnil6⟩
          obtain ⟨st7, workM, p6, hh7, hwm, hcur7, hnxt7, hzero7, hnil7⟩ := hReclaimM
          have hsz7 : st7.size ≤ st6.size := p6.output_size
          -- Free addr (`rFree rCur`) and set `cur := nxt`
          have haSt7 : addr ∈ st7.heap := by rw [hh7]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))
          have p7 := rFree_runs st7 rCur hcur7 haSt7
          let st8 : Store (Regs M) 10 := ⟨st7.reg, st7.heap.erase addr⟩
          have p8 := rCopy_runs st8 rNxt rCur
          let st9 := st8.put rCur right.headWord
          have hp8eq : st8.put rCur (st8.reg rNxt) = st9 := by simp [st9, st8, hnxt7]
          rw [hp8eq] at p8
          have haNotR : addr ∉ rRows := fun hm => hNotIn (Finmap.mem_union.mpr (.inr hm))
          have hh9 : st9.heap = rRows ∪ frame := by
            change st7.heap.erase addr = rRows ∪ frame
            rw [hh7, rows_erase_union haF, rows_erase_insert_of_notMem haNotR]
          have hdRF : rRows.Disjoint frame := fun i hi hf =>
            hd i (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hi)))) hf
          have hcur9 : st9.reg rCur = right.headWord := by simp [st9, Store.put]
          have hzero9 : st9.reg rZero = .scalar 0 := by
            simp only [st9, st8, Store.put, Function.update_of_ne (hneC 6 0 (by decide)), rZero, rCur]; exact hzero7
          have hnil9 : st9.reg rNil = .nil := by
            simp only [st9, st8, Store.put, Function.update_of_ne (hneC 7 0 (by decide)), rNil, rCur]; exact hnil7
          have hmR : 2 * right.size - right.rSpine = m := by
            simp only [RawTree.size, RawTree.rSpine] at hm ⊢; omega
          obtain ⟨t, wRest, hRest, htHeap, hwRest⟩ := ih right rRows st9 hmR hRepR hh9 hdRF hcur9 hzero9 hnil9
          -- Combine body + loop step
          have hpop : popBranch.Runs st1 st9 (7 * chAddrs.length + workM + 17) st.size := by
            have c := seqList_cons rNil p1 (seqList_cons rNil p2 (seqList_cons rNil p3 (seqList_cons rNil p4
              (seqList_cons rNil p5 (seqList_cons rNil p6 (seqList_pair rNil p7 p8))))))
            have hsz8 : st8.size ≤ st7.size := keys_erase_card_le st7.heap addr
            exact c.mono (by omega) (by
              have hs1 : st1.size = st.size := rfl; have hs2 : st2.size = st.size := rfl
              have hs3 : st3.size = st.size := rfl; have hs4 : st4.size = st.size := rfl
              omega)
          have hbody : body.Runs st st9 (7 * chAddrs.length + workM + 20) st.size :=
            (Routine.seq_runs rNil r1 (ifEq_true hLnil hpop)).mono (by omega) (by
              have hs1 : st1.size = st.size := rfl; omega)
          have hsz9 : st9.size ≤ st.size := (keys_erase_card_le st7.heap addr).trans (hsz7.trans hsz6)
          have hfull := whileNeq_step (g := rNil) hneCurNil hbody hRest
          -- Card arithmetic
          have hcard : ((chRows ∪ mRows ∪ ∅ ∪ rRows).insert addr row).keys.card =
              1 + chAddrs.length + mRows.keys.card + rRows.keys.card := by
            have hsimp : chRows ∪ mRows ∪ ∅ ∪ rRows = chRows ∪ mRows ∪ rRows := by
              congr 1; ext i; simp
            have hd1 : (chRows ∪ mRows).Disjoint rRows := rows_disjoint_union_left.mpr ⟨hDisCR, hDisMR⟩
            rw [keys_insert_card_of_notMem _ (fun hm => hNotIn (Finmap.mem_keys.mp hm)),
              hsimp, rows_union_card hd1, rows_union_card hDisCM, hChKeys,
              List.toFinset_card_of_nodup hChNd]
            omega
          refine ⟨t, 7 * chAddrs.length + workM + 22 + wRest,
            hfull.mono (by omega) (by omega), htHeap, ?_⟩
          rw [hcard, hm, hmR] at *
          have hMc : 1 ≤ M.C := M.hC
          nlinarith
        | @node lAddr lFork lChAddrs lMData ll lr lRow lChRows lMRows llRows lrRows
            hlTag hlL hlR hlChKeys hlChNd hlChSp hlM hRepLL hRepLR
            hlDisLR hlDisML hlDisMR hlDisCL hlDisCR hlDisCM hlNotIn =>
          -- ROTATE branch: L = lAddr ≠ nil
          have hLne : st1.reg rL ≠ st1.reg rNil := by
            simp only [st1, Store.put, RawTree.headWord, Function.update_self,
              Function.update_of_ne (hneC 7 1 (by decide)), rL, rNil, hn]
            simp
          have hLptr1 : st1.reg rL = .ptr lAddr := by simp [st1, Store.put, RawTree.headWord]
          have hcur1 : st1.reg rCur = .ptr addr := by
            simp only [st1, Store.put, Function.update_of_ne (hneC 0 1 (by decide)), rCur, rL]; exact hc
          have hlInL : lAddr ∈ ((lChRows ∪ lMRows ∪ llRows ∪ lrRows).insert lAddr lRow) :=
            Finmap.mem_insert.mpr (.inl rfl)
          have hneLA : lAddr ≠ addr := fun e => hNotIn (e ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hlInL))))
          have hlNotCh : lAddr ∉ chRows := fun hm => hDisCL lAddr hm hlInL
          have hlNotM : lAddr ∉ mRows := fun hm => hDisML lAddr hm hlInL
          have hlkL1 : st1.heap.lookup lAddr = some lRow := by
            change st.heap.lookup lAddr = some lRow
            rw [hh, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hlInL)))))),
              Finmap.lookup_insert_of_ne _ hneLA,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hlInL)),
              Finmap.lookup_union_right (fun hm => (Finmap.mem_union.mp hm).elim hlNotCh hlNotM),
              Finmap.lookup_insert]
          -- Read lr := L[4], write cur[3] := lr, write L[4] := cur, cur := L
          have q1 := rRead_runs st1 rL 4 rLr hLptr1 hlkL1
          let st2 := st1.put rLr lr.headWord
          have hq1eq : st1.put rLr (lRow 4) = st2 := by simp [st2, hlR]
          rw [hq1eq] at q1
          have hcur2 : st2.reg rCur = .ptr addr := by
            simp only [st2, Store.put, Function.update_of_ne (hneC 0 2 (by decide)), rCur, rLr]; exact hcur1
          have hLptr2 : st2.reg rL = .ptr lAddr := by
            simp only [st2, Store.put, Function.update_of_ne (hneC 1 2 (by decide)), rL, rLr]; exact hLptr1
          have q2 := rWrite_runs st2 rCur 3 rLr hcur2 hlkCur
          let newRow := Function.update row 3 lr.headWord
          have hq2eq : Function.update row 3 (st2.reg rLr) = newRow := by simp [newRow, st2, Store.put]
          rw [hq2eq] at q2
          let st3 : Store (Regs M) 10 := ⟨st2.reg, st2.heap.insert addr newRow⟩
          have hlkL3 : st3.heap.lookup lAddr = some lRow := by
            change (st1.heap.insert addr newRow).lookup lAddr = some lRow
            rw [Finmap.lookup_insert_of_ne _ hneLA]; exact hlkL1
          have q3 := rWrite_runs st3 rL 4 rCur hLptr2 hlkL3
          let newLRow := Function.update lRow 4 (.ptr addr)
          have hq3eq : Function.update lRow 4 (st3.reg rCur) = newLRow := by simp [newLRow, st3, hcur2]
          rw [hq3eq] at q3
          let st4 : Store (Regs M) 10 := ⟨st3.reg, st3.heap.insert lAddr newLRow⟩
          have q4 := rCopy_runs st4 rL rCur
          let st5 := st4.put rCur (.ptr lAddr)
          have hq4eq : st4.put rCur (st4.reg rL) = st5 := by simp [st5, st4, st3, hLptr2]
          rw [hq4eq] at q4
          -- Reconstruct rotated RawTree
          let rtCur' : RawTree M := .node addr isFork chAddrs mData lr right
          let rt' : RawTree M := .node lAddr lFork lChAddrs lMData ll rtCur'
          let thCur' : Rows 10 := (chRows ∪ mRows ∪ lrRows ∪ rRows).insert addr newRow
          let th' : Rows 10 := (lChRows ∪ lMRows ∪ llRows ∪ thCur').insert lAddr newLRow
          have hlrSubL : ∀ i, i ∈ lrRows → i ∈ ((lChRows ∪ lMRows ∪ llRows ∪ lrRows).insert lAddr lRow) := fun i hi =>
            Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hi)))
          have hDisLR' : lrRows.Disjoint rRows := fun i hi hr_ => hDisLR i (hlrSubL i hi) hr_
          have hDisML' : mRows.Disjoint lrRows := fun i hm hi => hDisML i hm (hlrSubL i hi)
          have hDisCL' : chRows.Disjoint lrRows := fun i hc hi => hDisCL i hc (hlrSubL i hi)
          have hNotIn' : addr ∉ (chRows ∪ mRows ∪ lrRows ∪ rRows) := fun hm => by
            rcases Finmap.mem_union.mp hm with h1 | h4
            · rcases Finmap.mem_union.mp h1 with h2 | h3
              · exact hNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2))))
              · exact hNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (hlrSubL _ h3)))))
            · exact hNotIn (Finmap.mem_union.mpr (.inr h4))
          have hRepCur' : RawTree.Rep M rtCur' thCur' :=
            RawTree.Rep.node
              (by simpa [newRow] using hTag)
              (by simp [newRow])
              (by simpa [newRow] using hR)
              hChKeys hChNd (by simpa [newRow] using hChSp)
              (by cases isFork <;> cases mData
                  · exact hM
                  · exact hM
                  · exact hM
                  · simpa [newRow] using hM)
              hRepLR hRepR hDisLR' hDisML' hDisMR hDisCL' hDisCR hDisCM hNotIn'
          have hSubL_other : ∀ x, x ∈ (lChRows ∪ lMRows ∪ llRows) →
              x ∈ ((lChRows ∪ lMRows ∪ llRows ∪ lrRows).insert lAddr lRow) ∧ x ∉ lrRows ∧ x ≠ lAddr := by
            intro x hx
            refine ⟨Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl hx))), ?_, fun e => hlNotIn (e ▸ Finmap.mem_union.mpr (.inl hx))⟩
            intro hlr
            rcases Finmap.mem_union.mp hx with h1 | h3
            · rcases Finmap.mem_union.mp h1 with h2 | h2
              · exact hlDisCR x h2 hlr
              · exact hlDisMR x h2 hlr
            · exact hlDisLR x h3 hlr
          have hDisSubTh' : ∀ S : Rows 10, (∀ x ∈ S, x ∈ lChRows ∪ lMRows ∪ llRows) → S.Disjoint thCur' := by
            intro S hS x hxS hxC
            obtain ⟨hxL, hxNotLR, _⟩ := hSubL_other x (hS x hxS)
            rcases Finmap.mem_insert.mp hxC with rfl | hxU
            · exact hNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hxL))))
            · rcases Finmap.mem_union.mp hxU with h1 | h4
              · rcases Finmap.mem_union.mp h1 with h2 | h3
                · rcases Finmap.mem_union.mp h2 with h5 | h6
                  · exact hDisCL x h5 hxL
                  · exact hDisML x h6 hxL
                · exact hxNotLR h3
              · exact hDisLR x hxL h4
          have hRep' : RawTree.Rep M rt' th' :=
            RawTree.Rep.node
              (by simpa [newLRow] using hlTag)
              (by simpa [newLRow] using hlL)
              (by simp [newLRow, rtCur', RawTree.headWord])
              hlChKeys hlChNd (by simpa [newLRow] using hlChSp)
              (by cases lFork <;> cases lMData
                  · exact hlM
                  · exact hlM
                  · exact hlM
                  · simpa [newLRow] using hlM)
              hRepLL hRepCur'
              (hDisSubTh' llRows (fun _ h => Finmap.mem_union.mpr (.inr h)))
              hlDisML (hDisSubTh' lMRows (fun _ h => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h)))))
              hlDisCL (hDisSubTh' lChRows (fun _ h => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h)))))
              hlDisCM (fun hm => by
                rcases Finmap.mem_union.mp hm with h1 | h2
                · exact hlNotIn (Finmap.mem_union.mpr (.inl h1))
                · rcases Finmap.mem_insert.mp h2 with rfl | h3
                  · exact hneLA rfl
                  · rcases Finmap.mem_union.mp h3 with h4 | h7
                    · rcases Finmap.mem_union.mp h4 with h5 | h6
                      · rcases Finmap.mem_union.mp h5 with h8 | h9
                        · exact hlNotCh h8
                        · exact hlNotM h9
                      · exact hlNotIn (Finmap.mem_union.mpr (.inr h6))
                    · exact hDisLR lAddr hlInL h7)
          have hKeysEq : th'.keys = ((chRows ∪ mRows ∪ ((lChRows ∪ lMRows ∪ llRows ∪ lrRows).insert lAddr lRow) ∪ rRows).insert addr row).keys := by
            simp only [th', thCur', keys_insert_eq, Finmap.keys_union]
            ext x
            simp only [Finset.mem_insert, Finset.mem_union]
            exact Iff.of_eq (by ac_rfl)
          have hDis' : th'.Disjoint frame := by
            rw [rows_disjoint_iff_keys, hKeysEq, ← rows_disjoint_iff_keys]; exact hd
          have hh5 : st5.heap = th' ∪ frame := by
            change (st.heap.insert addr newRow).insert lAddr newLRow = th' ∪ frame
            rw [hh]
            have hDisQP : (chRows ∪ mRows).Disjoint (lChRows ∪ lMRows ∪ llRows) := by
              intro x hxQ hxP
              have hxL := (hSubL_other x hxP).1
              rcases Finmap.mem_union.mp hxQ with hC | hM_
              · exact hDisCL x hC hxL
              · exact hDisML x hM_ hxL
            have hAddrNotP : addr ∉ (lChRows ∪ lMRows ∪ llRows) := fun h =>
              hNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (hSubL_other addr h).1))))
            have hlAddrNotF : lAddr ∉ frame := fun m =>
              hd lAddr (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hlInL)))))) m
            exact rotate_heap_eq hneLA hDisQP hAddrNotP haF hlAddrNotF
          have hcur5 : st5.reg rCur = rt'.headWord := by simp [st5, Store.put, rt', RawTree.headWord]
          have hzero5 : st5.reg rZero = .scalar 0 := by
            simp only [st5, st4, st3, st2, st1, Store.put,
              Function.update_of_ne (hneC 6 0 (by decide)),
              Function.update_of_ne (hneC 6 2 (by decide)),
              Function.update_of_ne (hneC 6 1 (by decide)), rZero, rCur, rLr, rL]
            exact hz
          have hnil5 : st5.reg rNil = .nil := by
            simp only [st5, st4, st3, st2, st1, Store.put,
              Function.update_of_ne (hneC 7 0 (by decide)),
              Function.update_of_ne (hneC 7 2 (by decide)),
              Function.update_of_ne (hneC 7 1 (by decide)), rNil, rCur, rLr, rL]
            exact hn
          have hm' : 2 * rt'.size - rt'.rSpine = m := by
            simp only [rt', rtCur', RawTree.size, RawTree.rSpine] at hm ⊢; omega
          obtain ⟨t, wRest, hRest, htHeap, hwRest⟩ := ih rt' th' st5 hm' hRep' hh5 hDis' hcur5 hzero5 hnil5
          have hsz2 : st2.size = st.size := rfl
          have hsz3 : st3.size = st.size := keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkCur)
          have hsz4 : st4.size = st.size := (keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkL3)).trans hsz3
          have hsz5 : st5.size = st.size := hsz4
          have hrot : rotBranch.Runs st1 st5 7 st.size := by
            have c := seqList_cons rNil q1 (seqList_cons rNil q2 (seqList_pair rNil q3 q4))
            exact c.mono (by omega) (by have hs1 : st1.size = st.size := rfl; omega)
          have hbody : body.Runs st st5 10 st.size :=
            (Routine.seq_runs rNil r1 (ifEq_false hLne hrot)).mono (by omega) (by
              have hs1 : st1.size = st.size := rfl; omega)
          have hfull := whileNeq_step (g := rNil) hneCurNil hbody hRest
          refine ⟨t, 12 + wRest, hfull.mono (by omega) (by rw [hsz5]; simp), htHeap, ?_⟩
          have hCardEq : th'.keys.card = ((chRows ∪ mRows ∪ ((lChRows ∪ lMRows ∪ llRows ∪ lrRows).insert lAddr lRow) ∪ rRows).insert addr row).keys.card :=
            congrArg Finset.card hKeysEq
          rw [hCardEq, hm'] at hwRest
          rw [hm]; omega
  -- Prefix: clear rNil, const 0 rZero, then loop
  have p1 := rClear_runs s rNil
  let s1 := s.put rNil .nil
  have p2 := rConst_runs s1 0 rZero
  let s2 := s1.put rZero (.scalar 0)
  have hcur2 : s2.reg rCur = rt.headWord := by
    simp only [s2, s1, Store.put, Function.update_of_ne (hneC 0 6 (by decide)),
      Function.update_of_ne (hneC 0 7 (by decide)), rCur, rZero, rNil]
    exact hcur
  have hzero2 : s2.reg rZero = .scalar 0 := by simp [s2, Store.put]
  have hnil2 : s2.reg rNil = .nil := by
    simp only [s2, s1, Store.put, Function.update_of_ne (hneC 7 6 (by decide)), Function.update_self, rZero, rNil]
  obtain ⟨t, wLoop, hLoop, htHeap, hwLoop⟩ :=
    hloop (2 * rt.size - rt.rSpine) rt treeHeap s2 rfl hr hheap hdis hcur2 hzero2 hnil2
  have hfull : (freeTreeCode M).Runs s t (1 + 1 + (1 + 1 + wLoop)) (max s.size (max s1.size s2.size)) :=
    seqList_cons rNil p1 (seqList_pair rNil p2 hLoop)
  have hszle : rt.size ≤ treeHeap.keys.card := hr.size_le_card
  have hmeas : 2 * rt.size - rt.rSpine ≤ 2 * treeHeap.keys.card := by omega
  refine ⟨t, 4 + wLoop, hfull.mono (by omega) (by simp [s2, s1, Store.size, Store.put]), htHeap, ?_⟩
  nlinarith

/-- Full block reclamation (`reg 9 = ptr root`): frees header, rootChain, baseTable,
and the entire Join–Delete tree (including all mergers via `M.reclaim`) with ZERO
allocations (`peak = s.size`) and linear time `≤ jdConst M * (1 + owned.keys.card)`. -/
def reclaimCode (M : PhysMerger) : Routine (Regs M) 10 :=
  let rRoot := pubReg M 9
  let rTree := cReg M 0
  let rRc := cReg M 9
  let rBl := cReg M 10
  let rTmp := cReg M 8
  let rNil := cReg M 7
  seqList rNil [
    rRead rRoot 0 rRc,
    rRead rRoot 1 rTree,
    rRead rRoot 2 rBl,
    rFree rRoot,
    freeSpine 1 rRc rTmp rNil,
    freeSpine 9 rBl rTmp rNil,
    freeTreeCode M
  ]

theorem reclaim_runs (M : PhysMerger) {d root handle H S weight phi owned frame}
    (hr : BlockRep M d root handle H S weight phi owned)
    {s : Store (Regs M) 10}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hr9 : s.reg (pubReg M 9) = .ptr root) :
    ∃ t work,
      (reclaimCode M).Runs s t work s.size ∧
      t.heap = frame ∧
      work ≤ jdConst M * (1 + owned.keys.card) := by
  obtain ⟨st⟩ := hr
  let rRoot := pubReg M 9
  let rTree := cReg M 0; let rRc := cReg M 9; let rBl := cReg M 10
  let rTmp := cReg M 8; let rNil := cReg M 7
  have hneC : ∀ (i j : Fin 24), i ≠ j → cReg M i ≠ cReg M j := fun _ _ h e => h (cReg_inj M e)
  have hRootMem : root ∈ owned := by rw [st.hOwnedEq]; exact Finmap.mem_insert.mpr (.inl rfl)
  have hRootNotF : root ∉ frame := fun m => hdis root hRootMem m
  have hRootLk : s.heap.lookup root = some (headerRow st.rcHead st.treeRoot st.blHead st.blTail) := by
    rw [hheap, Finmap.lookup_union_left hRootMem]
    conv_lhs => rw [st.hOwnedEq]
    rw [Finmap.lookup_insert]
  have p1 := rRead_runs s rRoot 0 rRc hr9 hRootLk
  let s1 := s.put rRc (optPtr st.rcHead)
  have hrt1 : s1.reg rRoot = .ptr root := by
    simp only [s1, Store.put, Function.update_of_ne (pubReg_ne_cReg M 9 9), rRoot, rRc]; exact hr9
  have p2 := rRead_runs s1 rRoot 1 rTree hrt1 hRootLk
  let s2 := s1.put rTree (.ptr st.treeRoot)
  have hrt2 : s2.reg rRoot = .ptr root := by
    simp only [s2, Store.put, Function.update_of_ne (pubReg_ne_cReg M 9 0), rRoot, rTree]; exact hrt1
  have p3 := rRead_runs s2 rRoot 2 rBl hrt2 hRootLk
  let s3 := s2.put rBl (.ptr st.blHead)
  have hrt3 : s3.reg rRoot = .ptr root := by
    simp only [s3, Store.put, Function.update_of_ne (pubReg_ne_cReg M 9 10), rRoot, rBl]; exact hrt2
  have hRootIn3 : root ∈ s3.heap := by
    change root ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl hRootMem)
  have p4 := rFree_runs s3 rRoot hrt3 hRootIn3
  let s4 : Store (Regs M) 10 := ⟨s3.reg, s3.heap.erase root⟩
  have hh4 : s4.heap = st.rcRows ∪ (st.baseRows ∪ st.treeHeap ∪ frame) := by
    change s.heap.erase root = _
    rw [hheap, rows_erase_union hRootNotF]
    conv_lhs => rw [st.hOwnedEq]
    rw [rows_erase_insert_of_notMem st.hRootNotIn, rows_union_assoc, rows_union_assoc]
    congr 1; rw [rows_union_assoc]
  have hdRc : st.rcRows.Disjoint (st.baseRows ∪ st.treeHeap ∪ frame) := by
    have hd1 : st.rcRows.Disjoint st.baseRows := rows_disjoint_comm st.hDisBR
    have hd2 : st.rcRows.Disjoint st.treeHeap := rows_disjoint_comm st.hDisTR
    have hd3 : st.rcRows.Disjoint frame := fun i hi hf =>
      hdis i (by rw [st.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hi)))))) hf
    exact rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hd1, hd2⟩, hd3⟩
  have hrc4 : s4.reg rRc = optPtr st.rcHead := by
    simp only [s4, s3, s2, s1, Store.put, Function.update_of_ne (hneC 9 10 (by decide)),
      Function.update_of_ne (hneC 9 0 (by decide)), Function.update_self, rRc, rTree, rBl]
  obtain ⟨s5, p5, hh5, _, _, hreg5⟩ :=
    freeSpine_runs 1 rRc rTmp rNil (hneC 9 8 (by decide)) (hneC 9 7 (by decide)) (hneC 8 7 (by decide))
      hh4 hdRc st.hRcDll.keys_eq.1 st.hRcDll.keys_eq.2
      (hrc4.symm ▸ st.hRcDll.to_spine (fun _ _ _ => rfl))
  have hh5' : s5.heap = st.baseRows ∪ (st.treeHeap ∪ frame) := by rw [hh5, rows_union_assoc]
  have hdBase : st.baseRows.Disjoint (st.treeHeap ∪ frame) := by
    have hd1 : st.baseRows.Disjoint st.treeHeap := rows_disjoint_comm st.hDisTB
    have hd2 : st.baseRows.Disjoint frame := fun i hi hf =>
      hdis i (by rw [st.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hi)))))) hf
    exact rows_disjoint_union_right.mpr ⟨hd1, hd2⟩
  have hbl5 : s5.reg rBl = optPtr (st.bs.head?.map Prod.fst) := by
    rw [hreg5 rBl (hneC 10 9 (by decide)) (hneC 10 8 (by decide)) (hneC 10 7 (by decide))]
    have hhd : st.bs.head?.map Prod.fst = some st.blHead := by
      cases hbs : st.bs with
      | nil => exact (st.hBsNe hbs).elim
      | cons e es =>
        have : e.1 = st.blHead := by simpa [hbs] using st.hBlHead
        simp [this]
    rw [hhd]; simp [s4, s3, Store.put, optPtr]
  obtain ⟨s6, p6, hh6, _, _, hreg6⟩ :=
    freeSpine_runs 9 rBl rTmp rNil (hneC 10 8 (by decide)) (hneC 10 7 (by decide)) (hneC 8 7 (by decide))
      hh5' hdBase st.hBaseTable.2.1 st.hBaseTable.1 (hbl5.symm ▸ st.hBaseTable.to_spine)
  have hdTree : st.treeHeap.Disjoint frame := fun i hi hf =>
    hdis i (by rw [st.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hi)))) hf
  have htree6 : s6.reg rTree = .ptr st.treeRoot := by
    rw [hreg6 rTree (hneC 0 10 (by decide)) (hneC 0 8 (by decide)) (hneC 0 7 (by decide)),
      hreg5 rTree (hneC 0 9 (by decide)) (hneC 0 8 (by decide)) (hneC 0 7 (by decide))]
    simp only [s4, s3, s2, Store.put, Function.update_of_ne (hneC 0 10 (by decide)),
      Function.update_self, rTree, rBl]
  obtain ⟨rt, hrtHead, hrtRep⟩ := RawTree.of_treeRep st.hValid st.hTreeRep
  obtain ⟨t, wTree, p7, htHeap, hwTree⟩ :=
    freeTree_runs M hrtRep hh6 hdTree (htree6.trans hrtHead.symm)
  have hsz4 : s4.size ≤ s.size := keys_erase_card_le s.heap root
  have hsz5 : s5.size ≤ s.size := p5.output_size.trans hsz4
  have hsz6 : s6.size ≤ s.size := p6.output_size.trans hsz5
  have hfull : (reclaimCode M).Runs s t _ _ :=
    seqList_cons rNil p1 (seqList_cons rNil p2 (seqList_cons rNil p3 (seqList_cons rNil p4
      (seqList_cons rNil p5 (seqList_pair rNil p6 p7)))))
  have hcardOwned : owned.keys.card = 1 + st.rcRows.keys.card + st.baseRows.keys.card + st.treeHeap.keys.card := by
    have d1 : (st.rcRows ∪ st.baseRows).Disjoint st.treeHeap :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_comm st.hDisTR, rows_disjoint_comm st.hDisTB⟩
    conv_lhs => rw [st.hOwnedEq]
    rw [keys_insert_card_of_notMem _ (fun m => st.hRootNotIn (Finmap.mem_keys.mp m)),
      rows_union_card d1, rows_union_card (rows_disjoint_comm st.hDisBR)]
    omega
  have hrcLen : (st.rcCells.map Prod.fst).length = st.rcRows.keys.card := by
    rw [st.hRcDll.card_eq, List.length_map]
  have hbsLen : (st.bs.map Prod.fst).length = st.baseRows.keys.card := by
    rw [st.hBaseTable.card_eq, List.length_map]
  refine ⟨t, _, hfull.mono le_rfl (by
    have hs1 : s1.size = s.size := rfl; have hs2 : s2.size = s.size := rfl
    have hs3 : s3.size = s.size := rfl; omega), htHeap, ?_⟩
  rw [hrcLen, hbsLen, hcardOwned]
  have hMc := M.hC
  have hJd1 : 2 * M.C + 70 ≤ jdConst M := by unfold jdConst unitWeight; nlinarith
  have hJd2 : 200 ≤ jdConst M := by unfold jdConst unitWeight; omega
  nlinarith

end DCH.Unified.JoinDelete
