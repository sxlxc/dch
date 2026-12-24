module

public import DCH.Unified.JoinDelete.Engine
import Mathlib.Tactic

/-! Recursive correctness of the physical Join–Delete engine (`delAt_leaf`,
`ordinaryFork_delAt`, `properFork_check`, `delAt_generated`, and top-level
`deleteCode` / `delete_runs` matching `PhysJoinDelete.delete_runs`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- Internal directory of a single subtree `t`, mapping each point `q` to its `intBase` handle. -/
def nodeDir {M : PhysMerger} (t : TNode M) : Directory :=
  ⟨t.handleOf, fun _ => 0, fun _ => none⟩

/-- Live elements inside `t` have pairwise distinct geometric points. -/
def LiveInj {M : PhysMerger} (live : ℕ → Bool) (t : TNode M) : Prop :=
  ∀ e1 ∈ t.liveElems live, ∀ e2 ∈ t.liveElems live, e1.2 = e2.2 → e1 = e2

theorem LiveInj.mono {M : PhysMerger} {live : ℕ → Bool} {t t' : TNode M}
    (h : LiveInj live t) (hsub : t'.elems ⊆ t.elems) : LiveInj live t' := by
  intro e1 h1 e2 h2 eq
  exact h e1 (mem_filter.mpr ⟨hsub (mem_filter.mp h1).1, (mem_filter.mp h1).2⟩)
    e2 (mem_filter.mpr ⟨hsub (mem_filter.mp h2).1, (mem_filter.mp h2).2⟩) eq

theorem LiveInj.fork_left {M : PhysMerger} {live : ℕ → Bool}
    {l r : TNode M} {dir loc phiM ownM}
    (h : LiveInj live (.fork l r dir loc phiM ownM)) : LiveInj live l :=
  h.mono subset_union_left

theorem LiveInj.fork_right {M : PhysMerger} {live : ℕ → Bool}
    {l r : TNode M} {dir loc phiM ownM}
    (h : LiveInj live (.fork l r dir loc phiM ownM)) : LiveInj live r :=
  h.mono subset_union_right

theorem LiveInj.disjoint_livePts {M : PhysMerger} {live : ℕ → Bool}
    {l r : TNode M} {dir loc phiM ownM}
    (hdisA : Disjoint l.addrs r.addrs)
    (h : LiveInj live (.fork l r dir loc phiM ownM)) :
    Disjoint (l.livePts live) (r.livePts live) := by
  rw [Finset.disjoint_left]
  intro q hql hqr
  obtain ⟨e1, he1, rfl⟩ := mem_image.mp hql
  obtain ⟨e2, he2, hpt⟩ := mem_image.mp hqr
  have he1' : e1 ∈ (TNode.fork l r dir loc phiM ownM).liveElems live :=
    mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp he1).1, (mem_filter.mp he1).2⟩
  have he2' : e2 ∈ (TNode.fork l r dir loc phiM ownM).liveElems live :=
    mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp he2).1, (mem_filter.mp he2).2⟩
  have heq := h e1 he1' e2 he2' hpt.symm
  subst heq
  exact Finset.disjoint_left.mp hdisA
    (mem_image_of_mem Prod.fst (mem_filter.mp he1).1)
    (mem_image_of_mem Prod.fst (mem_filter.mp he2).1)

/-- Componentwise subset relation for ordinary forks: tracks that elements of a shrunk
ordinary fork stay inside their original left/right subtrees. -/
def SubFork {M : PhysMerger} (t t0 : TNode M) : Prop :=
  t.elems ⊆ t0.elems ∧
  match t, t0 with
  | .leaf _, .leaf _ => True
  | .fork a b _ _ _ _, .fork a0 b0 _ _ _ _ => a.elems ⊆ a0.elems ∧ b.elems ⊆ b0.elems
  | _, _ => False

theorem SubFork.refl {M : PhysMerger} (t : TNode M) : SubFork t t := by
  cases t <;> exact ⟨Subset.rfl, by simp⟩

theorem SubFork.trans {M : PhysMerger} {t1 t2 t3 : TNode M}
    (h12 : SubFork t1 t2) (h23 : SubFork t2 t3) : SubFork t1 t3 := by
  cases t1 <;> cases t2 <;> cases t3 <;>
    simp only [SubFork] at h12 h23 ⊢ <;>
    first
    | exact ⟨h12.1.trans h23.1, trivial⟩
    | exact ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.trans h23.2.2⟩
    | exact False.elim h12.2
    | exact False.elim h23.2

/-- Form-aware subset relation: tracks `SubFork` for ordinary forks and `elems ⊆` otherwise. -/
def SubForm {M : PhysMerger} : Form → TNode M → TNode M → Prop
  | .branch false _ _, t, t0 => SubFork t t0
  | _, t, t0 => t.elems ⊆ t0.elems

theorem SubForm.refl {M : PhysMerger} (f : Form) (t : TNode M) : SubForm f t t := by
  cases f with
  | leaf => exact Subset.rfl
  | branch b _ _ => cases b; exact SubFork.refl t; exact Subset.rfl

theorem SubForm.trans {M : PhysMerger} {f : Form} {t1 t2 t3 : TNode M}
    (h12 : SubForm f t1 t2) (h23 : SubForm f t2 t3) : SubForm f t1 t3 := by
  cases f with
  | leaf => exact Finset.Subset.trans h12 h23
  | branch b _ _ =>
    cases b
    · exact SubFork.trans h12 h23
    · exact Finset.Subset.trans h12 h23

theorem SubForm.elems_subset {M : PhysMerger} {f : Form} {t t0 : TNode M}
    (h : SubForm f t t0) : t.elems ⊆ t0.elems := by
  cases f with
  | leaf => exact h
  | branch b _ _ => cases b; exact h.1; exact h

/-- Generalized deletion specification for a subtree of form `f`, parameterized over
an arbitrary peak-space bound `capFn t baseRows frame`. -/
def ChildCapSpec (M : PhysMerger) (f : Form) (live : ℕ → Bool)
    (capFn : TNode M → ℕ → ℕ → ℕ) : Prop :=
  ∀ {t : TNode M} {rootNd b : ℕ} {above topIn : ℕ → Option ℕ}
    {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ} {th baseRows frame : Rows 10}
    {p : Point} {s : Store (Regs M) 10},
    t.Valid M → TNode.Fits f true t → TreeClean live t → LiveInj live t →
    TreeRep M f t rootNd above topIn leafMap headOpt th →
    SubBase live t above topIn leafMap baseRows →
    p ∈ UpperChain t.pts → b = t.handleOf p → above b = none →
    th.Disjoint baseRows → th.Disjoint frame → baseRows.Disjoint frame →
    s.heap = th ∪ baseRows ∪ frame →
    s.reg (rMode M) = .scalar 0 →
    s.reg (rNode M) = .ptr rootNd →
    s.reg (rBase M) = .ptr b →
    s.reg (rLoc M) = optPtr (topIn b) →
    s.reg (rNil M) = .nil →
    s.reg (rDone M) = .scalar 5 →
    ∃ (t_st : Store (Regs M) 10) (t' : TNode M) (th' retRows baseRows' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (headOpt' : Option ℕ)
      (retAddrs : List ℕ) (w : ℕ),
      let R := newlyVisible t.pts t'.pts
      LoopRunsTo (engine M) s t_st w (capFn t baseRows.keys.card frame.keys.card) ∧
      w + treePhi M live t' + unitWeight M * (R.length + remUnits f) ≤ treePhi M live t ∧
      t_st.heap = th' ∪ retRows ∪ baseRows' ∪ frame ∧
      th'.Disjoint retRows ∧ th'.Disjoint baseRows' ∧ th'.Disjoint frame ∧
      retRows.Disjoint baseRows' ∧ retRows.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      retRows.keys = retAddrs.toFinset ∧ retAddrs.Nodup ∧
      Packet10 (nodeDir t') retRows (t_st.reg (rRet M)) R retAddrs ∧
      t'.Valid M ∧ TNode.Fits f true t' ∧ TreeClean live t' ∧
      TNode.TRemoval live t t' p ∧
      SubForm f t' t ∧
      (∀ q ∈ R, t'.liveAt live q = true) ∧
      TreeRep M f t' rootNd above topIn' leafMap' headOpt' th' ∧
      SubBase live t' above topIn' leafMap' baseRows' ∧
      BaseDelta t t' above baseRows baseRows' ∧
      (∀ q ∈ vertexFinset t.pts, q ≠ p → topIn' (t.handleOf q) = topIn (t.handleOf q)) ∧
      t_st.reg (rMode M) = .scalar 1 ∧
      t_st.reg (rStk M) = s.reg (rStk M) ∧
      t_st.reg (rRet M) = optPtr retAddrs.head? ∧
      t_st.reg (rNil M) = .nil ∧
      t_st.reg (rDone M) = .scalar 5

/-- Inductive specification of running `engine M` in `MODE 0` on a generated subtree `t`
of shape `f` and historical weight `n` to delete a visible vertex `p ∈ UpperChain t.pts`. -/
def DelAtSpec (M : PhysMerger) (f : Form) (n : ℕ) : Prop :=
  ∀ live, ChildCapSpec M f live (fun t nB nF => ownPeak M n t + nB + nF)

theorem remUnits_ge_five (f : Form) : 5 ≤ remUnits f := by
  cases f <;> simp [remUnits]

theorem count_partition_int (f : Point → Bool) (R : List Point) :
    liveCount f R + deadCount f R = (R.length : ℤ) := by
  induction R with
  | nil => rfl
  | cons q qs ih => cases h : f q <;> simp [liveCount, deadCount, h] at ih ⊢ <;> omega

/-- Pure amortized credit inequality for one raw fork deletion step
(`enterFork`/`cleanDead` + child `delAt` + `returnFork`). -/
theorem fork_raw_credit_bound (M : PhysMerger) {live : ℕ → Bool} {fc : Form}
    {d : Bool} {c c' sib : TNode M} {dir loc loc' phiM phiM' ownM ownM'}
    {p : Point} {wChild wRep wPre : ℕ}
    (hv : (TNode.forkAt d c sib dir loc phiM ownM).Valid M)
    (hrem : TNode.TRemoval live (TNode.forkAt d c sib dir loc phiM ownM)
      (TNode.forkAt d c' sib dir loc' phiM' ownM') p)
    (hpMem : p ∈ UpperChain (TNode.forkAt d c sib dir loc phiM ownM).pts)
    (hwPre : wPre ≤ 75)
    (hChild : wChild + treePhi M live c' +
      unitWeight M * ((newlyVisible c.pts c'.pts).length + remUnits fc) ≤ treePhi M live c)
    (hRep : wRep + phiM' ≤ phiM + M.C * (1 + (newlyVisible c.pts c'.pts).length +
      (newlyVisible (TNode.forkAt d c sib dir loc phiM ownM).pts
        (TNode.forkAt d c' sib dir loc' phiM' ownM').pts).length)) :
    let t := TNode.forkAt d c sib dir loc phiM ownM
    let t' := TNode.forkAt d c' sib dir loc' phiM' ownM'
    let L := newlyVisible c.pts c'.pts
    let R := newlyVisible t.pts t'.pts
    ((wPre + wChild + (wRep + 7 * L.length + 65 * R.length + 125) +
      treePhi M live t') : ℤ) + (unitWeight M : ℤ) * (15 * liveCount (t'.liveAt live) R + 20) ≤
    (treePhi M live t : ℤ) + (unitWeight M : ℤ) * (17 * deadCount (t'.liveAt live) R) := by
  intro t t' L R
  have hlv := TNode.levelCredit_remove hv hrem hpMem
  have hpart := count_partition_int (t'.liveAt live) R
  have hrem5 := remUnits_ge_five fc
  have hu : M.C + 200 ≤ unitWeight M := by unfold unitWeight; nlinarith [M.hC]
  have huL : M.C + 7 ≤ unitWeight M := by unfold unitWeight; nlinarith [M.hC]
  have huR : M.C + 65 ≤ unitWeight M := by unfold unitWeight; nlinarith [M.hC]
  have hnnC := TNode.totalCredit_nonneg live c
  have hnnC' := TNode.totalCredit_nonneg live c'
  have hnnS := TNode.totalCredit_nonneg live sib
  have hnnL := TNode.levelCredit_nonneg live t
  have hnnL' := TNode.levelCredit_nonneg live t'
  have htc : t.totalCredit live = c.totalCredit live + sib.totalCredit live + 4 * TNode.levelCredit live t :=
    TNode.forkAt_totalCredit live d c sib dir loc phiM ownM
  have htc' : t'.totalCredit live = c'.totalCredit live + sib.totalCredit live + 4 * TNode.levelCredit live t' :=
    TNode.forkAt_totalCredit live d c' sib dir loc' phiM' ownM'
  have htoNat : (t.totalCredit live).toNat =
      (c.totalCredit live).toNat + (sib.totalCredit live).toNat + 4 * (TNode.levelCredit live t).toNat := by
    omega
  have htoNat' : (t'.totalCredit live).toNat =
      (c'.totalCredit live).toNat + (sib.totalCredit live).toNat + 4 * (TNode.levelCredit live t').toNat := by
    omega
  have hlvInt : ((TNode.levelCredit live t').toNat : ℤ) + 4 * liveCount (t'.liveAt live) R + 4 =
      ((TNode.levelCredit live t).toNat : ℤ) + 4 * deadCount (t'.liveAt live) R := by
    change TNode.levelCredit live t' + 4 * liveCount (t'.liveAt live) R + 4 =
      TNode.levelCredit live t + 4 * deadCount (t'.liveAt live) R at hlv
    omega
  have hm : t.mergerPhi = c.mergerPhi + sib.mergerPhi + phiM := TNode.forkAt_mergerPhi d c sib dir loc phiM ownM
  have hm' : t'.mergerPhi = c'.mergerPhi + sib.mergerPhi + phiM' := TNode.forkAt_mergerPhi d c' sib dir loc' phiM' ownM'
  have hliveNN : 0 ≤ liveCount (t'.liveAt live) R := Int.natCast_nonneg _
  have hdeadNN : 0 ≤ deadCount (t'.liveAt live) R := Int.natCast_nonneg _
  simp only [treePhi, hm, hm', htoNat, htoNat'] at hChild ⊢
  change wRep + phiM' ≤ phiM + M.C * (1 + L.length + R.length) at hRep
  change wChild + (c'.mergerPhi + unitWeight M * (c'.totalCredit live).toNat) +
      unitWeight M * (L.length + remUnits fc) ≤
    c.mergerPhi + unitWeight M * (c.totalCredit live).toNat at hChild
  zify at hwPre hrem5 hu huL huR hChild hRep
  push_cast
  nlinarith

theorem delAt_leaf (M : PhysMerger) : DelAtSpec M .leaf 1 := by
  intro live t rootNd b above topIn leafMap headOpt th baseRows frame p s
    hv hfits hclean hlinj hr hsb hpMem hbEq habNone
    hdisTB hdisTF hdisBF hheap hmode hnode hbase hloc hnil hdone
  cases t with
  | fork => exact False.elim hfits
  | leaf xs =>
    have htopEq : topIn = fun _ => none := by cases hr; rfl
    subst htopEq
    obtain ⟨t_st, xs', th', baseRows', leafMap', headOpt',
      hloop, hheap', hthSub, hbaseKeys, hdisTB', hdisTF', hdisBF',
      hv', hfits', hclean', hrem, hnewEmpty, hr', hsb', hdelta, hcred,
      hmode', hstk', hret', hnil', hdone'⟩ :=
      enterLeaf_step M hv hr hsb hpMem hbEq habNone hdisTB hdisTF hdisBF
        hheap hmode hnode hbase hnil hdone
    have hsize : s.size ≤ ownPeak M 1 (TNode.leaf (M := M) xs) + baseRows.keys.card + frame.keys.card := by
      have htb : (th ∪ baseRows).Disjoint frame :=
        rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩
      have hs : s.size = th.keys.card + baseRows.keys.card + frame.keys.card := by
        change s.heap.keys.card = _
        rw [hheap, rows_union_card htb, rows_union_card hdisTB]
      have hth := (treeRep_live_bound Generated.singleton hv hfits hr).2
      omega
    have hphi : 65 + treePhi M live (TNode.leaf (M := M) xs') +
        unitWeight M * ((newlyVisible (TNode.leaf (M := M) xs).pts (TNode.leaf (M := M) xs').pts).length + remUnits .leaf) ≤
        treePhi M live (TNode.leaf (M := M) xs) := by
      rw [hnewEmpty]
      have hnn := TNode.totalCredit_nonneg live (TNode.leaf (M := M) xs')
      have hnn0 := TNode.totalCredit_nonneg live (TNode.leaf (M := M) xs)
      have hnat : ((TNode.leaf (M := M) xs').totalCredit live).toNat + 6 ≤
          ((TNode.leaf (M := M) xs).totalCredit live).toNat := by omega
      have hu : 65 ≤ unitWeight M := by unfold unitWeight; omega
      simp only [treePhi, TNode.mergerPhi, remUnits, List.length_nil, zero_add]
      nlinarith
    have hheap'' : t_st.heap = th' ∪ (∅ : Rows 10) ∪ baseRows' ∪ frame := by
      rw [hheap']; congr 2; ext i; simp
    have hdisE1 : th'.Disjoint (∅ : Rows 10) := fun _ _ h => (Finmap.notMem_empty h).elim
    have hdisE2 : (∅ : Rows 10).Disjoint baseRows' := fun _ h _ => (Finmap.notMem_empty h).elim
    have hdisE3 : (∅ : Rows 10).Disjoint frame := fun _ h _ => (Finmap.notMem_empty h).elim
    refine ⟨t_st, .leaf xs', th', ∅, baseRows', (fun _ => none), leafMap', headOpt', [], 65,
      hloop.mono le_rfl hsize, hphi, hheap'',
      hdisE1, hdisTB', hdisTF', hdisE2, hdisE3, hdisBF',
      by simp, List.nodup_nil, ?_,
      hv', hfits', hclean', hrem, hrem.subset, ?_, hr', hsb', hdelta, fun _ _ _ => rfl,
      hmode', hstk', by simpa [optPtr] using hret', hnil', hdone'⟩
    · rw [hnewEmpty, hret']; rfl
    · intro q hq; rw [hnewEmpty] at hq; cases hq

/-- Tight (zero-allocation) leaf deletion spec: exact peak `x.nodes + x.entries + x.mergerSpace + nB + nF`. -/
theorem delAt_leaf_exact (M : PhysMerger) (live : ℕ → Bool) :
    ChildCapSpec M .leaf live (fun x nB nF => x.nodes + x.entries + x.mergerSpace + nB + nF) := by
  intro t rootNd b above topIn leafMap headOpt th baseRows frame p s
    hv hfits hclean hlinj hr hsb hpMem hbEq habNone
    hdisTB hdisTF hdisBF hheap hmode hnode hbase hloc hnil hdone
  cases t with
  | fork => exact False.elim hfits
  | leaf xs =>
    have htopEq : topIn = fun _ => none := by cases hr; rfl
    subst htopEq
    obtain ⟨t_st, xs', th', baseRows', leafMap', headOpt',
      hloop, hheap', _, _, hdisTB', hdisTF', hdisBF',
      hv', hfits', hclean', hrem, hnewEmpty, hr', hsb', hdelta, hcred,
      hmode', hstk', hret', hnil', hdone'⟩ :=
      enterLeaf_step M hv hr hsb hpMem hbEq habNone hdisTB hdisTF hdisBF
        hheap hmode hnode hbase hnil hdone
    have hsize : s.size ≤ (TNode.leaf (M := M) xs).nodes + (TNode.leaf (M := M) xs).entries +
        (TNode.leaf (M := M) xs).mergerSpace + baseRows.keys.card + frame.keys.card := by
      have htb : (th ∪ baseRows).Disjoint frame := rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩
      change s.heap.keys.card ≤ _
      rw [hheap, rows_union_card htb, rows_union_card hdisTB, hr.card_eq]
    have hphi : 65 + treePhi M live (TNode.leaf (M := M) xs') +
        unitWeight M * ((newlyVisible (TNode.leaf (M := M) xs).pts (TNode.leaf (M := M) xs').pts).length + remUnits .leaf) ≤
        treePhi M live (TNode.leaf (M := M) xs) := by
      rw [hnewEmpty]
      have hnn := TNode.totalCredit_nonneg live (TNode.leaf (M := M) xs')
      have hnn0 := TNode.totalCredit_nonneg live (TNode.leaf (M := M) xs)
      have hnat : ((TNode.leaf (M := M) xs').totalCredit live).toNat + 6 ≤
          ((TNode.leaf (M := M) xs).totalCredit live).toNat := by omega
      have hu : 65 ≤ unitWeight M := by unfold unitWeight; omega
      simp only [treePhi, TNode.mergerPhi, remUnits, List.length_nil, zero_add]
      nlinarith
    have hheap'' : t_st.heap = th' ∪ (∅ : Rows 10) ∪ baseRows' ∪ frame := by
      rw [hheap']; congr 2; ext i; simp
    have hdisE1 : th'.Disjoint (∅ : Rows 10) := fun _ _ h => (Finmap.notMem_empty h).elim
    have hdisE2 : (∅ : Rows 10).Disjoint baseRows' := fun _ h _ => (Finmap.notMem_empty h).elim
    have hdisE3 : (∅ : Rows 10).Disjoint frame := fun _ h _ => (Finmap.notMem_empty h).elim
    refine ⟨t_st, .leaf xs', th', ∅, baseRows', (fun _ => none), leafMap', headOpt', [], 65,
      hloop.mono le_rfl hsize, hphi, hheap'',
      hdisE1, hdisTB', hdisTF', hdisE2, hdisE3, hdisBF',
      by simp, List.nodup_nil, ?_,
      hv', hfits', hclean', hrem, hrem.subset, ?_, hr', hsb', hdelta, fun _ _ _ => rfl,
      hmode', hstk', by simpa [optPtr] using hret', hnil', hdone'⟩
    · rw [hnewEmpty, hret']; rfl
    · intro q hq; rw [hnewEmpty] at hq; cases hq

theorem TreeClean.fork_after_right {M : PhysMerger} {live : ℕ → Bool}
    {l r r' : TNode M} {dir loc phi own}
    (hdisV : Disjoint (vertexFinset l.pts) (vertexFinset r.pts))
    (hdisLive : Disjoint (l.livePts live) (r.livePts live))
    (hdLR : Disjoint (vertexFinset l.pts) (r.livePts live))
    (hdRL : Disjoint (vertexFinset r.pts) (l.livePts live))
    (hsub : r'.elems ⊆ r.elems)
    (hnewLive : ∀ q ∈ newlyVisible r.pts r'.pts, r'.liveAt live q = true)
    (hcL : TreeClean live l) (hcR' : TreeClean live r') :
    Disjoint (vertexFinset l.pts) (vertexFinset r'.pts) ∧
    TreeClean live (.fork l r' dir loc phi own) := by
  have hsubLive : r'.livePts live ⊆ r.livePts live :=
    image_subset_image (fun e he => mem_filter.mpr ⟨hsub (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  have hnew_in_live : ∀ q ∈ vertexFinset r'.pts, q ∉ vertexFinset r.pts → q ∈ r.livePts live := by
    intro q hq hnot
    have hqN : q ∈ newlyVisible r.pts r'.pts :=
      List.mem_filter.mpr ⟨mem_upperChain.mpr (mem_vertexFinset.mp hq), by
        have : q ∉ UpperChain r.pts := fun m => hnot (mem_vertexFinset.mpr (mem_upperChain.mp m))
        simp [this]⟩
    have hql := hnewLive q hqN
    have hm := TNode.handleOf_mem (t := r') (upperVertices_subset _ (mem_vertexFinset.mp hq))
    exact hsubLive (mem_image.mpr ⟨(r'.handleOf q, q), mem_filter.mpr ⟨hm, hql⟩, rfl⟩)
  refine ⟨Finset.disjoint_left.mpr fun q hqL hqR' => ?_,
    hcL, hcR', hdLR.mono_right hsubLive,
    Finset.disjoint_left.mpr fun q hqR' hqL => ?_⟩
  · by_cases hqR : q ∈ vertexFinset r.pts
    · exact Finset.disjoint_left.mp hdisV hqL hqR
    · exact Finset.disjoint_left.mp hdLR hqL (hnew_in_live q hqR' hqR)
  · by_cases hqR : q ∈ vertexFinset r.pts
    · exact Finset.disjoint_left.mp hdRL hqR hqL
    · exact Finset.disjoint_left.mp hdisLive hqL (hnew_in_live q hqR' hqR)

/-! ### Helper lemmas for fork deletion (`TRemoval`, `SubBase`, `BaseDelta`, `Packet10`) -/

theorem TRemoval.handleOf_eq {M : PhysMerger} {live : ℕ → Bool} {t t' : TNode M} {p q : Point}
    (hv : t.Valid M) (hrem : TNode.TRemoval live t t' p)
    (hq : q ∈ vertexFinset t.pts) (hne : q ≠ p) :
    q ∈ t'.pts ∧ t'.handleOf q = t.handleOf q := by
  have hm := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp hq))
  have hm' := hrem.preserve _ hm hne (.inr hq)
  have hq' : q ∈ t'.pts := mem_image.mpr ⟨(t.handleOf q, q), hm', rfl⟩
  have hm2 := TNode.handleOf_mem (t := t') hq'
  exact ⟨hq', hv.visible_unique hq (hrem.subset hm2) hm⟩

theorem TRemoval.liveInj {M : PhysMerger} {live : ℕ → Bool} {t t' : TNode M} {p : Point}
    (h : LiveInj live t) (hrem : TNode.TRemoval live t t' p) : LiveInj live t' :=
  h.mono hrem.subset

theorem upperChain_nodup' (S : Finset Point) : (UpperChain S).Nodup :=
  (upperChain_increasing S).imp fun h eq => h.ne (congrArg Prod.fst eq)

theorem TNode.handleOf_fork_eq {M : PhysMerger} {l r : TNode M} {dir loc phiM ownM}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M) {q : Point}
    (hq : q ∈ vertexFinset (l.pts ∪ r.pts)) :
    (TNode.fork l r dir loc phiM ownM).handleOf q =
      if q ∈ vertexFinset l.pts then l.handleOf q else r.handleOf q := by
  have hfd := hv.forkDir_eq_handleOf hq
  change (TNode.forkDir l r).base q = _ at hfd
  simpa [TNode.forkDir] using hfd.symm

theorem fork_handleOf_left {M : PhysMerger} {l r : TNode M} {dir loc phiM ownM}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M) {q : Point}
    (hq : q ∈ vertexFinset (l.pts ∪ r.pts)) (hnotR : q ∉ vertexFinset r.pts) :
    q ∈ vertexFinset l.pts ∧ (TNode.fork l r dir loc phiM ownM).handleOf q = l.handleOf q := by
  have hqPts : q ∈ l.pts ∪ r.pts := upperVertices_subset _ (mem_vertexFinset.mp hq)
  have hqL : q ∈ vertexFinset l.pts := by
    rcases mem_union.mp hqPts with hL | hR
    · exact visible_in_child subset_union_left hL hq
    · exact (hnotR (visible_in_child subset_union_right hR hq)).elim
  have heq := TNode.handleOf_fork_eq hv hq
  simp [hqL] at heq
  exact ⟨hqL, heq⟩

theorem fork_handleOf_right {M : PhysMerger} {l r : TNode M} {dir loc phiM ownM}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M) {q : Point}
    (hq : q ∈ vertexFinset (l.pts ∪ r.pts)) (hqR : q ∈ vertexFinset r.pts) :
    (TNode.fork l r dir loc phiM ownM).handleOf q = r.handleOf q := by
  have hnotL : q ∉ vertexFinset l.pts := fun m => Finset.disjoint_left.mp hv.2.2.2.1 m hqR
  have heq := TNode.handleOf_fork_eq hv hq
  simp [hnotL] at heq
  exact heq

theorem fork_entries_find_eq {M : PhysMerger} {l r : TNode M} {dir loc phiM ownM}
    {entries : List (ℕ × Point)}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    {e : ℕ} {q : Point} (hmem : (e, q) ∈ entries) :
    entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 ==
      (TNode.fork l r dir loc phiM ownM).handleOf q) = some (e, q) := by
  have hndPts : (entries.map Prod.snd).Nodup := by rw [hEntries]; exact upperChain_nodup' _
  have hndH : (entries.map (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2)).Nodup := by
    have hmap : entries.map (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2) =
        (entries.map Prod.snd).map (TNode.fork l r dir loc phiM ownM).handleOf := by simp [List.map_map]
    rw [hmap, List.nodup_map_iff_inj_on hndPts]
    intro x hx y hy hxy
    have hxV : x ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ hx))
    have hyV : y ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ hy))
    exact hv.handleOf_injOn ((TNode.pts_fork ..) ▸ hxV) ((TNode.pts_fork ..) ▸ hyV) hxy
  obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hmem
  rw [hsplit] at hndH ⊢
  have hnotL1 : ∀ eq_ ∈ L1, (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 ≠
      (TNode.fork l r dir loc phiM ownM).handleOf q := by
    intro eq_ heq1 hEq
    rw [List.map_append, List.map_cons, List.nodup_append] at hndH
    exact hndH.2.2 _ (List.mem_map_of_mem heq1) _ List.mem_cons_self hEq
  rw [List.find?_append]
  have hnone : L1.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 ==
      (TNode.fork l r dir loc phiM ownM).handleOf q) = none := by
    rw [List.find?_eq_none]
    intro eq_ heq1
    simp [hnotL1 eq_ heq1]
  rw [hnone]; simp

/-- Lifting `SubBase` from a fork to its left child after `enterFork_step` / `cleanDead_step`
sets `baseRows1[b][8] := optPtr (topL b)`. -/
theorem subBase_fork_left_step {M : PhysMerger} {live : ℕ → Bool} {l r : TNode M}
    {dir loc phiM ownM} {entries : List (ℕ × Point)}
    {above topL topR : ℕ → Option ℕ} {leafL leafR : ℕ → Option (ℕ × ℕ)}
    {baseRows baseRows1 : Rows 10} {b : ℕ}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts), ∃ a, (a, q) ∈ entries)
    (hAbove : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (l.pts ∪ r.pts),
      (TNode.fork l r dir loc phiM ownM).handleOf q = b_)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above
      (fun b_ => match entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b_) with
        | some eq_ => some eq_.1 | none => if b_ ∈ l.addrs then topL b_ else topR b_)
      (fun b_ => if b_ ∈ l.addrs then leafL b_ else leafR b_) baseRows)
    (hB1Other : ∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k)
    (hB1Self : ∀ row, baseRows.lookup b = some row → baseRows1.lookup b = some (Function.update row 8 (optPtr (topL b)))) :
    SubBase live l
      (Function.update (fun x => if x ∈ l.addrs then
        (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none)
      topL leafL baseRows1 := by
  intro e he
  have heF : e ∈ (TNode.fork l r dir loc phiM ownM).elems := mem_union_left _ he
  have heAddrL : e.1 ∈ l.addrs := mem_image_of_mem Prod.fst he
  obtain ⟨row, hlk, h0, h1, h3, h6, h7, h8⟩ := hsb e heF
  simp only [heAddrL, ↓reduceIte] at h6 h7
  by_cases hbe : e.1 = b
  · subst hbe
    refine ⟨Function.update row 8 (optPtr (topL e.1)), hB1Self row hlk,
      by simp [h0], by simp [h1], by simp [h3], by simp [h6], by simp [h7],
      fun _ => by simp⟩
  · refine ⟨row, (hB1Other e.1 hbe).trans hlk, h0, h1, h3, h6, h7, fun hab => ?_⟩
    rw [Function.update_of_ne hbe] at hab
    simp only [heAddrL, ↓reduceIte] at hab
    have hfindNone : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == e.1) = none := by
      cases hf : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == e.1) with
      | none => rfl
      | some eq_ => simp [hf] at hab
    have habNone : above e.1 = none := by
      by_contra hne
      obtain ⟨q, hqV, hqEq⟩ := hAbove e.1 hne
      obtain ⟨a, haMem⟩ := hEntryAddr q (mem_upperChain.mpr (mem_vertexFinset.mp hqV))
      have hf := fork_entries_find_eq hv hEntries haMem
      rw [hqEq] at hf
      rw [hfindNone] at hf; cases hf
    have h8' := h8 habNone
    simp only [hfindNone, heAddrL, ↓reduceIte] at h8'
    exact h8'

/-- Mirror of `subBase_fork_left_step` for the right child. -/
theorem subBase_fork_right_step {M : PhysMerger} {live : ℕ → Bool} {l r : TNode M}
    {dir loc phiM ownM} {entries : List (ℕ × Point)}
    {above topL topR : ℕ → Option ℕ} {leafL leafR : ℕ → Option (ℕ × ℕ)}
    {baseRows baseRows1 : Rows 10} {b : ℕ}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts), ∃ a, (a, q) ∈ entries)
    (hAbove : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (l.pts ∪ r.pts),
      (TNode.fork l r dir loc phiM ownM).handleOf q = b_)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above
      (fun b_ => match entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b_) with
        | some eq_ => some eq_.1 | none => if b_ ∈ l.addrs then topL b_ else topR b_)
      (fun b_ => if b_ ∈ l.addrs then leafL b_ else leafR b_) baseRows)
    (hB1Other : ∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k)
    (hB1Self : ∀ row, baseRows.lookup b = some row → baseRows1.lookup b = some (Function.update row 8 (optPtr (topR b)))) :
    SubBase live r
      (Function.update (fun x => if x ∈ r.addrs then
        (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none)
      topR leafR baseRows1 := by
  have hdisA : Disjoint l.addrs r.addrs := hv.2.2.1
  intro e he
  have heF : e ∈ (TNode.fork l r dir loc phiM ownM).elems := mem_union_right _ he
  have heAddrR : e.1 ∈ r.addrs := mem_image_of_mem Prod.fst he
  have heNotL : e.1 ∉ l.addrs := fun m => Finset.disjoint_left.mp hdisA m heAddrR
  obtain ⟨row, hlk, h0, h1, h3, h6, h7, h8⟩ := hsb e heF
  simp only [heNotL, ↓reduceIte] at h6 h7
  by_cases hbe : e.1 = b
  · subst hbe
    refine ⟨Function.update row 8 (optPtr (topR e.1)), hB1Self row hlk,
      by simp [h0], by simp [h1], by simp [h3], by simp [h6], by simp [h7],
      fun _ => by simp⟩
  · refine ⟨row, (hB1Other e.1 hbe).trans hlk, h0, h1, h3, h6, h7, fun hab => ?_⟩
    rw [Function.update_of_ne hbe] at hab
    simp only [heAddrR, ↓reduceIte] at hab
    have hfindNone : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == e.1) = none := by
      cases hf : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == e.1) with
      | none => rfl
      | some eq_ => simp [hf] at hab
    have habNone : above e.1 = none := by
      by_contra hne
      obtain ⟨q, hqV, hqEq⟩ := hAbove e.1 hne
      obtain ⟨a, haMem⟩ := hEntryAddr q (mem_upperChain.mpr (mem_vertexFinset.mp hqV))
      have hf := fork_entries_find_eq hv hEntries haMem
      rw [hqEq] at hf
      rw [hfindNone] at hf; cases hf
    have h8' := h8 habNone
    simp only [hfindNone, heNotL, ↓reduceIte] at h8'
    exact h8'

private theorem th_decomp_left {F : ℕ} {e m l r : Rows F} {fk : ℕ} {fRow : Fin F → Word}
    (hEL : e.Disjoint l) (hML : m.Disjoint l) (hLR : l.Disjoint r)
    (hfk : fk ∉ e ∪ m ∪ l ∪ r) :
    (e ∪ m ∪ l ∪ r).insert fk fRow = l ∪ ((e ∪ m ∪ r).insert fk fRow) := by
  have hnlF : fk ∉ l := fun hm => hfk (by simp [Finmap.mem_union, hm])
  apply Finmap.ext_lookup; intro k
  by_cases hk : k = fk
  · subst k; rw [Finmap.lookup_insert, Finmap.lookup_union_right hnlF, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ hk]
    by_cases hl : k ∈ l
    · have hne : k ∉ e := fun hm => hEL k hm hl
      have hnm : k ∉ m := fun hm => hML k hm hl
      have hnr : k ∉ r := fun hm => hLR k hl hm
      have hne_m : k ∉ e ∪ m := fun hm => (Finmap.mem_union.mp hm).elim hne hnm
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hl)),
        Finmap.lookup_union_right hne_m, Finmap.lookup_union_left hl]
    · rw [Finmap.lookup_union_right hl, Finmap.lookup_insert_of_ne _ hk]
      by_cases hem : k ∈ e ∪ m
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hem)),
          Finmap.lookup_union_left hem, Finmap.lookup_union_left hem]
      · have hneml : k ∉ e ∪ m ∪ l := fun hm => (Finmap.mem_union.mp hm).elim hem hl
        rw [Finmap.lookup_union_right hneml, Finmap.lookup_union_right hem]

private theorem th_decomp_right {F : ℕ} {e m l r : Rows F} {fk : ℕ} {fRow : Fin F → Word}
    (hER : e.Disjoint r) (hMR : m.Disjoint r) (hLR : l.Disjoint r)
    (hfk : fk ∉ e ∪ m ∪ l ∪ r) :
    (e ∪ m ∪ l ∪ r).insert fk fRow = r ∪ ((e ∪ m ∪ l).insert fk fRow) := by
  have hnrF : fk ∉ r := fun hm => hfk (by simp [Finmap.mem_union, hm])
  apply Finmap.ext_lookup; intro k
  by_cases hk : k = fk
  · subst k; rw [Finmap.lookup_insert, Finmap.lookup_union_right hnrF, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ hk]
    by_cases hr : k ∈ r
    · have hne : k ∉ e := fun hm => hER k hm hr
      have hnm : k ∉ m := fun hm => hMR k hm hr
      have hnl : k ∉ l := fun hm => hLR k hm hr
      have hneml : k ∉ e ∪ m ∪ l := fun hm => (Finmap.mem_union.mp hm).elim (fun h' => (Finmap.mem_union.mp h').elim hne hnm) hnl
      rw [Finmap.lookup_union_right hneml, Finmap.lookup_union_left hr]
    · rw [Finmap.lookup_union_right hr, Finmap.lookup_insert_of_ne _ hk]
      by_cases heml : k ∈ e ∪ m ∪ l
      · rw [Finmap.lookup_union_left heml]
      · rw [Finmap.lookup_union_right heml, Finmap.lookup_eq_none.mpr hr, Finmap.lookup_eq_none.mpr heml]

private theorem heap_to_child_frame {F : ℕ} {c rest p b f : Rows F}
    (hRB : rest.Disjoint b) (hPB : p.Disjoint b) :
    (c ∪ rest) ∪ p ∪ b ∪ f = c ∪ b ∪ (rest ∪ p ∪ f) := by
  apply Finmap.ext_lookup; intro k
  by_cases hc : k ∈ c
  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hc)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hc)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hc)), Finmap.lookup_union_left hc,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hc)), Finmap.lookup_union_left hc]
  · by_cases hb : k ∈ b
    · have hnr : k ∉ rest := fun hm => hRB k hm hb
      have hnp : k ∉ p := fun hm => hPB k hm hb
      have hncrp : k ∉ (c ∪ rest) ∪ p := fun hm => (Finmap.mem_union.mp hm).elim (fun h' => (Finmap.mem_union.mp h').elim hc hnr) hnp
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)),
        Finmap.lookup_union_right hncrp,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)), Finmap.lookup_union_right hc]
    · have hncb : k ∉ c ∪ b := fun hm => (Finmap.mem_union.mp hm).elim hc hb
      rw [Finmap.lookup_union_right hncb]
      by_cases hr : k ∈ rest
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hr)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hr)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)), Finmap.lookup_union_right hc,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)), Finmap.lookup_union_left hr]
      · by_cases hp : k ∈ p
        · have hncr : k ∉ c ∪ rest := fun hm => (Finmap.mem_union.mp hm).elim hc hr
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hp)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)), Finmap.lookup_union_right hncr,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)), Finmap.lookup_union_right hr]
        · have hncrpb : k ∉ (c ∪ rest) ∪ p ∪ b := fun hm =>
            (Finmap.mem_union.mp hm).elim (fun h1 => (Finmap.mem_union.mp h1).elim (fun h2 => (Finmap.mem_union.mp h2).elim hc hr) hp) hb
          have hnrp : k ∉ rest ∪ p := fun hm => (Finmap.mem_union.mp hm).elim hr hp
          rw [Finmap.lookup_union_right hncrpb, Finmap.lookup_union_right hnrp]

private theorem heap_from_child_frame {F : ℕ} {c ret b rest p f : Rows F}
    (hRetRest : ret.Disjoint rest) (hB_Rest : b.Disjoint rest) (hB_P : b.Disjoint p) :
    c ∪ ret ∪ b ∪ (rest ∪ p ∪ f) = (c ∪ rest) ∪ ret ∪ p ∪ b ∪ f := by
  apply Finmap.ext_lookup; intro k
  by_cases hc : k ∈ c
  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hc)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hc)), Finmap.lookup_union_left hc,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hc)))))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hc)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hc)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hc)), Finmap.lookup_union_left hc]
  · by_cases hrt : k ∈ ret
    · have hnr : k ∉ rest := fun hm => hRetRest k hrt hm
      have hncr : k ∉ c ∪ rest := fun hm => (Finmap.mem_union.mp hm).elim hc hnr
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hrt)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hrt)), Finmap.lookup_union_right hc,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hrt)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hrt)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hrt)), Finmap.lookup_union_right hncr]
    · by_cases hr : k ∈ rest
      · have hnb : k ∉ b := fun hm => hB_Rest k hm hr
        have hncrtb : k ∉ c ∪ ret ∪ b := fun hm => (Finmap.mem_union.mp hm).elim (fun h' => (Finmap.mem_union.mp h').elim hc hrt) hnb
        rw [Finmap.lookup_union_right hncrtb, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr)),
          Finmap.lookup_union_left hr,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hr)))))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hr)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hr)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr)), Finmap.lookup_union_right hc]
      · by_cases hp : k ∈ p
        · have hnb : k ∉ b := fun hm => hB_P k hm hp
          have hncrtb : k ∉ c ∪ ret ∪ b := fun hm => (Finmap.mem_union.mp hm).elim (fun h' => (Finmap.mem_union.mp h').elim hc hrt) hnb
          have hncrrt : k ∉ (c ∪ rest) ∪ ret := fun hm => (Finmap.mem_union.mp hm).elim (fun h' => (Finmap.mem_union.mp h').elim hc hr) hrt
          rw [Finmap.lookup_union_right hncrtb, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)),
            Finmap.lookup_union_right hr,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hp)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)), Finmap.lookup_union_right hncrrt]
        · by_cases hb : k ∈ b
          · have hncrt : k ∉ c ∪ ret := fun hm => (Finmap.mem_union.mp hm).elim hc hrt
            have hncrrtp : k ∉ (c ∪ rest) ∪ ret ∪ p := fun hm =>
              (Finmap.mem_union.mp hm).elim (fun h1 => (Finmap.mem_union.mp h1).elim (fun h2 => (Finmap.mem_union.mp h2).elim hc hr) hrt) hp
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)), Finmap.lookup_union_right hncrt,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)), Finmap.lookup_union_right hncrrtp]
          · have h1 : k ∉ c ∪ ret ∪ b := fun hm => (Finmap.mem_union.mp hm).elim (fun h' => (Finmap.mem_union.mp h').elim hc hrt) hb
            have h2 : k ∉ rest ∪ p := fun hm => (Finmap.mem_union.mp hm).elim hr hp
            have h3 : k ∉ (c ∪ rest) ∪ ret ∪ p ∪ b := fun hm =>
              (Finmap.mem_union.mp hm).elim (fun h1 => (Finmap.mem_union.mp h1).elim (fun h2 => (Finmap.mem_union.mp h2).elim (fun h3 => (Finmap.mem_union.mp h3).elim hc hr) hrt) hp) hb
            rw [Finmap.lookup_union_right h1, Finmap.lookup_union_right h2, Finmap.lookup_union_right h3]

private theorem fork_raw_after_push_left (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {capL : TNode M → ℕ → ℕ → ℕ}
    {l r : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode leftNode rightNode eU b frAddr : ℕ}
    {above topL topR : ℕ → Option ℕ}
    {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR headOpt : Option ℕ}
    {lh rh lh1 rh1 entryRows entryRows1 savedPendRows baseRows baseRows1 frame : Rows 10}
    {entries : List (ℕ × Point)} {p : Point}
    {savedPendPts : List Point} {savedPendAddrs : List ℕ}
    {parentStk savedOut : Word} {P_cap : ℕ}
    (hside : decide (p ∈ vertexFinset r.pts) = false)
    (hChildL : ChildCapSpec M fl live capL)
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfitsL : TNode.Fits fl true l) (hfitsR : TNode.Fits fr true r)
    (hclean : TreeClean live (.fork l r dir loc phiM ownM))
    (hlinj : LiveInj live (.fork l r dir loc phiM ownM))
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts), ∃ a, (a, q) ∈ entries)
    (hDllOld : DLL (fun q n p_ =>
      let b_ := (TNode.fork l r dir loc phiM ownM).handleOf q
      let sd := decide (q ∈ vertexFinset r.pts)
      let bel := if sd then topR b_ else topL b_
      locEntryRow b_ n p_ (loc.locate q) forkNode sd bel (above b_)) entryRows none headOpt entries)
    (_hL : TreeRep M fl l leftNode
      (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none)
      topL leafL headL lh)
    (hR : TreeRep M fr r rightNode
      (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none)
      topR leafR headR rh)
    (hAbOrig : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (l.pts ∪ r.pts),
      (TNode.fork l r dir loc phiM ownM).handleOf q = b_)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above
      (fun b_ => match entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b_) with
        | some eq_ => some eq_.1 | none => if b_ ∈ l.addrs then topL b_ else topR b_)
      (fun b_ => if b_ ∈ l.addrs then leafL b_ else leafR b_) baseRows)
    (heMem : (eU, p) ∈ entries) (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf p)
    (habB : above b = none)
    (hE1Keys : entryRows1.keys = entryRows.keys)
    (hE1Other : ∀ k, k ≠ eU → entryRows1.lookup k = entryRows.lookup k)
    (hE1Self : ∀ row, entryRows.lookup eU = some row → entryRows1.lookup eU = some (Function.update row 6 .nil))
    (hrh1Eq : rh1 = rh)
    (hL1 : TreeRep M fl l leftNode (Function.update (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topL leafL headL lh1)
    (hL1Keys : lh1.keys = lh.keys) (hR1Keys : rh1.keys = rh.keys)
    (hB1Keys : baseRows1.keys = baseRows.keys)
    (hB1Other : ∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k)
    (hB1Self : ∀ bRow, baseRows.lookup b = some bRow → baseRows1.lookup b = some (Function.update bRow 8 (optPtr (topL b))))
    (hSavedPkt : Packet10 (nodeDir (.fork l r dir loc phiM ownM)) savedPendRows
      (optPtr savedPendAddrs.head?) savedPendPts savedPendAddrs)
    (hSavedVis : ∀ q ∈ savedPendPts, q ∈ vertexFinset (l.pts ∪ r.pts) ∧ q ≠ p)
    (hSavedKeys : savedPendRows.keys = savedPendAddrs.toFinset) (hSavedNd : savedPendAddrs.Nodup)
    (hDisLR : lh.Disjoint rh) (hDisML : ownM.Disjoint lh) (hDisMR : ownM.Disjoint rh)
    (hDisEL : entryRows.Disjoint lh) (hDisER : entryRows.Disjoint rh) (hDisEM : entryRows.Disjoint ownM)
    (hNotIn : forkNode ∉ entryRows ∪ ownM ∪ lh ∪ rh)
    {th1 : Rows 10}
    (hth1Eq : th1 = (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode
      (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir))
    (hdisT1P : th1.Disjoint savedPendRows) (hdisT1B : th1.Disjoint baseRows1) (hdisT1F : th1.Disjoint frame)
    (hdisPB : savedPendRows.Disjoint baseRows1) (hdisPF : savedPendRows.Disjoint frame) (hdisBF : baseRows1.Disjoint frame)
    (hfrFresh : frAddr ∉ (th1 ∪ savedPendRows ∪ baseRows1 ∪ frame).keys)
    {s1 : Store (Regs M) 10}
    (hheap1 : s1.heap = th1 ∪ savedPendRows ∪ baseRows1 ∪ frame.insert frAddr
      (waitForkRow parentStk forkNode eU (optPtr savedPendAddrs.head?) savedOut))
    (hmode1 : s1.reg (rMode M) = .scalar 0) (hstk1 : s1.reg (rStk M) = .ptr frAddr)
    (hnode1 : s1.reg (rNode M) = .ptr leftNode)
    (hbase1 : s1.reg (rBase M) = .ptr b)
    (hloc1 : s1.reg (rLoc M) = optPtr (topL b))
    (hnil1 : s1.reg (rNil M) = .nil) (hdone1 : s1.reg (rDone M) = .scalar 5)
    (hCapChild : capL l baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + rh.keys.card) + savedPendRows.keys.card + frame.keys.card + 1) ≤ P_cap)
    (hCapRet : ∀ (l' : TNode M) (ownM' lh' : Rows 10) (L_len R_len : ℕ),
      SubForm fl l' l → l'.Valid M → TNode.Fits fl true l' →
      L_len = (newlyVisible l.pts l'.pts).length →
      R_len = (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length →
      lh'.keys.card = l'.nodes + l'.entries + l'.mergerSpace →
      ownM'.keys.card ≤ M.C * (1 + (UpperChain l'.pts).length + (UpperChain r.pts).length) →
      let base0 := 1 + entryRows.keys.card + lh'.keys.card + rh.keys.card + L_len + savedPendRows.keys.card + baseRows.keys.card + frame.keys.card
      max (base0 + ownM.keys.card + 1)
        (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L_len) + base0)
             (base0 + ownM'.keys.card - L_len + 2 * R_len)) ≤ P_cap) :
    let t := TNode.fork l r dir loc phiM ownM
    ∃ (t_st : Store (Regs M) 10) (l' r' : TNode M) (loc' : LocatorTable)
      (phiM' : ℕ) (ownM' th' pendRows' baseRows'' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (head' : Option ℕ)
      (rawAddrs : List ℕ) (wStep : ℕ),
      let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
      let R := newlyVisible t.pts t'.pts
      LoopRunsTo (engine M) s1 t_st wStep P_cap ∧
      ((wStep + 75 + treePhi M live t') : ℤ) + (unitWeight M : ℤ) * (15 * liveCount (t'.liveAt live) R + 20) ≤
        (treePhi M live t : ℤ) + (unitWeight M : ℤ) * (17 * deadCount (t'.liveAt live) R) ∧
      t_st.heap = th' ∪ pendRows' ∪ baseRows'' ∪ frame ∧
      th'.Disjoint pendRows' ∧ th'.Disjoint baseRows'' ∧ th'.Disjoint frame ∧
      pendRows'.Disjoint baseRows'' ∧ pendRows'.Disjoint frame ∧ baseRows''.Disjoint frame ∧
      t'.Valid M ∧
      (TNode.TRemoval live l l' p ∧ SubForm fl l' l ∧ r' = r) ∧
      TNode.Fits fl true l' ∧ TNode.Fits fr true r' ∧
      TreeClean live t' ∧ LiveInj live t' ∧
      TNode.TRemoval live t t' p ∧
      TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
      SubBase live t' above topIn' leafMap' baseRows'' ∧
      BaseDelta t t' above baseRows baseRows'' ∧
      (∀ q ∈ vertexFinset t.pts, q ≠ p → topIn' (t'.handleOf q) =
        ((entries.find? (fun eq_ => t.handleOf eq_.2 == t.handleOf q)).map Prod.fst)) ∧
      pendRows'.keys = (rawAddrs ++ savedPendAddrs).toFinset ∧ (rawAddrs ++ savedPendAddrs).Nodup ∧
      Packet10 (nodeDir t') pendRows' (t_st.reg (rPend M)) (R ++ savedPendPts) (rawAddrs ++ savedPendAddrs) ∧
      t_st.reg (rMode M) = .scalar 2 ∧ t_st.reg (rStk M) = parentStk ∧ t_st.reg (rNode M) = .ptr forkNode ∧
      t_st.reg (rOut M) = savedOut ∧ t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  intro t
  have ⟨hlv, hrv, hdisA, hdisV, _⟩ := hv
  have ⟨hcleanL, hcleanR, hdLR, hdRL⟩ := hclean
  have hpChain : p ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem (f := Prod.snd) heMem
  have hpVis : p ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hpChain)
  obtain ⟨A, B, eU', hsplit, hfindEq⟩ := TreeRep.fork_split_entry hv hEntries hEntryAddr hpChain
  have heU_eq : eU' = eU := by
    have h1 := fork_entries_find_eq hv hEntries heMem
    rw [h1] at hfindEq
    exact (Prod.mk.inj (Option.some.inj hfindEq)).1.symm
  rw [heU_eq] at hsplit
  have hpVisT : p ∈ vertexFinset t.pts := by simpa [t, TNode.pts_fork] using hpVis
  have hBaseB_full : ∃ bRow, baseRows.lookup b = some bRow ∧ bRow 0 = .scalar p.1 ∧ bRow 1 = .scalar p.2 := by
    have hm := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp hpVisT))
    rw [← hbEq] at hm
    obtain ⟨row, hlk, h0, h1, _⟩ := hsb (b, p) hm
    exact ⟨row, hlk, h0, h1⟩
  have hDisE1L1 : entryRows1.Disjoint lh1 := fun k ha hb =>
    hDisEL k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisE1R1 : entryRows1.Disjoint rh1 := fun k ha hb =>
    hDisER k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisE1M : entryRows1.Disjoint ownM := fun k ha hb =>
    hDisEM k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) hb
  have hDisML1 : ownM.Disjoint lh1 := fun k ha hb =>
    hDisML k ha (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisMR1 : ownM.Disjoint rh1 := fun k ha hb =>
    hDisMR k ha (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisL1R1 : lh1.Disjoint rh1 := fun k ha hb =>
    hDisLR k (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hb))
  have hNotIn1 : forkNode ∉ entryRows1 ∪ ownM ∪ lh1 ∪ rh1 := by
    intro hm
    apply hNotIn
    simp only [Finmap.mem_union] at hm ⊢
    rcases hm with ((he | hown) | hl_) | hr_
    · exact .inl (.inl (.inl (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr he))))
    · exact .inl (.inl (.inr hown))
    · exact .inl (.inr (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr hl_)))
    · exact .inr (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hr_))
  let fRow := forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir
  let frame1 := frame.insert frAddr (waitForkRow parentStk forkNode eU (optPtr savedPendAddrs.head?) savedOut)
  have hfrNotT1 : frAddr ∉ th1 := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hfrNotP : frAddr ∉ savedPendRows := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hfrNotB1 : frAddr ∉ baseRows1 := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hfrNotF : frAddr ∉ frame := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hdisT1F1 : th1.Disjoint frame1 := fun k ha hb =>
    (Finmap.mem_insert.mp hb).elim (fun eq => hfrNotT1 (eq ▸ ha)) (fun m => hdisT1F k ha m)
  have hdisPF1 : savedPendRows.Disjoint frame1 := fun k ha hb =>
    (Finmap.mem_insert.mp hb).elim (fun eq => hfrNotP (eq ▸ ha)) (fun m => hdisPF k ha m)
  have hdisB1F1 : baseRows1.Disjoint frame1 := fun k ha hb =>
    (Finmap.mem_insert.mp hb).elim (fun eq => hfrNotB1 (eq ▸ ha)) (fun m => hdisBF k ha m)
  have hfrCard : frame1.keys.card = frame.keys.card + 1 := by
    rw [keys_insert_eq, Finset.card_insert_of_notMem (fun m => hfrNotF (Finmap.mem_keys.mp m))]
  have hpNotR : p ∉ vertexFinset r.pts := by simpa [decide_eq_false_iff_not] using hside
  obtain ⟨hpL, hbEqL⟩ := fork_handleOf_left hv hpVis hpNotR
  have hbL : b = l.handleOf p := hbEq.trans hbEqL
  have hbInL : b ∈ l.addrs := hbL ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hpL)))
  have hbNotR : b ∉ r.addrs := fun m => Finset.disjoint_left.mp hdisA hbInL m
  let restTh : Rows 10 := (entryRows1 ∪ ownM ∪ rh1).insert forkNode fRow
  let childFrame : Rows 10 := restTh ∪ savedPendRows ∪ frame1
  have hforkNotRest : forkNode ∉ entryRows1 ∪ ownM ∪ rh1 := fun m => by
    apply hNotIn1; simp only [Finmap.mem_union] at m ⊢; tauto
  have hdisL1Rest : lh1.Disjoint restTh := fun k hl hr => by
    rcases Finmap.mem_insert.mp hr with rfl | h'
    · exact hNotIn1 (by simp [Finmap.mem_union, hl])
    · simp only [Finmap.mem_union] at h'
      rcases h' with (he | hm) | hr_
      · exact hDisE1L1 k he hl
      · exact hDisML1 k hm hl
      · exact hDisL1R1 k hl hr_
  have hth1Decomp : th1 = lh1 ∪ restTh :=
    hth1Eq.trans (th_decomp_left hDisE1L1 hDisML1 hDisL1R1 hNotIn1)
  have hdisL1P : lh1.Disjoint savedPendRows := fun k ha hb => hdisT1P k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestP : restTh.Disjoint savedPendRows := fun k ha hb => hdisT1P k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisL1B1 : lh1.Disjoint baseRows1 := fun k ha hb => hdisT1B k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestB1 : restTh.Disjoint baseRows1 := fun k ha hb => hdisT1B k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisL1F1 : lh1.Disjoint frame1 := fun k ha hb => hdisT1F1 k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestF1 : restTh.Disjoint frame1 := fun k ha hb => hdisT1F1 k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisL1CF : lh1.Disjoint childFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisL1Rest, hdisL1P⟩, hdisL1F1⟩
  have hdisB1CF : baseRows1.Disjoint childFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisRestB1.symm, hdisPB.symm⟩, hdisB1F1⟩
  have hheapChild : s1.heap = lh1 ∪ baseRows1 ∪ childFrame :=
    (hheap1.trans (by rw [hth1Decomp])).trans (heap_to_child_frame hdisRestB1 hdisPB)
  have hcfCard : childFrame.keys.card = (1 + entryRows.keys.card + ownM.keys.card + rh.keys.card) + savedPendRows.keys.card + frame.keys.card + 1 := by
    have hdisRP_F : (restTh ∪ savedPendRows).Disjoint frame1 :=
      rows_disjoint_union_left.mpr ⟨hdisRestF1, hdisPF1⟩
    have hrestCard : restTh.keys.card = 1 + entryRows.keys.card + ownM.keys.card + rh.keys.card := by
      rw [keys_insert_eq, Finset.card_insert_of_notMem (fun m => hforkNotRest (Finmap.mem_keys.mp m)),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hDisE1R1, hDisMR1⟩),
        rows_union_card hDisE1M, hE1Keys, hR1Keys]; omega
    rw [rows_union_card hdisRP_F, rows_union_card hdisRestP, hrestCard, hfrCard]; omega
  have hsbL1 := subBase_fork_left_step hv hEntries hEntryAddr hAbOrig hsb hB1Other hB1Self
  obtain ⟨s2, l', lh', retRows, baseRows', topL', leafL', headL', lAddrs, wChild,
      hrunL, hphiL, hheap2, hdisL'Ret, hdisL'B', hdisL'CF, hdisRetB', hdisRetCF, hdisB'CF,
      hretKeys, hretNd, hretPkt0, hvL', hfitsL', hcleanL', hremL, hsubFormL', hnewLiveL, hL', hsbL',
      hdeltaL, htopLKeep, hmode2, hstk2, hret2, hnil2, hdone2⟩ :=
    hChildL hlv hfitsL hcleanL hlinj.fork_left hL1 hsbL1 (mem_upperChain.mpr (mem_vertexFinset.mp hpL))
      hbL (Function.update_self ..) hdisL1B1 hdisL1CF hdisB1CF hheapChild hmode1 hnode1 hbase1 hloc1 hnil1 hdone1
  have hrunL' : LoopRunsTo (engine M) s1 s2 wChild P_cap :=
    hrunL.mono le_rfl (by rw [hB1Keys, hcfCard]; exact hCapChild)
  have hdisV' : Disjoint (vertexFinset l'.pts) (vertexFinset r.pts) :=
    (TreeClean.fork_after_left (dir := dir) (loc := loc) (phi := phiM) (own := ownM) hdisV (hlinj.disjoint_livePts hdisA)
      hdLR hdRL hremL.subset hnewLiveL hcleanL' hcleanR).1
  have hR_ab : (Function.update (fun x => if x ∈ r.addrs then
      (entries.find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) b none) =
    (fun x => if x ∈ r.addrs then
      (entries.find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) := by
    funext x; by_cases hx : x = b
    · subst hx; simp [hbNotR]
    · exact Function.update_of_ne hx _ _
  have hR' : TreeRep M fr r rightNode
      (Function.update (fun x => if x ∈ r.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) b none)
      topR leafR headR rh := by rw [← hsplit, hR_ab]; exact hR
  have hsbR' : SubBase live r
      (Function.update (fun x => if x ∈ r.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) b none)
      topR leafR baseRows' := by
    rw [← hsplit, hR_ab]
    intro e he
    have heAddrR : e.1 ∈ r.addrs := mem_image_of_mem Prod.fst he
    have heNotL : e.1 ∉ l.addrs := fun m => Finset.disjoint_left.mp hdisA m heAddrR
    have heNeB : e.1 ≠ b := fun eq => hbNotR (eq ▸ heAddrR)
    obtain ⟨row, hlk, h0, h1, h3, h6, h7, h8⟩ := hsb e (mem_union_right _ he)
    simp only [heNotL, ↓reduceIte] at h6 h7
    have hlk' : baseRows'.lookup e.1 = some row :=
      (hdeltaL.outside e.1 heNotL).trans ((hB1Other e.1 heNeB).trans hlk)
    refine ⟨row, hlk', h0, h1, h3, h6, h7, fun hab => ?_⟩
    simp only [heAddrR, ↓reduceIte] at hab
    have hfindNone : entries.find? (fun eq_ => t.handleOf eq_.2 == e.1) = none := by
      cases hf : entries.find? (fun eq_ => t.handleOf eq_.2 == e.1) with
      | none => rfl | some _ => simp [hf] at hab
    have habNone : above e.1 = none := by
      by_contra hne
      obtain ⟨q, hqV, hqEq⟩ := hAbOrig e.1 hne
      obtain ⟨a, haMem⟩ := hEntryAddr q (mem_upperChain.mpr (mem_vertexFinset.mp hqV))
      have hf := fork_entries_find_eq hv hEntries haMem
      rw [hqEq] at hf; rw [hfindNone] at hf; cases hf
    have h8' := h8 habNone
    dsimp only [t] at hfindNone
    simp only [hfindNone, heNotL, ↓reduceIte] at h8'
    exact h8'
  have hBaseKeep01 : ∀ k r1, baseRows.lookup k = some r1 → ∃ r2, baseRows'.lookup k = some r2 ∧ r2 0 = r1 0 ∧ r2 1 = r1 1 := by
    intro k r1 hlk
    have h1 : ∃ r1', baseRows1.lookup k = some r1' ∧ r1' 0 = r1 0 ∧ r1' 1 = r1 1 := by
      by_cases hk : k = b
      · subst hk; exact ⟨_, hB1Self r1 hlk, by simp, by simp⟩
      · exact ⟨r1, (hB1Other k hk).trans hlk, rfl, rfl⟩
    obtain ⟨r1', hlk1, h0, h1⟩ := h1
    have hmem' : k ∈ baseRows'.keys := by rw [hdeltaL.keys_eq]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk1)
    obtain ⟨r2, hlk2⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem'))
    have hf := hdeltaL.fields_keep k r1' r2 hlk1 hlk2
    exact ⟨r2, hlk2, hf.1.trans h0, hf.2.1.trans h1⟩
  have hSurvTop : ∀ eOld q, (eOld, q) ∈ A ++ B → above (t.handleOf q) = none →
      ∃ row, baseRows'.lookup (t.handleOf q) = some row ∧ row 8 = .ptr eOld := by
    intro eOld q hmem habQ
    have hmemE : (eOld, q) ∈ entries := by
      rw [hsplit]; rcases List.mem_append.mp hmem with hA | hB
      · exact List.mem_append_left _ hA
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)
    have hndE : (entries.map Prod.snd).Nodup := by rw [hEntries]; exact upperChain_nodup' _
    have hqNeP : q ≠ p := by
      intro eq; subst eq
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hndE
      rcases List.mem_append.mp hmem with hA | hB
      · exact hndE.2.2 q (List.mem_map.mpr ⟨(eOld, q), hA, rfl⟩) q List.mem_cons_self rfl
      · exact (List.nodup_cons.mp hndE.2.1).1 (List.mem_map.mpr ⟨(eOld, q), hB, rfl⟩)
    have hqV : q ∈ vertexFinset (l.pts ∪ r.pts) :=
      mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ List.mem_map_of_mem (f := Prod.snd) hmemE))
    have hqVT : q ∈ vertexFinset t.pts := by simpa [t, TNode.pts_fork] using hqV
    have hbqNeB : t.handleOf q ≠ b := fun eq => hqNeP (hv.handleOf_injOn hqVT hpVisT (eq.trans hbEq))
    have hfindQ := fork_entries_find_eq hv hEntries hmemE
    have hmQ := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp hqVT))
    obtain ⟨row0, hlk0, _, _, _, _, _, h80⟩ := hsb _ hmQ
    have hrow08 : row0 8 = .ptr eOld := by
      have := h80 habQ
      dsimp only [t] at this
      rw [hfindQ] at this; exact this
    have hlk1 : baseRows1.lookup (t.handleOf q) = some row0 := (hB1Other _ hbqNeB).trans hlk0
    have hmem' : t.handleOf q ∈ baseRows'.keys := by
      rw [hdeltaL.keys_eq]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk1)
    obtain ⟨row', hlk'⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem'))
    refine ⟨row', hlk', ?_⟩
    by_cases hqL : t.handleOf q ∈ l.addrs
    · have habNe : Function.update (fun x => if x ∈ l.addrs then
          (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none (t.handleOf q) ≠ none := by
        rw [Function.update_of_ne hbqNeB]; dsimp only [t] at hqL hfindQ ⊢; simp [hqL, hfindQ]
      exact ((hdeltaL.fields_keep _ row0 row' hlk1 hlk').2.2.2.2.2.2.2 habNe).trans hrow08
    · have hsame := (hdeltaL.outside _ hqL).trans hlk1
      obtain rfl := Option.some.inj (hlk'.symm.trans hsame)
      exact hrow08
  have hRetPkt : Packet10 (TNode.forkDir l' r) retRows (optPtr lAddrs.head?) (newlyVisible l.pts l'.pts) lAddrs := by
    refine packet10_congr_dir (hret2 ▸ hretPkt0) fun q hq => ?_
    have hqV : q ∈ vertexFinset l'.pts := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
    simp only [TNode.forkDir, nodeDir, hqV, ↓reduceIte]
  have hremUnion : TNode.TRemoval live (.fork l r dir loc phiM ownM) (.fork l' r dir loc phiM ownM) p :=
    TNode.TRemoval.union (d := false) hremL (fun m => hpNotR (visible_in_child subset_union_right m hpVis))
  have hSavedPkt' : Packet10 (TNode.forkDir l' r) savedPendRows (optPtr savedPendAddrs.head?) savedPendPts savedPendAddrs := by
    refine packet10_congr_dir hSavedPkt fun q hq => ?_
    obtain ⟨hqV, hqNe⟩ := hSavedVis q hq
    have hqVT : q ∈ vertexFinset t.pts := by simpa [t, TNode.pts_fork] using hqV
    obtain ⟨_, hEq⟩ := TRemoval.handleOf_eq hv hremUnion hqVT hqNe
    have hqV' : q ∈ vertexFinset (l'.pts ∪ r.pts) := by
      have hqCh : q ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp hqV)
      have hEnt' : (A ++ (eU, p) :: B).map Prod.snd = UpperChain (l.pts ∪ r.pts) := hsplit ▸ hEntries
      simp only [List.map_append, List.map_cons] at hEnt'
      have hsp := hremUnion.splice (by simpa [TNode.pts_fork] using hEnt'.symm)
      rw [← hEnt'] at hqCh
      have hqIn : q ∈ UpperChain (l'.pts ∪ r.pts) := by
        simpa [TNode.pts_fork] using (by
          rw [hsp]; simp only [List.mem_append, List.mem_cons] at hqCh ⊢
          rcases hqCh with hA | rfl | hB
          · exact .inl (.inl hA)
          · exact (hqNe rfl).elim
          · exact .inr hB : q ∈ UpperChain (TNode.fork l' r dir loc phiM ownM).pts)
      exact mem_vertexFinset.mpr (mem_upperChain.mp hqIn)
    have hfd' : (TNode.forkDir l' r).base q = (TNode.fork l' r dir loc phiM ownM).handleOf q := by
      by_cases hql : q ∈ vertexFinset l'.pts
      · simp only [TNode.forkDir, hql, ↓reduceIte]
        have hmL' := TNode.handleOf_mem (t := l') (upperVertices_subset _ (mem_vertexFinset.mp hql))
        have hmT' := TNode.handleOf_mem (t := .fork l' r dir loc phiM ownM) ((TNode.pts_fork ..) ▸ mem_union_left _ (upperVertices_subset _ (mem_vertexFinset.mp hql)))
        have hmT : (l'.handleOf q, q) ∈ (TNode.fork l' r dir loc phiM ownM).elems := mem_union_left _ hmL'
        exact hv.visible_unique hqVT (hremUnion.subset hmT) (hremUnion.subset hmT')
      · simp only [TNode.forkDir, hql, ↓reduceIte]
        have hqr : q ∈ vertexFinset r.pts := by
          rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hqV')) with h1 | h2
          · exact (hql (visible_in_child subset_union_left h1 hqV')).elim
          · exact visible_in_child subset_union_right h2 hqV'
        have hmR := TNode.handleOf_mem (t := r) (upperVertices_subset _ (mem_vertexFinset.mp hqr))
        have hmT' := TNode.handleOf_mem (t := .fork l' r dir loc phiM ownM) ((TNode.pts_fork ..) ▸ mem_union_right _ (upperVertices_subset _ (mem_vertexFinset.mp hqr)))
        have hmT : (r.handleOf q, q) ∈ (TNode.fork l' r dir loc phiM ownM).elems := mem_union_right _ hmR
        exact hv.visible_unique hqVT (hremUnion.subset hmT) (hremUnion.subset hmT')
    exact hfd'.trans hEq
  have hdisL'Rest : lh'.Disjoint restTh := fun k ha hb => hdisL'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb))))
  have hdisL'P : lh'.Disjoint savedPendRows := fun k ha hb => hdisL'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
  have hdisL'F1 : lh'.Disjoint frame1 := fun k ha hb => hdisL'CF k ha (Finmap.mem_union.mpr (.inr hb))
  have hdisRetRest : retRows.Disjoint restTh := fun k ha hb => hdisRetCF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb))))
  have hdisRetP : retRows.Disjoint savedPendRows := fun k ha hb => hdisRetCF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
  have hdisRetF1 : retRows.Disjoint frame1 := fun k ha hb => hdisRetCF k ha (Finmap.mem_union.mpr (.inr hb))
  have hdisB'Rest : baseRows'.Disjoint restTh := fun k ha hb => hdisB'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb))))
  have hdisB'P : baseRows'.Disjoint savedPendRows := fun k ha hb => hdisB'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
  have hdisB'F1 : baseRows'.Disjoint frame1 := fun k ha hb => hdisB'CF k ha (Finmap.mem_union.mpr (.inr hb))
  have hDisL'R : lh'.Disjoint rh := fun k ha hb => hdisL'Rest k ha (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr (hrh1Eq ▸ hb)))))
  have hDisML' : ownM.Disjoint lh' := fun k ha hb => hdisL'Rest k hb (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ha))))))
  have hDisE1L' : entryRows1.Disjoint lh' := fun k ha hb => hdisL'Rest k hb (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl ha))))))
  have hNotIn' : forkNode ∉ entryRows1 ∪ ownM ∪ lh' ∪ rh := by
    intro hm; simp only [Finmap.mem_union] at hm
    rcases hm with ((he | hown) | hl_) | hr_
    · exact hforkNotRest (by simp [Finmap.mem_union, he])
    · exact hforkNotRest (by simp [Finmap.mem_union, hown])
    · exact hdisL'Rest forkNode hl_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hforkNotRest (by simp [Finmap.mem_union, hrh1Eq ▸ hr_])
  let th1' : Rows 10 := (entryRows1 ∪ ownM ∪ lh' ∪ rh).insert forkNode fRow
  have hth1'Decomp : th1' = lh' ∪ restTh := by
    have h := th_decomp_left (fRow := fRow) hDisE1L' hDisML' hDisL'R hNotIn'
    simpa [th1', restTh, hrh1Eq] using h
  have hdisT1'R : th1'.Disjoint retRows := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisL'Ret, hdisRetRest.symm⟩
  have hdisT1'P : th1'.Disjoint savedPendRows := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisL'P, hdisRestP⟩
  have hdisT1'B' : th1'.Disjoint baseRows' := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisL'B', hdisB'Rest.symm⟩
  have hdisT1'F1 : th1'.Disjoint frame1 := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisL'F1, hdisRestF1⟩
  have hdisT1'F : th1'.Disjoint frame := fun k ha hb => hdisT1'F1 k ha (Finmap.mem_insert.mpr (.inr hb))
  have hdisRetF : retRows.Disjoint frame := fun k ha hb => hdisRetF1 k ha (Finmap.mem_insert.mpr (.inr hb))
  have hdisB'F : baseRows'.Disjoint frame := fun k ha hb => hdisB'F1 k ha (Finmap.mem_insert.mpr (.inr hb))
  have hfrFresh' : frAddr ∉ (th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys := by
    intro hm; simp only [Finmap.keys_union, Finset.mem_union, Finmap.mem_keys] at hm
    rcases hm with (((ht_ | hr_) | hp_) | hb_) | hf_
    · exact hdisT1'F1 frAddr ht_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hdisRetF1 frAddr hr_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hdisPF1 frAddr hp_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hdisB'F1 frAddr hb_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hfrNotF hf_
  have hheap2' : s2.heap = th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame1 :=
    (hheap2.trans (heap_from_child_frame hdisRetRest hdisB'Rest hdisB'P)).trans (by rw [← hth1'Decomp])
  obtain ⟨t_st, ownM', _e', _lh'', _rh'', th', pendRows', baseRows'', loc', phiM', wRep,
      segList, rawAddrs, head', topIn', leafMap', hrunRep, hphiRep, hheap3,
      hdisT'P, hdisT'B'', hdisT'F, hdisP'B'', hdisP'F, hdisB''F, hvT', hremT',
      hrT', hsbT', htopKeep', hB''Keys, hB''Out, hB''In, hsegMap, hpendKeys', hpendNd',
      hpendPkt', hmode3, hstk3, hnode3, hout3, hnil3, hdone3⟩ :=
    returnFork_step M (live := live) (isProper := isProper) (l' := l') (r' := r) (_leafL := leafL) (_leafR := leafR)
      hv (hsplit ▸ hEntries) hbEq (hsplit ▸ hDllOld) hE1Keys hE1Other hE1Self hvL' hrv
      (by simp only [hside, ↓reduceIte]; exact ⟨hremL, trivial⟩) (by simp only [hside, ↓reduceIte]) hdisV'
      (by rw [← hsplit]; exact hL') hR' htopLKeep (fun _ _ _ => rfl) hAbOrig habB
      (by rw [← hsplit]; exact hsbL') hsbR' hSurvTop hBaseB_full hBaseKeep01
      hRetPkt hretKeys hretNd hSavedPkt' hSavedKeys hSavedNd
      hDisL'R hDisML' hDisMR hDisE1L' (hrh1Eq ▸ hDisE1R1) hDisE1M hNotIn' rfl
      hdisT1'R hdisT1'P hdisT1'B' hdisT1'F hdisRetP hdisRetB' hdisRetF hdisB'P.symm hdisPF hdisB'F
      hfrFresh' hheap2' hmode2 (hstk2.trans hstk1) hret2 hnil2 hdone2
  have hownM'Card : ownM'.keys.card ≤ M.C * (1 + (UpperChain l'.pts).length + (UpperChain r.pts).length) := by
    simpa [inputsAt] using M.live_space hvT'.2.2.2.2
  have hs0Eq : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card - ownM.keys.card =
      1 + entryRows.keys.card + lh'.keys.card + rh.keys.card + (newlyVisible l.pts l'.pts).length +
        savedPendRows.keys.card + baseRows.keys.card + frame.keys.card := by
    have hth1'Card : th1'.keys.card = 1 + entryRows.keys.card + ownM.keys.card + lh'.keys.card + rh.keys.card := by
      rw [hth1'Decomp, rows_union_card hdisL'Rest, keys_insert_eq,
        Finset.card_insert_of_notMem (fun m => hforkNotRest (Finmap.mem_keys.mp m)),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hDisE1R1, hDisMR1⟩),
        rows_union_card hDisE1M, hE1Keys, hR1Keys]; omega
    have hu1 : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint frame :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'F, hdisRetF⟩, hdisPF⟩, hdisB'F⟩
    have hu2 : (th1' ∪ retRows ∪ savedPendRows).Disjoint baseRows' :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'B', hdisRetB'⟩, hdisB'P.symm⟩
    have hu3 : (th1' ∪ retRows).Disjoint savedPendRows :=
      rows_disjoint_union_left.mpr ⟨hdisT1'P, hdisRetP⟩
    have hretLen : retRows.keys.card = (newlyVisible l.pts l'.pts).length := by
      rw [hretKeys, List.toFinset_card_of_nodup hretNd, ← packet10_length hretPkt0]
    rw [rows_union_card hu1, rows_union_card hu2, rows_union_card hu3, rows_union_card hdisT1'R,
      hth1'Card, hretLen, hdeltaL.keys_eq, hB1Keys]; omega
  have hs2Sz : s2.size = (1 + entryRows.keys.card + lh'.keys.card + rh.keys.card + (newlyVisible l.pts l'.pts).length +
      savedPendRows.keys.card + baseRows.keys.card + frame.keys.card) + ownM.keys.card + 1 := by
    have hu : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint frame1 :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'F1, hdisRetF1⟩, hdisPF1⟩, hdisB'F1⟩
    have hu' : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint frame :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'F, hdisRetF⟩, hdisPF⟩, hdisB'F⟩
    change s2.heap.keys.card = _
    rw [hheap2', rows_union_card hu, hfrCard]
    have hownLe : ownM.keys.card ≤ (th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card := by
      rw [rows_union_card hu']
      have : ownM.keys.card ≤ th1'.keys.card := Finset.card_le_card fun k hk => by
        rw [hth1'Decomp, Finmap.keys_union, keys_insert_eq]; simp [Finmap.keys_union, hk]
      have hu2 : (th1' ∪ retRows ∪ savedPendRows).Disjoint baseRows' :=
        rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'B', hdisRetB'⟩, hdisB'P.symm⟩
      have hu3 : (th1' ∪ retRows).Disjoint savedPendRows :=
        rows_disjoint_union_left.mpr ⟨hdisT1'P, hdisRetP⟩
      rw [rows_union_card hu2, rows_union_card hu3, rows_union_card hdisT1'R]; omega
    rw [rows_union_card hu'] at hs0Eq hownLe; omega
  have hPeakRep : max s2.size
      (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + (newlyVisible l.pts l'.pts).length) +
            ((th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card - ownM.keys.card))
           ((th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card - ownM.keys.card +
            ownM'.keys.card - lAddrs.length + 2 * (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length)) ≤ P_cap := by
    have hlAddrsEq : lAddrs.length = (newlyVisible l.pts l'.pts).length := (packet10_length hretPkt0).symm
    rw [hs0Eq, hs2Sz, hlAddrsEq]
    exact hCapRet l' ownM' lh' (newlyVisible l.pts l'.pts).length
      (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length
      hsubFormL' hvL' hfitsL' rfl rfl hL'.card_eq hownM'Card
  have hrunRep' : LoopRunsTo (engine M) s2 t_st (wRep + 7 * (newlyVisible l.pts l'.pts).length +
      65 * (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length + 125) P_cap := by
    have hlAddrsEq : lAddrs.length = (newlyVisible l.pts l'.pts).length := (packet10_length hretPkt0).symm
    have hrunRep1 := hrunRep.mono le_rfl hPeakRep
    rw [hlAddrsEq] at hrunRep1
    exact hrunRep1
  have hcred := fork_raw_credit_bound M (fc := fl) (d := false) (c := l) (c' := l') (sib := r)
    (wPre := 75) (wChild := wChild) (wRep := wRep) hv hremT'
    (by simpa [TNode.forkAt, TNode.pts_fork] using hpChain) le_rfl hphiL
    (by simpa [TNode.forkAt, TNode.pts_fork] using hphiRep)
  have hdeltaFull : BaseDelta t (.fork l' r dir loc' phiM' ownM') above baseRows baseRows'' := by
    refine ⟨hB''Keys.trans (hdeltaL.keys_eq.trans hB1Keys), ?_, ?_, ?_⟩
    · intro k hkNot
      have hkNotL : k ∉ l.addrs := fun m => hkNot (by dsimp only [t]; rw [TNode.addrs_fork]; exact mem_union_left _ m)
      have hkNeB : k ≠ b := fun eq => hkNotL (eq ▸ hbInL)
      have hkNotR : k ∉ (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).map (TNode.forkDir l' r).base := by
        intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        have hqV' : q ∈ vertexFinset (l'.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
        have hfd := hvT'.forkDir_eq_handleOf hqV'
        change (TNode.forkDir l' r).base q = (TNode.fork l' r dir loc' phiM' ownM').handleOf q at hfd
        rw [hfd] at hkNot
        exact hkNot (hremT'.addrs_subset (mem_image_of_mem Prod.fst (TNode.handleOf_mem ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hqV')))))
      exact (hB''Out k hkNotR).trans ((hdeltaL.outside k hkNotL).trans (hB1Other k hkNeB))
    · intro k r0 r2 hlk0 hlk2
      have hmem1 : k ∈ baseRows1.keys := by rw [hB1Keys]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk0)
      obtain ⟨r1, hlk1⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem1))
      have hmem' : k ∈ baseRows'.keys := by rw [hdeltaL.keys_eq]; exact hmem1
      obtain ⟨r1', hlk1'⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem'))
      have h01 : r1 0 = r0 0 ∧ r1 1 = r0 1 ∧ r1 2 = r0 2 ∧ r1 3 = r0 3 ∧ r1 4 = r0 4 ∧ r1 5 = r0 5 ∧ r1 9 = r0 9 ∧
          (above k ≠ none → r1 8 = r0 8) := by
        by_cases hk : k = b
        · subst hk
          obtain rfl := Option.some.inj (hlk1.symm.trans (hB1Self r0 hlk0))
          exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun h => (h habB).elim⟩
        · obtain rfl := Option.some.inj (hlk1.symm.trans ((hB1Other k hk).trans hlk0))
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      have h11' := hdeltaL.fields_keep k r1 r1' hlk1 hlk1'
      have h1'2 : r2 0 = r1' 0 ∧ r2 1 = r1' 1 ∧ r2 2 = r1' 2 ∧ r2 3 = r1' 3 ∧ r2 4 = r1' 4 ∧ r2 5 = r1' 5 ∧ r2 9 = r1' 9 ∧
          (above k ≠ none → r2 8 = r1' 8) := by
        by_cases hmR : k ∈ (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).map (TNode.forkDir l' r).base
        · obtain ⟨q, hq, hqK⟩ := List.mem_map.mp hmR
          have hqInSeg : ∃ e, (e, q) ∈ segList := by
            have : q ∈ segList.map Prod.snd := hsegMap ▸ hq
            obtain ⟨⟨e, q'⟩, hm, rfl⟩ := List.mem_map.mp this
            exact ⟨e, hm⟩
          obtain ⟨e, heSeg⟩ := hqInSeg
          have hupd := hB''In e q heSeg r1' (hqK.symm ▸ hlk1')
          rw [hqK] at hupd
          obtain rfl := Option.some.inj (hlk2.symm.trans hupd)
          have habK : above k = none := by
            by_contra habNe
            obtain ⟨q0, hq0V, hq0Eq⟩ := hAbOrig k habNe
            have hqV' : q ∈ vertexFinset (l'.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
            have hfd := hvT'.forkDir_eq_handleOf hqV'
            change (TNode.forkDir l' r).base q = (TNode.fork l' r dir loc' phiM' ownM').handleOf q at hfd
            have hqMem := hremT'.subset (TNode.handleOf_mem (t := .fork l' r dir loc' phiM' ownM') ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hqV')))
            have hq0Mem := TNode.handleOf_mem (t := t) ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hq0V))
            have hEqAddr : (TNode.fork l' r dir loc' phiM' ownM').handleOf q = t.handleOf q0 := (hfd.symm.trans hqK).trans hq0Eq.symm
            have hqEq0 : q = q0 := congrArg Prod.snd (hv.addr_unique hqMem hq0Mem hEqAddr)
            have hqNotOld : q ∉ UpperChain (l.pts ∪ r.pts) := by simpa using (List.mem_filter.mp hq).2
            exact hqNotOld (hqEq0 ▸ mem_upperChain.mpr (mem_vertexFinset.mp hq0V))
          exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun h => (h habK).elim⟩
        · obtain rfl := Option.some.inj (hlk2.symm.trans ((hB''Out k hmR).trans hlk1'))
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      refine ⟨h1'2.1.trans (h11'.1.trans h01.1), h1'2.2.1.trans (h11'.2.1.trans h01.2.1),
        h1'2.2.2.1.trans (h11'.2.2.1.trans h01.2.2.1), h1'2.2.2.2.1.trans (h11'.2.2.2.1.trans h01.2.2.2.1),
        h1'2.2.2.2.2.1.trans (h11'.2.2.2.2.1.trans h01.2.2.2.2.1), h1'2.2.2.2.2.2.1.trans (h11'.2.2.2.2.2.1.trans h01.2.2.2.2.2.1),
        h1'2.2.2.2.2.2.2.1.trans (h11'.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1), fun habNe => ?_⟩
      have hkNeB : k ≠ b := fun eq => habNe (eq ▸ habB)
      have h8_1' : r1' 8 = r1 8 := by
        by_cases hkL : k ∈ l.addrs
        · obtain ⟨q0, hq0V, hq0Eq⟩ := hAbOrig k habNe
          obtain ⟨a0, ha0Mem⟩ := hEntryAddr q0 (mem_upperChain.mpr (mem_vertexFinset.mp hq0V))
          have hfind0 := fork_entries_find_eq hv hEntries ha0Mem
          have habLNe : Function.update (fun x => if x ∈ l.addrs then
              (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none k ≠ none := by
            simp only [Function.update_of_ne hkNeB, hkL, ↓reduceIte]; rw [← hq0Eq, hfind0]; simp
          exact h11'.2.2.2.2.2.2.2 habLNe
        · obtain rfl := Option.some.inj (hlk1'.symm.trans ((hdeltaL.outside k hkL).trans hlk1))
          rfl
      exact (h1'2.2.2.2.2.2.2.2 habNe).trans (h8_1'.trans (h01.2.2.2.2.2.2.2 habNe))
    · intro k hkIn hkNotIn
      have hkL : k ∈ l.addrs := by
        dsimp only [t] at hkIn
        rw [TNode.addrs_fork, mem_union] at hkIn hkNotIn
        exact hkIn.resolve_right fun hr => hkNotIn (.inr hr)
      have hkNotL' : k ∉ l'.addrs := fun m => hkNotIn ((TNode.addrs_fork ..) ▸ mem_union_left _ m)
      obtain ⟨row', hlk', h6, h7, h8⟩ := hdeltaL.removed_nil k hkL hkNotL'
      have hkNotR : k ∉ (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).map (TNode.forkDir l' r).base := by
        intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        have hqV' : q ∈ vertexFinset (l'.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
        have hfd := hvT'.forkDir_eq_handleOf hqV'
        change (TNode.forkDir l' r).base q = (TNode.fork l' r dir loc' phiM' ownM').handleOf q at hfd
        rw [hfd] at hkNotIn
        exact hkNotIn (mem_image_of_mem Prod.fst (TNode.handleOf_mem ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hqV'))))
      exact ⟨row', (hB''Out k hkNotR).trans hlk', h6, h7, h8⟩
  have hpendNodeDir : Packet10 (nodeDir (.fork l' r dir loc' phiM' ownM')) pendRows' (t_st.reg (rPend M))
      (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts) ++ savedPendPts) (rawAddrs ++ savedPendAddrs) := by
    refine packet10_congr_dir hpendPkt' fun q hq => ?_
    have hqV' : q ∈ vertexFinset (l'.pts ∪ r.pts) := by
      rcases List.mem_append.mp hq with hR | hS
      · exact mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hR).1)
      · obtain ⟨hqV, hqNe⟩ := hSavedVis q hS
        have hqCh : q ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp hqV)
        have hEnt' : (A ++ (eU, p) :: B).map Prod.snd = UpperChain (l.pts ∪ r.pts) := hsplit ▸ hEntries
        simp only [List.map_append, List.map_cons] at hEnt'
        have hsp := hremT'.splice (by simpa [TNode.pts_fork] using hEnt'.symm)
        rw [← hEnt'] at hqCh
        have hqIn : q ∈ UpperChain (l'.pts ∪ r.pts) := by
          simpa [TNode.pts_fork] using (by
            rw [hsp]; simp only [List.mem_append, List.mem_cons] at hqCh ⊢
            rcases hqCh with hA | rfl | hB
            · exact .inl (.inl hA)
            · exact (hqNe rfl).elim
            · exact .inr hB : q ∈ UpperChain (TNode.fork l' r dir loc' phiM' ownM').pts)
        exact mem_vertexFinset.mpr (mem_upperChain.mp hqIn)
    exact (hvT'.forkDir_eq_handleOf hqV').symm
  refine ⟨t_st, l', r, loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
    rawAddrs, wChild + (wRep + 7 * (newlyVisible l.pts l'.pts).length +
      65 * (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length + 125),
    (hrunL'.trans hrunRep').mono le_rfl (by simp),
    by
      simp only [TNode.forkAt, Bool.false_eq_true, ↓reduceIte] at hcred
      dsimp only [t]
      rw [TNode.pts_fork, TNode.pts_fork] at hcred ⊢
      push_cast at hcred ⊢
      linarith,
    hheap3, hdisT'P, hdisT'B'', hdisT'F, hdisP'B'', hdisP'F, hdisB''F, hvT',
    ⟨hremL, hsubFormL', rfl⟩, hfitsL', hfitsR,
    (TreeClean.fork_after_left (dir := dir) (loc := loc') (phi := phiM') (own := ownM') hdisV (hlinj.disjoint_livePts hdisA)
      hdLR hdRL hremL.subset hnewLiveL hcleanL' hcleanR).2,
    TRemoval.liveInj hlinj hremT', hremT',
    hrT', hsbT', hdeltaFull,
    fun q hq hne => by rw [← hsplit] at htopKeep'; exact htopKeep' q (by simpa [t, TNode.pts_fork] using hq) hne,
    hpendKeys', hpendNd', by simpa [t, TNode.pts_fork] using hpendNodeDir,
    hmode3, hstk3, hnode3, hout3, hnil3, hdone3⟩

private theorem fork_raw_after_push_right (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {capR : TNode M → ℕ → ℕ → ℕ}
    {l r : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode leftNode rightNode eU b frAddr : ℕ}
    {above topL topR : ℕ → Option ℕ}
    {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR headOpt : Option ℕ}
    {lh rh lh1 rh1 entryRows entryRows1 savedPendRows baseRows baseRows1 frame : Rows 10}
    {entries : List (ℕ × Point)} {p : Point}
    {savedPendPts : List Point} {savedPendAddrs : List ℕ}
    {parentStk savedOut : Word} {P_cap : ℕ}
    (hsideT : decide (p ∈ vertexFinset r.pts) = true)
    (hChildR : ChildCapSpec M fr live capR)
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfitsL : TNode.Fits fl true l) (hfitsR : TNode.Fits fr true r)
    (hclean : TreeClean live (.fork l r dir loc phiM ownM))
    (hlinj : LiveInj live (.fork l r dir loc phiM ownM))
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts), ∃ a, (a, q) ∈ entries)
    (hDllOld : DLL (fun q n p_ =>
      let b_ := (TNode.fork l r dir loc phiM ownM).handleOf q
      let sd := decide (q ∈ vertexFinset r.pts)
      let bel := if sd then topR b_ else topL b_
      locEntryRow b_ n p_ (loc.locate q) forkNode sd bel (above b_)) entryRows none headOpt entries)
    (hL : TreeRep M fl l leftNode
      (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none)
      topL leafL headL lh)
    (_hR : TreeRep M fr r rightNode
      (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none)
      topR leafR headR rh)
    (hAbOrig : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (l.pts ∪ r.pts),
      (TNode.fork l r dir loc phiM ownM).handleOf q = b_)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above
      (fun b_ => match entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b_) with
        | some eq_ => some eq_.1 | none => if b_ ∈ l.addrs then topL b_ else topR b_)
      (fun b_ => if b_ ∈ l.addrs then leafL b_ else leafR b_) baseRows)
    (heMem : (eU, p) ∈ entries) (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf p)
    (habB : above b = none)
    (hE1Keys : entryRows1.keys = entryRows.keys)
    (hE1Other : ∀ k, k ≠ eU → entryRows1.lookup k = entryRows.lookup k)
    (hE1Self : ∀ row, entryRows.lookup eU = some row → entryRows1.lookup eU = some (Function.update row 6 .nil))
    (hlh1Eq : lh1 = lh)
    (hR1 : TreeRep M fr r rightNode (Function.update (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topR leafR headR rh1)
    (hL1Keys : lh1.keys = lh.keys) (hR1Keys : rh1.keys = rh.keys)
    (hB1Keys : baseRows1.keys = baseRows.keys)
    (hB1Other : ∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k)
    (hB1Self : ∀ bRow, baseRows.lookup b = some bRow → baseRows1.lookup b = some (Function.update bRow 8 (optPtr (topR b))))
    (hSavedPkt : Packet10 (nodeDir (.fork l r dir loc phiM ownM)) savedPendRows
      (optPtr savedPendAddrs.head?) savedPendPts savedPendAddrs)
    (hSavedVis : ∀ q ∈ savedPendPts, q ∈ vertexFinset (l.pts ∪ r.pts) ∧ q ≠ p)
    (hSavedKeys : savedPendRows.keys = savedPendAddrs.toFinset) (hSavedNd : savedPendAddrs.Nodup)
    (hDisLR : lh.Disjoint rh) (hDisML : ownM.Disjoint lh) (hDisMR : ownM.Disjoint rh)
    (hDisEL : entryRows.Disjoint lh) (hDisER : entryRows.Disjoint rh) (hDisEM : entryRows.Disjoint ownM)
    (hNotIn : forkNode ∉ entryRows ∪ ownM ∪ lh ∪ rh)
    {th1 : Rows 10}
    (hth1Eq : th1 = (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode
      (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir))
    (hdisT1P : th1.Disjoint savedPendRows) (hdisT1B : th1.Disjoint baseRows1) (hdisT1F : th1.Disjoint frame)
    (hdisPB : savedPendRows.Disjoint baseRows1) (hdisPF : savedPendRows.Disjoint frame) (hdisBF : baseRows1.Disjoint frame)
    (hfrFresh : frAddr ∉ (th1 ∪ savedPendRows ∪ baseRows1 ∪ frame).keys)
    {s1 : Store (Regs M) 10}
    (hheap1 : s1.heap = th1 ∪ savedPendRows ∪ baseRows1 ∪ frame.insert frAddr
      (waitForkRow parentStk forkNode eU (optPtr savedPendAddrs.head?) savedOut))
    (hmode1 : s1.reg (rMode M) = .scalar 0) (hstk1 : s1.reg (rStk M) = .ptr frAddr)
    (hnode1 : s1.reg (rNode M) = .ptr rightNode)
    (hbase1 : s1.reg (rBase M) = .ptr b)
    (hloc1 : s1.reg (rLoc M) = optPtr (topR b))
    (hnil1 : s1.reg (rNil M) = .nil) (hdone1 : s1.reg (rDone M) = .scalar 5)
    (hCapChild : capR r baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + lh.keys.card) + savedPendRows.keys.card + frame.keys.card + 1) ≤ P_cap)
    (hCapRet : ∀ (r' : TNode M) (ownM' rh' : Rows 10) (L_len R_len : ℕ),
      SubForm fr r' r → r'.Valid M → TNode.Fits fr true r' →
      L_len = (newlyVisible r.pts r'.pts).length →
      R_len = (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length →
      rh'.keys.card = r'.nodes + r'.entries + r'.mergerSpace →
      ownM'.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r'.pts).length) →
      let base0 := 1 + entryRows.keys.card + lh.keys.card + rh'.keys.card + L_len + savedPendRows.keys.card + baseRows.keys.card + frame.keys.card
      max (base0 + ownM.keys.card + 1)
        (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L_len) + base0)
             (base0 + ownM'.keys.card - L_len + 2 * R_len)) ≤ P_cap) :
    let t := TNode.fork l r dir loc phiM ownM
    ∃ (t_st : Store (Regs M) 10) (l' r' : TNode M) (loc' : LocatorTable)
      (phiM' : ℕ) (ownM' th' pendRows' baseRows'' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (head' : Option ℕ)
      (rawAddrs : List ℕ) (wStep : ℕ),
      let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
      let R := newlyVisible t.pts t'.pts
      LoopRunsTo (engine M) s1 t_st wStep P_cap ∧
      ((wStep + 75 + treePhi M live t') : ℤ) + (unitWeight M : ℤ) * (15 * liveCount (t'.liveAt live) R + 20) ≤
        (treePhi M live t : ℤ) + (unitWeight M : ℤ) * (17 * deadCount (t'.liveAt live) R) ∧
      t_st.heap = th' ∪ pendRows' ∪ baseRows'' ∪ frame ∧
      th'.Disjoint pendRows' ∧ th'.Disjoint baseRows'' ∧ th'.Disjoint frame ∧
      pendRows'.Disjoint baseRows'' ∧ pendRows'.Disjoint frame ∧ baseRows''.Disjoint frame ∧
      t'.Valid M ∧
      (TNode.TRemoval live r r' p ∧ SubForm fr r' r ∧ l' = l) ∧
      TNode.Fits fl true l' ∧ TNode.Fits fr true r' ∧
      TreeClean live t' ∧ LiveInj live t' ∧
      TNode.TRemoval live t t' p ∧
      TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
      SubBase live t' above topIn' leafMap' baseRows'' ∧
      BaseDelta t t' above baseRows baseRows'' ∧
      (∀ q ∈ vertexFinset t.pts, q ≠ p → topIn' (t'.handleOf q) =
        ((entries.find? (fun eq_ => t.handleOf eq_.2 == t.handleOf q)).map Prod.fst)) ∧
      pendRows'.keys = (rawAddrs ++ savedPendAddrs).toFinset ∧ (rawAddrs ++ savedPendAddrs).Nodup ∧
      Packet10 (nodeDir t') pendRows' (t_st.reg (rPend M)) (R ++ savedPendPts) (rawAddrs ++ savedPendAddrs) ∧
      t_st.reg (rMode M) = .scalar 2 ∧ t_st.reg (rStk M) = parentStk ∧ t_st.reg (rNode M) = .ptr forkNode ∧
      t_st.reg (rOut M) = savedOut ∧ t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  intro t
  have ⟨hlv, hrv, hdisA, hdisV, _⟩ := hv
  have ⟨hcleanL, hcleanR, hdLR, hdRL⟩ := hclean
  have hpChain : p ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem (f := Prod.snd) heMem
  have hpVis : p ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hpChain)
  obtain ⟨A, B, eU', hsplit, hfindEq⟩ := TreeRep.fork_split_entry hv hEntries hEntryAddr hpChain
  have heU_eq : eU' = eU := by
    have h1 := fork_entries_find_eq hv hEntries heMem
    rw [h1] at hfindEq
    exact (Prod.mk.inj (Option.some.inj hfindEq)).1.symm
  rw [heU_eq] at hsplit
  have hpVisT : p ∈ vertexFinset t.pts := by simpa [t, TNode.pts_fork] using hpVis
  have hBaseB_full : ∃ bRow, baseRows.lookup b = some bRow ∧ bRow 0 = .scalar p.1 ∧ bRow 1 = .scalar p.2 := by
    have hm := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp hpVisT))
    rw [← hbEq] at hm
    obtain ⟨row, hlk, h0, h1, _⟩ := hsb (b, p) hm
    exact ⟨row, hlk, h0, h1⟩
  have hDisE1L1 : entryRows1.Disjoint lh1 := fun k ha hb =>
    hDisEL k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisE1R1 : entryRows1.Disjoint rh1 := fun k ha hb =>
    hDisER k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisE1M : entryRows1.Disjoint ownM := fun k ha hb =>
    hDisEM k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) hb
  have hDisML1 : ownM.Disjoint lh1 := fun k ha hb =>
    hDisML k ha (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisMR1 : ownM.Disjoint rh1 := fun k ha hb =>
    hDisMR k ha (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hb))
  have hDisL1R1 : lh1.Disjoint rh1 := fun k ha hb =>
    hDisLR k (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hb))
  have hNotIn1 : forkNode ∉ entryRows1 ∪ ownM ∪ lh1 ∪ rh1 := by
    intro hm
    apply hNotIn
    simp only [Finmap.mem_union] at hm ⊢
    rcases hm with ((he | hown) | hl_) | hr_
    · exact .inl (.inl (.inl (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr he))))
    · exact .inl (.inl (.inr hown))
    · exact .inl (.inr (Finmap.mem_keys.mp (hL1Keys ▸ Finmap.mem_keys.mpr hl_)))
    · exact .inr (Finmap.mem_keys.mp (hR1Keys ▸ Finmap.mem_keys.mpr hr_))
  let fRow := forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir
  let frame1 := frame.insert frAddr (waitForkRow parentStk forkNode eU (optPtr savedPendAddrs.head?) savedOut)
  have hfrNotT1 : frAddr ∉ th1 := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hfrNotP : frAddr ∉ savedPendRows := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hfrNotB1 : frAddr ∉ baseRows1 := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hfrNotF : frAddr ∉ frame := fun m => hfrFresh (by simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
  have hdisT1F1 : th1.Disjoint frame1 := fun k ha hb =>
    (Finmap.mem_insert.mp hb).elim (fun eq => hfrNotT1 (eq ▸ ha)) (fun m => hdisT1F k ha m)
  have hdisPF1 : savedPendRows.Disjoint frame1 := fun k ha hb =>
    (Finmap.mem_insert.mp hb).elim (fun eq => hfrNotP (eq ▸ ha)) (fun m => hdisPF k ha m)
  have hdisB1F1 : baseRows1.Disjoint frame1 := fun k ha hb =>
    (Finmap.mem_insert.mp hb).elim (fun eq => hfrNotB1 (eq ▸ ha)) (fun m => hdisBF k ha m)
  have hfrCard : frame1.keys.card = frame.keys.card + 1 := by
    rw [keys_insert_eq, Finset.card_insert_of_notMem (fun m => hfrNotF (Finmap.mem_keys.mp m))]
  have hpR : p ∈ vertexFinset r.pts := of_decide_eq_true hsideT
  have hbR : b = r.handleOf p := hbEq.trans (fork_handleOf_right hv hpVis hpR)
  have hbInR : b ∈ r.addrs := hbR ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hpR)))
  have hbNotL : b ∉ l.addrs := fun m => Finset.disjoint_left.mp hdisA m hbInR
  have hpNotL : p ∉ l.pts := fun m => Finset.disjoint_left.mp hdisV (visible_in_child subset_union_left m hpVis) hpR
  let restTh : Rows 10 := (entryRows1 ∪ ownM ∪ lh1).insert forkNode fRow
  let childFrame : Rows 10 := restTh ∪ savedPendRows ∪ frame1
  have hforkNotRest : forkNode ∉ entryRows1 ∪ ownM ∪ lh1 := fun m => by
    apply hNotIn1; simp only [Finmap.mem_union] at m ⊢; tauto
  have hdisR1Rest : rh1.Disjoint restTh := fun k hr hrest => by
    rcases Finmap.mem_insert.mp hrest with rfl | h'
    · exact hNotIn1 (by simp [Finmap.mem_union, hr])
    · simp only [Finmap.mem_union] at h'
      rcases h' with (he | hm) | hl_
      · exact hDisE1R1 k he hr
      · exact hDisMR1 k hm hr
      · exact hDisL1R1 k hl_ hr
  have hth1Decomp : th1 = rh1 ∪ restTh :=
    hth1Eq.trans (th_decomp_right hDisE1R1 hDisMR1 hDisL1R1 hNotIn1)
  have hdisR1P : rh1.Disjoint savedPendRows := fun k ha hb => hdisT1P k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestP : restTh.Disjoint savedPendRows := fun k ha hb => hdisT1P k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisR1B1 : rh1.Disjoint baseRows1 := fun k ha hb => hdisT1B k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestB1 : restTh.Disjoint baseRows1 := fun k ha hb => hdisT1B k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisR1F1 : rh1.Disjoint frame1 := fun k ha hb => hdisT1F1 k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestF1 : restTh.Disjoint frame1 := fun k ha hb => hdisT1F1 k (by rw [hth1Decomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisR1CF : rh1.Disjoint childFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisR1Rest, hdisR1P⟩, hdisR1F1⟩
  have hdisB1CF : baseRows1.Disjoint childFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisRestB1.symm, hdisPB.symm⟩, hdisB1F1⟩
  have hheapChild : s1.heap = rh1 ∪ baseRows1 ∪ childFrame :=
    (hheap1.trans (by rw [hth1Decomp])).trans (heap_to_child_frame hdisRestB1 hdisPB)
  have hcfCard : childFrame.keys.card = (1 + entryRows.keys.card + ownM.keys.card + lh.keys.card) + savedPendRows.keys.card + frame.keys.card + 1 := by
    have hdisRP_F : (restTh ∪ savedPendRows).Disjoint frame1 :=
      rows_disjoint_union_left.mpr ⟨hdisRestF1, hdisPF1⟩
    have hrestCard : restTh.keys.card = 1 + entryRows.keys.card + ownM.keys.card + lh.keys.card := by
      rw [keys_insert_eq, Finset.card_insert_of_notMem (fun m => hforkNotRest (Finmap.mem_keys.mp m)),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hDisE1L1, hDisML1⟩),
        rows_union_card hDisE1M, hE1Keys, hL1Keys]; omega
    rw [rows_union_card hdisRP_F, rows_union_card hdisRestP, hrestCard, hfrCard]; omega
  have hsbR1 := subBase_fork_right_step hv hEntries hEntryAddr hAbOrig hsb hB1Other hB1Self
  obtain ⟨s2, r', rh', retRows, baseRows', topR', leafR', headR', lAddrs, wChild,
      hrunR, hphiR, hheap2, hdisR'Ret, hdisR'B', hdisR'CF, hdisRetB', hdisRetCF, hdisB'CF,
      hretKeys, hretNd, hretPkt0, hvR', hfitsR', hcleanR', hremR, hsubFormR', hnewLiveR, hR', hsbR',
      hdeltaR, htopRKeep, hmode2, hstk2, hret2, hnil2, hdone2⟩ :=
    hChildR hrv hfitsR hcleanR hlinj.fork_right hR1 hsbR1 (mem_upperChain.mpr (mem_vertexFinset.mp hpR))
      hbR (Function.update_self ..) hdisR1B1 hdisR1CF hdisB1CF hheapChild hmode1 hnode1 hbase1 hloc1 hnil1 hdone1
  have hrunR' : LoopRunsTo (engine M) s1 s2 wChild P_cap :=
    hrunR.mono le_rfl (by rw [hB1Keys, hcfCard]; exact hCapChild)
  have hdisV' : Disjoint (vertexFinset l.pts) (vertexFinset r'.pts) :=
    (TreeClean.fork_after_right (dir := dir) (loc := loc) (phi := phiM) (own := ownM) hdisV (hlinj.disjoint_livePts hdisA)
      hdLR hdRL hremR.subset hnewLiveR hcleanL hcleanR').1
  have hL_ab : (Function.update (fun x => if x ∈ l.addrs then
      (entries.find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) b none) =
    (fun x => if x ∈ l.addrs then
      (entries.find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) := by
    funext x; by_cases hx : x = b
    · subst hx; simp [hbNotL]
    · exact Function.update_of_ne hx _ _
  have hL' : TreeRep M fl l leftNode
      (Function.update (fun x => if x ∈ l.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) b none)
      topL leafL headL lh := by rw [← hsplit, hL_ab]; exact hL
  have hsbL' : SubBase live l
      (Function.update (fun x => if x ∈ l.addrs then ((A ++ (eU, p) :: B).find? (fun eq_ => t.handleOf eq_.2 == x)).map Prod.fst else none) b none)
      topL leafL baseRows' := by
    rw [← hsplit, hL_ab]
    intro e he
    have heAddrL : e.1 ∈ l.addrs := mem_image_of_mem Prod.fst he
    have heNotR : e.1 ∉ r.addrs := fun m => Finset.disjoint_left.mp hdisA heAddrL m
    have heNeB : e.1 ≠ b := fun eq => hbNotL (eq ▸ heAddrL)
    obtain ⟨row, hlk, h0, h1, h3, h6, h7, h8⟩ := hsb e (mem_union_left _ he)
    simp only [heAddrL, ↓reduceIte] at h6 h7
    have hlk' : baseRows'.lookup e.1 = some row :=
      (hdeltaR.outside e.1 heNotR).trans ((hB1Other e.1 heNeB).trans hlk)
    refine ⟨row, hlk', h0, h1, h3, h6, h7, fun hab => ?_⟩
    simp only [heAddrL, ↓reduceIte] at hab
    have hfindNone : entries.find? (fun eq_ => t.handleOf eq_.2 == e.1) = none := by
      cases hf : entries.find? (fun eq_ => t.handleOf eq_.2 == e.1) with
      | none => rfl | some _ => simp [hf] at hab
    have habNone : above e.1 = none := by
      by_contra hne
      obtain ⟨q, hqV, hqEq⟩ := hAbOrig e.1 hne
      obtain ⟨a, haMem⟩ := hEntryAddr q (mem_upperChain.mpr (mem_vertexFinset.mp hqV))
      have hf := fork_entries_find_eq hv hEntries haMem
      rw [hqEq] at hf; rw [hfindNone] at hf; cases hf
    have h8' := h8 habNone
    dsimp only [t] at hfindNone
    simp only [hfindNone, heAddrL, ↓reduceIte] at h8'
    exact h8'
  have hBaseKeep01 : ∀ k r1, baseRows.lookup k = some r1 → ∃ r2, baseRows'.lookup k = some r2 ∧ r2 0 = r1 0 ∧ r2 1 = r1 1 := by
    intro k r1 hlk
    have h1 : ∃ r1', baseRows1.lookup k = some r1' ∧ r1' 0 = r1 0 ∧ r1' 1 = r1 1 := by
      by_cases hk : k = b
      · subst hk; exact ⟨_, hB1Self r1 hlk, by simp, by simp⟩
      · exact ⟨r1, (hB1Other k hk).trans hlk, rfl, rfl⟩
    obtain ⟨r1', hlk1, h0, h1⟩ := h1
    have hmem' : k ∈ baseRows'.keys := by rw [hdeltaR.keys_eq]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk1)
    obtain ⟨r2, hlk2⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem'))
    have hf := hdeltaR.fields_keep k r1' r2 hlk1 hlk2
    exact ⟨r2, hlk2, hf.1.trans h0, hf.2.1.trans h1⟩
  have hSurvTop : ∀ eOld q, (eOld, q) ∈ A ++ B → above (t.handleOf q) = none →
      ∃ row, baseRows'.lookup (t.handleOf q) = some row ∧ row 8 = .ptr eOld := by
    intro eOld q hmem habQ
    have hmemE : (eOld, q) ∈ entries := by
      rw [hsplit]; rcases List.mem_append.mp hmem with hA | hB
      · exact List.mem_append_left _ hA
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)
    have hndE : (entries.map Prod.snd).Nodup := by rw [hEntries]; exact upperChain_nodup' _
    have hqNeP : q ≠ p := by
      intro eq; subst eq
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hndE
      rcases List.mem_append.mp hmem with hA | hB
      · exact hndE.2.2 q (List.mem_map.mpr ⟨(eOld, q), hA, rfl⟩) q List.mem_cons_self rfl
      · exact (List.nodup_cons.mp hndE.2.1).1 (List.mem_map.mpr ⟨(eOld, q), hB, rfl⟩)
    have hqV : q ∈ vertexFinset (l.pts ∪ r.pts) :=
      mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ List.mem_map_of_mem (f := Prod.snd) hmemE))
    have hqVT : q ∈ vertexFinset t.pts := by simpa [t, TNode.pts_fork] using hqV
    have hbqNeB : t.handleOf q ≠ b := fun eq => hqNeP (hv.handleOf_injOn hqVT hpVisT (eq.trans hbEq))
    have hfindQ := fork_entries_find_eq hv hEntries hmemE
    have hmQ := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp hqVT))
    obtain ⟨row0, hlk0, _, _, _, _, _, h80⟩ := hsb _ hmQ
    have hrow08 : row0 8 = .ptr eOld := by
      have := h80 habQ
      dsimp only [t] at this
      rw [hfindQ] at this; exact this
    have hlk1 : baseRows1.lookup (t.handleOf q) = some row0 := (hB1Other _ hbqNeB).trans hlk0
    have hmem' : t.handleOf q ∈ baseRows'.keys := by
      rw [hdeltaR.keys_eq]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk1)
    obtain ⟨row', hlk'⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem'))
    refine ⟨row', hlk', ?_⟩
    by_cases hqR : t.handleOf q ∈ r.addrs
    · have habNe : Function.update (fun x => if x ∈ r.addrs then
          (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none (t.handleOf q) ≠ none := by
        rw [Function.update_of_ne hbqNeB]; dsimp only [t] at hqR hfindQ ⊢; simp [hqR, hfindQ]
      exact ((hdeltaR.fields_keep _ row0 row' hlk1 hlk').2.2.2.2.2.2.2 habNe).trans hrow08
    · have hsame := (hdeltaR.outside _ hqR).trans hlk1
      obtain rfl := Option.some.inj (hlk'.symm.trans hsame)
      exact hrow08
  have hRetPkt : Packet10 (TNode.forkDir l r') retRows (optPtr lAddrs.head?) (newlyVisible r.pts r'.pts) lAddrs := by
    refine packet10_congr_dir (hret2 ▸ hretPkt0) fun q hq => ?_
    have hqV : q ∈ vertexFinset r'.pts := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
    have hqNotL : q ∉ vertexFinset l.pts := fun m => Finset.disjoint_left.mp hdisV' m hqV
    simp only [TNode.forkDir, nodeDir, hqNotL, ↓reduceIte]
  have hremUnion : TNode.TRemoval live (.fork l r dir loc phiM ownM) (.fork l r' dir loc phiM ownM) p :=
    TNode.TRemoval.union (d := true) hremR hpNotL
  have hSavedPkt' : Packet10 (TNode.forkDir l r') savedPendRows (optPtr savedPendAddrs.head?) savedPendPts savedPendAddrs := by
    refine packet10_congr_dir hSavedPkt fun q hq => ?_
    obtain ⟨hqV, hqNe⟩ := hSavedVis q hq
    have hqVT : q ∈ vertexFinset t.pts := by simpa [t, TNode.pts_fork] using hqV
    obtain ⟨_, hEq⟩ := TRemoval.handleOf_eq hv hremUnion hqVT hqNe
    have hqV' : q ∈ vertexFinset (l.pts ∪ r'.pts) := by
      have hqCh : q ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp hqV)
      have hEnt' : (A ++ (eU, p) :: B).map Prod.snd = UpperChain (l.pts ∪ r.pts) := hsplit ▸ hEntries
      simp only [List.map_append, List.map_cons] at hEnt'
      have hsp := hremUnion.splice (by simpa [TNode.pts_fork] using hEnt'.symm)
      rw [← hEnt'] at hqCh
      have hqIn : q ∈ UpperChain (l.pts ∪ r'.pts) := by
        simpa [TNode.pts_fork] using (by
          rw [hsp]; simp only [List.mem_append, List.mem_cons] at hqCh ⊢
          rcases hqCh with hA | rfl | hB
          · exact .inl (.inl hA)
          · exact (hqNe rfl).elim
          · exact .inr hB : q ∈ UpperChain (TNode.fork l r' dir loc phiM ownM).pts)
      exact mem_vertexFinset.mpr (mem_upperChain.mp hqIn)
    have hfd' : (TNode.forkDir l r').base q = (TNode.fork l r' dir loc phiM ownM).handleOf q := by
      by_cases hql : q ∈ vertexFinset l.pts
      · simp only [TNode.forkDir, hql, ↓reduceIte]
        have hmL := TNode.handleOf_mem (t := l) (upperVertices_subset _ (mem_vertexFinset.mp hql))
        have hmT' := TNode.handleOf_mem (t := .fork l r' dir loc phiM ownM) ((TNode.pts_fork ..) ▸ mem_union_left _ (upperVertices_subset _ (mem_vertexFinset.mp hql)))
        have hmT : (l.handleOf q, q) ∈ (TNode.fork l r' dir loc phiM ownM).elems := mem_union_left _ hmL
        exact hv.visible_unique hqVT (hremUnion.subset hmT) (hremUnion.subset hmT')
      · simp only [TNode.forkDir, hql, ↓reduceIte]
        have hqr : q ∈ vertexFinset r'.pts := by
          rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hqV')) with h1 | h2
          · exact (hql (visible_in_child subset_union_left h1 hqV')).elim
          · exact visible_in_child subset_union_right h2 hqV'
        have hmR' := TNode.handleOf_mem (t := r') (upperVertices_subset _ (mem_vertexFinset.mp hqr))
        have hmT' := TNode.handleOf_mem (t := .fork l r' dir loc phiM ownM) ((TNode.pts_fork ..) ▸ mem_union_right _ (upperVertices_subset _ (mem_vertexFinset.mp hqr)))
        have hmT : (r'.handleOf q, q) ∈ (TNode.fork l r' dir loc phiM ownM).elems := mem_union_right _ hmR'
        exact hv.visible_unique hqVT (hremUnion.subset hmT) (hremUnion.subset hmT')
    exact hfd'.trans hEq
  have hdisR'Rest : rh'.Disjoint restTh := fun k ha hb => hdisR'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb))))
  have hdisR'P : rh'.Disjoint savedPendRows := fun k ha hb => hdisR'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
  have hdisR'F1 : rh'.Disjoint frame1 := fun k ha hb => hdisR'CF k ha (Finmap.mem_union.mpr (.inr hb))
  have hdisRetRest : retRows.Disjoint restTh := fun k ha hb => hdisRetCF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb))))
  have hdisRetP : retRows.Disjoint savedPendRows := fun k ha hb => hdisRetCF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
  have hdisRetF1 : retRows.Disjoint frame1 := fun k ha hb => hdisRetCF k ha (Finmap.mem_union.mpr (.inr hb))
  have hdisB'Rest : baseRows'.Disjoint restTh := fun k ha hb => hdisB'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb))))
  have hdisB'P : baseRows'.Disjoint savedPendRows := fun k ha hb => hdisB'CF k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
  have hdisB'F1 : baseRows'.Disjoint frame1 := fun k ha hb => hdisB'CF k ha (Finmap.mem_union.mpr (.inr hb))
  have hDisLR' : lh.Disjoint rh' := fun k ha hb => hdisR'Rest k hb (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr (hlh1Eq ▸ ha)))))
  have hDisMR' : ownM.Disjoint rh' := fun k ha hb => hdisR'Rest k hb (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ha))))))
  have hDisE1R' : entryRows1.Disjoint rh' := fun k ha hb => hdisR'Rest k hb (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl ha))))))
  have hNotIn' : forkNode ∉ entryRows1 ∪ ownM ∪ lh ∪ rh' := by
    intro hm; simp only [Finmap.mem_union] at hm
    rcases hm with ((he | hown) | hl_) | hr_
    · exact hforkNotRest (by simp [Finmap.mem_union, he])
    · exact hforkNotRest (by simp [Finmap.mem_union, hown])
    · exact hforkNotRest (by simp [Finmap.mem_union, hlh1Eq ▸ hl_])
    · exact hdisR'Rest forkNode hr_ (Finmap.mem_insert.mpr (.inl rfl))
  let th1' : Rows 10 := (entryRows1 ∪ ownM ∪ lh ∪ rh').insert forkNode fRow
  have hth1'Decomp : th1' = rh' ∪ restTh := by
    have h := th_decomp_right (fRow := fRow) hDisE1R' hDisMR' hDisLR' hNotIn'
    simpa [th1', restTh, hlh1Eq] using h
  have hdisT1'R : th1'.Disjoint retRows := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisR'Ret, hdisRetRest.symm⟩
  have hdisT1'P : th1'.Disjoint savedPendRows := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisR'P, hdisRestP⟩
  have hdisT1'B' : th1'.Disjoint baseRows' := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisR'B', hdisB'Rest.symm⟩
  have hdisT1'F1 : th1'.Disjoint frame1 := by rw [hth1'Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisR'F1, hdisRestF1⟩
  have hdisT1'F : th1'.Disjoint frame := fun k ha hb => hdisT1'F1 k ha (Finmap.mem_insert.mpr (.inr hb))
  have hdisRetF : retRows.Disjoint frame := fun k ha hb => hdisRetF1 k ha (Finmap.mem_insert.mpr (.inr hb))
  have hdisB'F : baseRows'.Disjoint frame := fun k ha hb => hdisB'F1 k ha (Finmap.mem_insert.mpr (.inr hb))
  have hfrFresh' : frAddr ∉ (th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys := by
    intro hm; simp only [Finmap.keys_union, Finset.mem_union, Finmap.mem_keys] at hm
    rcases hm with (((ht_ | hr_) | hp_) | hb_) | hf_
    · exact hdisT1'F1 frAddr ht_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hdisRetF1 frAddr hr_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hdisPF1 frAddr hp_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hdisB'F1 frAddr hb_ (Finmap.mem_insert.mpr (.inl rfl))
    · exact hfrNotF hf_
  have hheap2' : s2.heap = th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame1 :=
    (hheap2.trans (heap_from_child_frame hdisRetRest hdisB'Rest hdisB'P)).trans (by rw [← hth1'Decomp])
  obtain ⟨t_st, ownM', _e', _lh'', _rh'', th', pendRows', baseRows'', loc', phiM', wRep,
      segList, rawAddrs, head', topIn', leafMap', hrunRep, hphiRep, hheap3,
      hdisT'P, hdisT'B'', hdisT'F, hdisP'B'', hdisP'F, hdisB''F, hvT', hremT',
      hrT', hsbT', htopKeep', hB''Keys, hB''Out, hB''In, hsegMap, hpendKeys', hpendNd',
      hpendPkt', hmode3, hstk3, hnode3, hout3, hnil3, hdone3⟩ :=
    returnFork_step M (live := live) (isProper := isProper) (l' := l) (r' := r') (_leafL := leafL) (_leafR := leafR)
      hv (hsplit ▸ hEntries) hbEq (hsplit ▸ hDllOld) hE1Keys hE1Other hE1Self hlv hvR'
      (by simp only [hsideT, Bool.true_eq_false, ↓reduceIte]; exact ⟨hremR, trivial⟩) (by simp only [hsideT, Bool.true_eq_false, ↓reduceIte]) hdisV'
      hL' (by rw [← hsplit]; exact hR') (fun _ _ _ => rfl) htopRKeep hAbOrig habB
      hsbL' (by rw [← hsplit]; exact hsbR') hSurvTop hBaseB_full hBaseKeep01
      hRetPkt hretKeys hretNd hSavedPkt' hSavedKeys hSavedNd
      hDisLR' hDisML hDisMR' (hlh1Eq ▸ hDisE1L1) hDisE1R' hDisE1M hNotIn' rfl
      hdisT1'R hdisT1'P hdisT1'B' hdisT1'F hdisRetP hdisRetB' hdisRetF hdisB'P.symm hdisPF hdisB'F
      hfrFresh' hheap2' hmode2 (hstk2.trans hstk1) hret2 hnil2 hdone2
  have hownM'Card : ownM'.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r'.pts).length) := by
    simpa [inputsAt] using M.live_space hvT'.2.2.2.2
  have hs0Eq : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card - ownM.keys.card =
      1 + entryRows.keys.card + lh.keys.card + rh'.keys.card + (newlyVisible r.pts r'.pts).length +
        savedPendRows.keys.card + baseRows.keys.card + frame.keys.card := by
    have hth1'Card : th1'.keys.card = 1 + entryRows.keys.card + ownM.keys.card + lh.keys.card + rh'.keys.card := by
      rw [hth1'Decomp, rows_union_card hdisR'Rest, keys_insert_eq,
        Finset.card_insert_of_notMem (fun m => hforkNotRest (Finmap.mem_keys.mp m)),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hDisE1L1, hDisML1⟩),
        rows_union_card hDisE1M, hE1Keys, hL1Keys]; omega
    have hu1 : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint frame :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'F, hdisRetF⟩, hdisPF⟩, hdisB'F⟩
    have hu2 : (th1' ∪ retRows ∪ savedPendRows).Disjoint baseRows' :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'B', hdisRetB'⟩, hdisB'P.symm⟩
    have hu3 : (th1' ∪ retRows).Disjoint savedPendRows :=
      rows_disjoint_union_left.mpr ⟨hdisT1'P, hdisRetP⟩
    have hretLen : retRows.keys.card = (newlyVisible r.pts r'.pts).length := by
      rw [hretKeys, List.toFinset_card_of_nodup hretNd, ← packet10_length hretPkt0]
    rw [rows_union_card hu1, rows_union_card hu2, rows_union_card hu3, rows_union_card hdisT1'R,
      hth1'Card, hretLen, hdeltaR.keys_eq, hB1Keys]; omega
  have hs2Sz : s2.size = (1 + entryRows.keys.card + lh.keys.card + rh'.keys.card + (newlyVisible r.pts r'.pts).length +
      savedPendRows.keys.card + baseRows.keys.card + frame.keys.card) + ownM.keys.card + 1 := by
    have hu : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint frame1 :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'F1, hdisRetF1⟩, hdisPF1⟩, hdisB'F1⟩
    have hu' : (th1' ∪ retRows ∪ savedPendRows ∪ baseRows').Disjoint frame :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'F, hdisRetF⟩, hdisPF⟩, hdisB'F⟩
    change s2.heap.keys.card = _
    rw [hheap2', rows_union_card hu, hfrCard]
    have hownLe : ownM.keys.card ≤ (th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card := by
      rw [rows_union_card hu']
      have : ownM.keys.card ≤ th1'.keys.card := Finset.card_le_card fun k hk => by
        rw [hth1'Decomp, Finmap.keys_union, keys_insert_eq]; simp [Finmap.keys_union, hk]
      have hu2 : (th1' ∪ retRows ∪ savedPendRows).Disjoint baseRows' :=
        rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisT1'B', hdisRetB'⟩, hdisB'P.symm⟩
      have hu3 : (th1' ∪ retRows).Disjoint savedPendRows :=
        rows_disjoint_union_left.mpr ⟨hdisT1'P, hdisRetP⟩
      rw [rows_union_card hu2, rows_union_card hu3, rows_union_card hdisT1'R]; omega
    rw [rows_union_card hu'] at hs0Eq hownLe; omega
  have hPeakRep : max s2.size
      (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + (newlyVisible r.pts r'.pts).length) +
            ((th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card - ownM.keys.card))
           ((th1' ∪ retRows ∪ savedPendRows ∪ baseRows' ∪ frame).keys.card - ownM.keys.card +
            ownM'.keys.card - lAddrs.length + 2 * (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length)) ≤ P_cap := by
    have hlAddrsEq : lAddrs.length = (newlyVisible r.pts r'.pts).length := (packet10_length hretPkt0).symm
    rw [hs0Eq, hs2Sz, hlAddrsEq]
    exact hCapRet r' ownM' rh' (newlyVisible r.pts r'.pts).length
      (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length
      hsubFormR' hvR' hfitsR' rfl rfl hR'.card_eq hownM'Card
  have hrunRep' : LoopRunsTo (engine M) s2 t_st (wRep + 7 * (newlyVisible r.pts r'.pts).length +
      65 * (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length + 125) P_cap := by
    have hlAddrsEq : lAddrs.length = (newlyVisible r.pts r'.pts).length := (packet10_length hretPkt0).symm
    have hrunRep1 := hrunRep.mono le_rfl hPeakRep
    rw [hlAddrsEq] at hrunRep1
    exact hrunRep1
  have hcred := fork_raw_credit_bound M (fc := fr) (d := true) (c := r) (c' := r') (sib := l)
    (wPre := 75) (wChild := wChild) (wRep := wRep) hv hremT'
    (by simpa [TNode.forkAt, TNode.pts_fork] using hpChain) le_rfl hphiR
    (by simpa [TNode.forkAt, TNode.pts_fork] using hphiRep)
  have hdeltaFull : BaseDelta t (.fork l r' dir loc' phiM' ownM') above baseRows baseRows'' := by
    refine ⟨hB''Keys.trans (hdeltaR.keys_eq.trans hB1Keys), ?_, ?_, ?_⟩
    · intro k hkNot
      have hkNotR : k ∉ r.addrs := fun m => hkNot (by dsimp only [t]; rw [TNode.addrs_fork]; exact mem_union_right _ m)
      have hkNeB : k ≠ b := fun eq => hkNotR (eq ▸ hbInR)
      have hkNotNew : k ∉ (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).map (TNode.forkDir l r').base := by
        intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        have hqV' : q ∈ vertexFinset (l.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
        have hfd := hvT'.forkDir_eq_handleOf hqV'
        change (TNode.forkDir l r').base q = (TNode.fork l r' dir loc' phiM' ownM').handleOf q at hfd
        rw [hfd] at hkNot
        exact hkNot (hremT'.addrs_subset (mem_image_of_mem Prod.fst (TNode.handleOf_mem ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hqV')))))
      exact (hB''Out k hkNotNew).trans ((hdeltaR.outside k hkNotR).trans (hB1Other k hkNeB))
    · intro k r0 r2 hlk0 hlk2
      have hmem1 : k ∈ baseRows1.keys := by rw [hB1Keys]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk0)
      obtain ⟨r1, hlk1⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem1))
      have hmem' : k ∈ baseRows'.keys := by rw [hdeltaR.keys_eq]; exact hmem1
      obtain ⟨r1', hlk1'⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hmem'))
      have h01 : r1 0 = r0 0 ∧ r1 1 = r0 1 ∧ r1 2 = r0 2 ∧ r1 3 = r0 3 ∧ r1 4 = r0 4 ∧ r1 5 = r0 5 ∧ r1 9 = r0 9 ∧
          (above k ≠ none → r1 8 = r0 8) := by
        by_cases hk : k = b
        · subst hk
          obtain rfl := Option.some.inj (hlk1.symm.trans (hB1Self r0 hlk0))
          exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun h => (h habB).elim⟩
        · obtain rfl := Option.some.inj (hlk1.symm.trans ((hB1Other k hk).trans hlk0))
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      have h11' := hdeltaR.fields_keep k r1 r1' hlk1 hlk1'
      have h1'2 : r2 0 = r1' 0 ∧ r2 1 = r1' 1 ∧ r2 2 = r1' 2 ∧ r2 3 = r1' 3 ∧ r2 4 = r1' 4 ∧ r2 5 = r1' 5 ∧ r2 9 = r1' 9 ∧
          (above k ≠ none → r2 8 = r1' 8) := by
        by_cases hmR : k ∈ (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).map (TNode.forkDir l r').base
        · obtain ⟨q, hq, hqK⟩ := List.mem_map.mp hmR
          have hqInSeg : ∃ e, (e, q) ∈ segList := by
            have : q ∈ segList.map Prod.snd := hsegMap ▸ hq
            obtain ⟨⟨e, q'⟩, hm, rfl⟩ := List.mem_map.mp this
            exact ⟨e, hm⟩
          obtain ⟨e, heSeg⟩ := hqInSeg
          have hupd := hB''In e q heSeg r1' (hqK.symm ▸ hlk1')
          rw [hqK] at hupd
          obtain rfl := Option.some.inj (hlk2.symm.trans hupd)
          have habK : above k = none := by
            by_contra habNe
            obtain ⟨q0, hq0V, hq0Eq⟩ := hAbOrig k habNe
            have hqV' : q ∈ vertexFinset (l.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
            have hfd := hvT'.forkDir_eq_handleOf hqV'
            change (TNode.forkDir l r').base q = (TNode.fork l r' dir loc' phiM' ownM').handleOf q at hfd
            have hqMem := hremT'.subset (TNode.handleOf_mem (t := .fork l r' dir loc' phiM' ownM') ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hqV')))
            have hq0Mem := TNode.handleOf_mem (t := t) ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hq0V))
            have hEqAddr : (TNode.fork l r' dir loc' phiM' ownM').handleOf q = t.handleOf q0 := (hfd.symm.trans hqK).trans hq0Eq.symm
            have hqEq0 : q = q0 := congrArg Prod.snd (hv.addr_unique hqMem hq0Mem hEqAddr)
            have hqNotOld : q ∉ UpperChain (l.pts ∪ r.pts) := by simpa using (List.mem_filter.mp hq).2
            exact hqNotOld (hqEq0 ▸ mem_upperChain.mpr (mem_vertexFinset.mp hq0V))
          exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun h => (h habK).elim⟩
        · obtain rfl := Option.some.inj (hlk2.symm.trans ((hB''Out k hmR).trans hlk1'))
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      refine ⟨h1'2.1.trans (h11'.1.trans h01.1), h1'2.2.1.trans (h11'.2.1.trans h01.2.1),
        h1'2.2.2.1.trans (h11'.2.2.1.trans h01.2.2.1), h1'2.2.2.2.1.trans (h11'.2.2.2.1.trans h01.2.2.2.1),
        h1'2.2.2.2.2.1.trans (h11'.2.2.2.2.1.trans h01.2.2.2.2.1), h1'2.2.2.2.2.2.1.trans (h11'.2.2.2.2.2.1.trans h01.2.2.2.2.2.1),
        h1'2.2.2.2.2.2.2.1.trans (h11'.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1), fun habNe => ?_⟩
      have hkNeB : k ≠ b := fun eq => habNe (eq ▸ habB)
      have h8_1' : r1' 8 = r1 8 := by
        by_cases hkR : k ∈ r.addrs
        · obtain ⟨q0, hq0V, hq0Eq⟩ := hAbOrig k habNe
          obtain ⟨a0, ha0Mem⟩ := hEntryAddr q0 (mem_upperChain.mpr (mem_vertexFinset.mp hq0V))
          have hfind0 := fork_entries_find_eq hv hEntries ha0Mem
          have habRNe : Function.update (fun x => if x ∈ r.addrs then
              (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none k ≠ none := by
            simp only [Function.update_of_ne hkNeB, hkR, ↓reduceIte]; rw [← hq0Eq, hfind0]; simp
          exact h11'.2.2.2.2.2.2.2 habRNe
        · obtain rfl := Option.some.inj (hlk1'.symm.trans ((hdeltaR.outside k hkR).trans hlk1))
          rfl
      exact (h1'2.2.2.2.2.2.2.2 habNe).trans (h8_1'.trans (h01.2.2.2.2.2.2.2 habNe))
    · intro k hkIn hkNotIn
      have hkR : k ∈ r.addrs := by
        dsimp only [t] at hkIn
        rw [TNode.addrs_fork, mem_union] at hkIn hkNotIn
        exact hkIn.resolve_left fun hl => hkNotIn (.inl hl)
      have hkNotR' : k ∉ r'.addrs := fun m => hkNotIn ((TNode.addrs_fork ..) ▸ mem_union_right _ m)
      obtain ⟨row', hlk', h6, h7, h8⟩ := hdeltaR.removed_nil k hkR hkNotR'
      have hkNotNew : k ∉ (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).map (TNode.forkDir l r').base := by
        intro hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        have hqV' : q ∈ vertexFinset (l.pts ∪ r'.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
        have hfd := hvT'.forkDir_eq_handleOf hqV'
        change (TNode.forkDir l r').base q = (TNode.fork l r' dir loc' phiM' ownM').handleOf q at hfd
        rw [hfd] at hkNotIn
        exact hkNotIn (mem_image_of_mem Prod.fst (TNode.handleOf_mem ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hqV'))))
      exact ⟨row', (hB''Out k hkNotNew).trans hlk', h6, h7, h8⟩
  have hpendNodeDir : Packet10 (nodeDir (.fork l r' dir loc' phiM' ownM')) pendRows' (t_st.reg (rPend M))
      (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts) ++ savedPendPts) (rawAddrs ++ savedPendAddrs) := by
    refine packet10_congr_dir hpendPkt' fun q hq => ?_
    have hqV' : q ∈ vertexFinset (l.pts ∪ r'.pts) := by
      rcases List.mem_append.mp hq with hR | hS
      · exact mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hR).1)
      · obtain ⟨hqV, hqNe⟩ := hSavedVis q hS
        have hqCh : q ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp hqV)
        have hEnt' : (A ++ (eU, p) :: B).map Prod.snd = UpperChain (l.pts ∪ r.pts) := hsplit ▸ hEntries
        simp only [List.map_append, List.map_cons] at hEnt'
        have hsp := hremT'.splice (by simpa [TNode.pts_fork] using hEnt'.symm)
        rw [← hEnt'] at hqCh
        have hqIn : q ∈ UpperChain (l.pts ∪ r'.pts) := by
          simpa [TNode.pts_fork] using (by
            rw [hsp]; simp only [List.mem_append, List.mem_cons] at hqCh ⊢
            rcases hqCh with hA | rfl | hB
            · exact .inl (.inl hA)
            · exact (hqNe rfl).elim
            · exact .inr hB : q ∈ UpperChain (TNode.fork l r' dir loc' phiM' ownM').pts)
        exact mem_vertexFinset.mpr (mem_upperChain.mp hqIn)
    exact (hvT'.forkDir_eq_handleOf hqV').symm
  refine ⟨t_st, l, r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
    rawAddrs, wChild + (wRep + 7 * (newlyVisible r.pts r'.pts).length +
      65 * (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length + 125),
    (hrunR'.trans hrunRep').mono le_rfl (by simp),
    by
      simp only [TNode.forkAt, ↓reduceIte] at hcred
      dsimp only [t]
      rw [TNode.pts_fork, TNode.pts_fork] at hcred ⊢
      push_cast at hcred ⊢
      linarith,
    hheap3, hdisT'P, hdisT'B'', hdisT'F, hdisP'B'', hdisP'F, hdisB''F, hvT',
    ⟨hremR, hsubFormR', rfl⟩, hfitsL, hfitsR',
    (TreeClean.fork_after_right (dir := dir) (loc := loc') (phi := phiM') (own := ownM') hdisV (hlinj.disjoint_livePts hdisA)
      hdLR hdRL hremR.subset hnewLiveR hcleanL hcleanR').2,
    TRemoval.liveInj hlinj hremT', hremT',
    hrT', hsbT', hdeltaFull,
    fun q hq hne => by rw [← hsplit] at htopKeep'; exact htopKeep' q (by simpa [t, TNode.pts_fork] using hq) hne,
    hpendKeys', hpendNd', by simpa [t, TNode.pts_fork] using hpendNodeDir,
    hmode3, hstk3, hnode3, hout3, hnil3, hdone3⟩

/-- Shared core of `enterFork` and `cleanDead`: given the state immediately after pushing
`waitForkRow` and setting `MODE 0` on the target child, runs the child `ChildCapSpec` and
`returnFork_step`, landing in `MODE 2` (`CLEAN`) with `pend = R ++ savedPendPts`. -/
theorem fork_raw_after_push (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {capL capR : TNode M → ℕ → ℕ → ℕ}
    {l r : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode leftNode rightNode eU b frAddr : ℕ}
    {above topL topR : ℕ → Option ℕ}
    {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR headOpt : Option ℕ}
    {lh rh lh1 rh1 entryRows entryRows1 savedPendRows baseRows baseRows1 frame : Rows 10}
    {entries : List (ℕ × Point)} {p : Point}
    {savedPendPts : List Point} {savedPendAddrs : List ℕ}
    {parentStk savedOut : Word} {P_cap : ℕ}
    (hChildL : ChildCapSpec M fl live capL) (hChildR : ChildCapSpec M fr live capR)
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfitsL : TNode.Fits fl true l) (hfitsR : TNode.Fits fr true r)
    (hclean : TreeClean live (.fork l r dir loc phiM ownM))
    (hlinj : LiveInj live (.fork l r dir loc phiM ownM))
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts), ∃ a, (a, q) ∈ entries)
    (hDllOld : DLL (fun q n p_ =>
      let b_ := (TNode.fork l r dir loc phiM ownM).handleOf q
      let sd := decide (q ∈ vertexFinset r.pts)
      let bel := if sd then topR b_ else topL b_
      locEntryRow b_ n p_ (loc.locate q) forkNode sd bel (above b_)) entryRows none headOpt entries)
    (hL : TreeRep M fl l leftNode
      (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none)
      topL leafL headL lh)
    (hR : TreeRep M fr r rightNode
      (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none)
      topR leafR headR rh)
    (hAbOrig : ∀ b_, above b_ ≠ none → ∃ q ∈ vertexFinset (l.pts ∪ r.pts),
      (TNode.fork l r dir loc phiM ownM).handleOf q = b_)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above
      (fun b_ => match entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b_) with
        | some eq_ => some eq_.1 | none => if b_ ∈ l.addrs then topL b_ else topR b_)
      (fun b_ => if b_ ∈ l.addrs then leafL b_ else leafR b_) baseRows)
    (heMem : (eU, p) ∈ entries) (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf p)
    (habB : above b = none)
    (hE1Keys : entryRows1.keys = entryRows.keys)
    (hE1Other : ∀ k, k ≠ eU → entryRows1.lookup k = entryRows.lookup k)
    (hE1Self : ∀ row, entryRows.lookup eU = some row → entryRows1.lookup eU = some (Function.update row 6 .nil))
    (hSideStep :
      if decide (p ∈ vertexFinset r.pts) = false then
        lh1 = updField lh (topL b) 7 .nil ∧ rh1 = rh ∧
        TreeRep M fl l leftNode (Function.update (fun x => if x ∈ l.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topL leafL headL lh1
      else
        lh1 = lh ∧ rh1 = updField rh (topR b) 7 .nil ∧
        TreeRep M fr r rightNode (Function.update (fun x => if x ∈ r.addrs then (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == x)).map Prod.fst else none) b none) topR leafR headR rh1)
    (hL1Keys : lh1.keys = lh.keys) (hR1Keys : rh1.keys = rh.keys)
    (hB1Keys : baseRows1.keys = baseRows.keys)
    (hB1Other : ∀ k, k ≠ b → baseRows1.lookup k = baseRows.lookup k)
    (hB1Self : ∀ bRow, baseRows.lookup b = some bRow →
      baseRows1.lookup b = some (Function.update bRow 8 (optPtr (if decide (p ∈ vertexFinset r.pts) then topR b else topL b))))
    (hSavedPkt : Packet10 (nodeDir (.fork l r dir loc phiM ownM)) savedPendRows
      (optPtr savedPendAddrs.head?) savedPendPts savedPendAddrs)
    (hSavedVis : ∀ q ∈ savedPendPts, q ∈ vertexFinset (l.pts ∪ r.pts) ∧ q ≠ p)
    (hSavedKeys : savedPendRows.keys = savedPendAddrs.toFinset) (hSavedNd : savedPendAddrs.Nodup)
    (hDisLR : lh.Disjoint rh) (hDisML : ownM.Disjoint lh) (hDisMR : ownM.Disjoint rh)
    (hDisEL : entryRows.Disjoint lh) (hDisER : entryRows.Disjoint rh) (hDisEM : entryRows.Disjoint ownM)
    (hNotIn : forkNode ∉ entryRows ∪ ownM ∪ lh ∪ rh)
    {th1 : Rows 10}
    (hth1Eq : th1 = (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode
      (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir))
    (hdisT1P : th1.Disjoint savedPendRows) (hdisT1B : th1.Disjoint baseRows1) (hdisT1F : th1.Disjoint frame)
    (hdisPB : savedPendRows.Disjoint baseRows1) (hdisPF : savedPendRows.Disjoint frame) (hdisBF : baseRows1.Disjoint frame)
    (hfrFresh : frAddr ∉ (th1 ∪ savedPendRows ∪ baseRows1 ∪ frame).keys)
    {s1 : Store (Regs M) 10}
    (hheap1 : s1.heap = th1 ∪ savedPendRows ∪ baseRows1 ∪ frame.insert frAddr
      (waitForkRow parentStk forkNode eU (optPtr savedPendAddrs.head?) savedOut))
    (hmode1 : s1.reg (rMode M) = .scalar 0) (hstk1 : s1.reg (rStk M) = .ptr frAddr)
    (hnode1 : s1.reg (rNode M) = .ptr (if decide (p ∈ vertexFinset r.pts) then rightNode else leftNode))
    (hbase1 : s1.reg (rBase M) = .ptr b)
    (hloc1 : s1.reg (rLoc M) = optPtr (if decide (p ∈ vertexFinset r.pts) then topR b else topL b))
    (hnil1 : s1.reg (rNil M) = .nil) (hdone1 : s1.reg (rDone M) = .scalar 5)
    (hCapChild :
      if decide (p ∈ vertexFinset r.pts) = false then
        capL l baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + rh.keys.card) + savedPendRows.keys.card + frame.keys.card + 1) ≤ P_cap
      else
        capR r baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + lh.keys.card) + savedPendRows.keys.card + frame.keys.card + 1) ≤ P_cap)
    (hCapRet : ∀ (l' r' : TNode M) (ownM' lh' rh' : Rows 10) (L_len R_len : ℕ),
      SubForm fl l' l → SubForm fr r' r →
      l'.Valid M → r'.Valid M → TNode.Fits fl true l' → TNode.Fits fr true r' →
      (if decide (p ∈ vertexFinset r.pts) = false then L_len = (newlyVisible l.pts l'.pts).length ∧ r' = r ∧ rh' = rh
       else L_len = (newlyVisible r.pts r'.pts).length ∧ l' = l ∧ lh' = lh) →
      R_len = (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r'.pts)).length →
      lh'.keys.card = l'.nodes + l'.entries + l'.mergerSpace →
      rh'.keys.card = r'.nodes + r'.entries + r'.mergerSpace →
      ownM'.keys.card ≤ M.C * (1 + (UpperChain l'.pts).length + (UpperChain r'.pts).length) →
      let base0 := 1 + entryRows.keys.card + lh'.keys.card + rh'.keys.card + L_len + savedPendRows.keys.card + baseRows.keys.card + frame.keys.card
      max (base0 + ownM.keys.card + 1)
        (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L_len) + base0)
             (base0 + ownM'.keys.card - L_len + 2 * R_len)) ≤ P_cap) :
    let t := TNode.fork l r dir loc phiM ownM
    ∃ (t_st : Store (Regs M) 10) (l' r' : TNode M) (loc' : LocatorTable)
      (phiM' : ℕ) (ownM' th' pendRows' baseRows'' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (head' : Option ℕ)
      (rawAddrs : List ℕ) (wStep : ℕ),
      let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
      let R := newlyVisible t.pts t'.pts
      LoopRunsTo (engine M) s1 t_st wStep P_cap ∧
      ((wStep + 75 + treePhi M live t') : ℤ) + (unitWeight M : ℤ) * (15 * liveCount (t'.liveAt live) R + 20) ≤
        (treePhi M live t : ℤ) + (unitWeight M : ℤ) * (17 * deadCount (t'.liveAt live) R) ∧
      t_st.heap = th' ∪ pendRows' ∪ baseRows'' ∪ frame ∧
      th'.Disjoint pendRows' ∧ th'.Disjoint baseRows'' ∧ th'.Disjoint frame ∧
      pendRows'.Disjoint baseRows'' ∧ pendRows'.Disjoint frame ∧ baseRows''.Disjoint frame ∧
      t'.Valid M ∧
      (if decide (p ∈ vertexFinset r.pts) = false then
        TNode.TRemoval live l l' p ∧ SubForm fl l' l ∧ r' = r else TNode.TRemoval live r r' p ∧ SubForm fr r' r ∧ l' = l) ∧
      TNode.Fits fl true l' ∧ TNode.Fits fr true r' ∧
      TreeClean live t' ∧ LiveInj live t' ∧
      TNode.TRemoval live t t' p ∧
      TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
      SubBase live t' above topIn' leafMap' baseRows'' ∧
      BaseDelta t t' above baseRows baseRows'' ∧
      (∀ q ∈ vertexFinset t.pts, q ≠ p → topIn' (t'.handleOf q) =
        ((entries.find? (fun eq_ => t.handleOf eq_.2 == t.handleOf q)).map Prod.fst)) ∧
      pendRows'.keys = (rawAddrs ++ savedPendAddrs).toFinset ∧ (rawAddrs ++ savedPendAddrs).Nodup ∧
      Packet10 (nodeDir t') pendRows' (t_st.reg (rPend M)) (R ++ savedPendPts) (rawAddrs ++ savedPendAddrs) ∧
      t_st.reg (rMode M) = .scalar 2 ∧ t_st.reg (rStk M) = parentStk ∧ t_st.reg (rNode M) = .ptr forkNode ∧
      t_st.reg (rOut M) = savedOut ∧ t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  by_cases hside : decide (p ∈ vertexFinset r.pts) = false
  · simp only [hside, ↓reduceIte] at hSideStep hB1Self hnode1 hloc1 hCapChild ⊢
    obtain ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
        rawAddrs, wStep, hrest⟩ :=
      fork_raw_after_push_left M hside hChildL hv hfitsL hfitsR hclean hlinj hEntries hEntryAddr
        hDllOld hL hR hAbOrig hsb heMem hbEq habB hE1Keys hE1Other hE1Self hSideStep.2.1 hSideStep.2.2
        hL1Keys hR1Keys hB1Keys hB1Other hB1Self hSavedPkt hSavedVis hSavedKeys hSavedNd
        hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn hth1Eq
        hdisT1P hdisT1B hdisT1F hdisPB hdisPF hdisBF hfrFresh
        hheap1 hmode1 hstk1 hnode1 hbase1 hloc1 hnil1 hdone1 hCapChild
        (fun l' ownM' lh' L_len R_len h1 h2 h2f h3 h4 h5 h6 =>
          hCapRet l' r ownM' lh' rh L_len R_len h1 (SubForm.refl fr r) h2 hv.2.1 h2f hfitsR (by simp only [hside, ↓reduceIte, h3, and_self]) h4 h5 hR.card_eq h6)
    exact ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
      rawAddrs, wStep, hrest⟩
  · have hsideT : decide (p ∈ vertexFinset r.pts) = true := by simpa using hside
    simp only [hsideT, Bool.true_eq_false, ↓reduceIte] at hSideStep hB1Self hnode1 hloc1 hCapChild ⊢
    obtain ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
        rawAddrs, wStep, hrest⟩ :=
      fork_raw_after_push_right M hsideT hChildR hv hfitsL hfitsR hclean hlinj hEntries hEntryAddr
        hDllOld hL hR hAbOrig hsb heMem hbEq habB hE1Keys hE1Other hE1Self hSideStep.1 hSideStep.2.2
        hL1Keys hR1Keys hB1Keys hB1Other hB1Self hSavedPkt hSavedVis hSavedKeys hSavedNd
        hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn hth1Eq
        hdisT1P hdisT1B hdisT1F hdisPB hdisPF hdisBF hfrFresh
        hheap1 hmode1 hstk1 hnode1 hbase1 hloc1 hnil1 hdone1 hCapChild
        (fun r' ownM' rh' L_len R_len h1 h2 h2f h3 h4 h5 h6 =>
          hCapRet l r' ownM' lh rh' L_len R_len (SubForm.refl fl l) h1 hv.1 h2 hfitsL h2f (by simp only [hsideT, Bool.true_eq_false, ↓reduceIte, h3, and_self]) h4 hL.card_eq h5 h6)
    exact ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
      rawAddrs, wStep, hrest⟩

/-- Monotone peak-space capacity envelope for all raw fork steps (`enterFork`, `cleanDead`,
child recursion, `returnFork`) during a fork deletion + clean loop starting at `(l0, r0)`. -/
def ForkRawCap (M : PhysMerger) (fl fr : Form)
    (capL capR : TNode M → ℕ → ℕ → ℕ)
    (l0 r0 : TNode M) (nB nOuter P_cap : ℕ) : Prop :=
  ∀ (l r : TNode M) (lh rh : Rows 10) (ownMCard exPendOut : ℕ),
    SubForm fl l l0 → SubForm fr r r0 →
    l.Valid M → r.Valid M →
    TNode.Fits fl true l → TNode.Fits fr true r →
    lh.keys.card = l.nodes + l.entries + l.mergerSpace →
    rh.keys.card = r.nodes + r.entries + r.mergerSpace →
    ownMCard ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) →
    exPendOut ≤ (UpperChain (l.pts ∪ r.pts)).length →
    let vT := (UpperChain (l.pts ∪ r.pts)).length
    (1 + vT + ownMCard + lh.keys.card + rh.keys.card + exPendOut + nB + nOuter + 1 ≤ P_cap) ∧
    (capL l nB ((1 + vT + ownMCard + rh.keys.card) + exPendOut + nOuter + 1) ≤ P_cap) ∧
    (capR r nB ((1 + vT + ownMCard + lh.keys.card) + exPendOut + nOuter + 1) ≤ P_cap) ∧
    (∀ (l' : TNode M) (ownM' lh' : Rows 10),
      SubForm fl l' l → l'.Valid M → TNode.Fits fl true l' →
      lh'.keys.card = l'.nodes + l'.entries + l'.mergerSpace →
      ownM'.keys.card ≤ M.C * (1 + (UpperChain l'.pts).length + (UpperChain r.pts).length) →
      let L_len := (newlyVisible l.pts l'.pts).length
      let R_len := (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length
      let base0 := 1 + vT + lh'.keys.card + rh.keys.card + L_len + exPendOut + nB + nOuter
      max (base0 + ownMCard + 1)
        (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L_len) + base0)
             (base0 + ownM'.keys.card - L_len + 2 * R_len)) ≤ P_cap) ∧
    (∀ (r' : TNode M) (ownM' rh' : Rows 10),
      SubForm fr r' r → r'.Valid M → TNode.Fits fr true r' →
      rh'.keys.card = r'.nodes + r'.entries + r'.mergerSpace →
      ownM'.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r'.pts).length) →
      let L_len := (newlyVisible r.pts r'.pts).length
      let R_len := (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length
      let base0 := 1 + vT + lh.keys.card + rh'.keys.card + L_len + exPendOut + nB + nOuter
      max (base0 + ownMCard + 1)
        (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L_len) + base0)
             (base0 + ownM'.keys.card - L_len + 2 * R_len)) ≤ P_cap)

theorem ForkRawCap.mono {M : PhysMerger} {fl fr : Form}
    {capL capR : TNode M → ℕ → ℕ → ℕ}
    {l0 r0 l1 r1 : TNode M} {nB nOuter P_cap : ℕ}
    (h : ForkRawCap M fl fr capL capR l0 r0 nB nOuter P_cap)
    (hl : SubForm fl l1 l0) (hr : SubForm fr r1 r0) :
    ForkRawCap M fl fr capL capR l1 r1 nB nOuter P_cap :=
  fun l r lh rh ownMCard ex hll hrr => h l r lh rh ownMCard ex (hll.trans hl) (hrr.trans hr)

/-- Small heap-reassociation helpers for `MODE 2` (`CLEAN`) states. -/
private theorem heap_clean_to_dead {F : ℕ} {th pend out base f : Rows F}
    (hOB : out.Disjoint base) :
    th ∪ pend ∪ out ∪ base ∪ f = th ∪ pend ∪ base ∪ (out ∪ f) := by
  apply Finmap.ext_lookup; intro k
  by_cases ht : k ∈ th
  · simp [Finmap.lookup_union_left, ht]
  by_cases hp : k ∈ pend
  · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, ht, hp]
  by_cases ho : k ∈ out
  · have hnb : k ∉ base := fun m => hOB k ho m
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, ht, hp, ho, hnb]
  by_cases hb : k ∈ base
  · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, ht, hp, ho, hb]
  · simp [Finmap.lookup_union_right, ht, hp, ho, hb]

private theorem heap_clean_to_live {F : ℕ} {th pend out base f : Rows F}
    (hTP : th.Disjoint pend) (hTO : th.Disjoint out) (hTB : th.Disjoint base) :
    th ∪ pend ∪ out ∪ base ∪ f = pend ∪ out ∪ base ∪ (th ∪ f) := by
  apply Finmap.ext_lookup; intro k
  by_cases hp : k ∈ pend
  · have hnt : k ∉ th := fun m => hTP k m hp
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hp, hnt]
  by_cases ho : k ∈ out
  · have hnt : k ∉ th := fun m => hTO k m ho
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hp, ho, hnt]
  by_cases hb : k ∈ base
  · have hnt : k ∉ th := fun m => hTB k m hb
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hp, ho, hb, hnt]
  by_cases ht : k ∈ th
  · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hp, ho, hb, ht]
  · simp [Finmap.lookup_union_right, hp, ho, hb, ht]

private theorem heap_clean_to_done {F : ℕ} {th out base f : Rows F}
    (hTO : th.Disjoint out) (hOB : out.Disjoint base) :
    th ∪ (∅ : Rows F) ∪ out ∪ base ∪ f = out ∪ (th ∪ base ∪ f) := by
  apply Finmap.ext_lookup; intro k
  by_cases ho : k ∈ out
  · have hnt : k ∉ th := fun m => hTO k m ho
    have hnb : k ∉ base := fun m => hOB k ho m
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, ho, hnt, hnb]
  by_cases ht : k ∈ th
  · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, ho, ht]
  by_cases hb : k ∈ base
  · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, ho, ht, hb]
  · simp [Finmap.lookup_union_right, ho, ht, hb]

private theorem fork_card_decomp {M : PhysMerger} {isProper : Bool} {l r : TNode M}
    {dir : ℕ} {ownM : Rows 10} {forkNode leftNode rightNode : ℕ} {headOpt : Option ℕ}
    {entryRows lh rh : Rows 10}
    (hDisLR : lh.Disjoint rh) (hDisML : ownM.Disjoint lh) (hDisMR : ownM.Disjoint rh)
    (hDisEL : entryRows.Disjoint lh) (hDisER : entryRows.Disjoint rh) (hDisEM : entryRows.Disjoint ownM)
    (hNotIn : forkNode ∉ entryRows ∪ ownM ∪ lh ∪ rh) :
    ((entryRows ∪ ownM ∪ lh ∪ rh).insert forkNode
      (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir)).keys.card =
      1 + entryRows.keys.card + ownM.keys.card + lh.keys.card + rh.keys.card := by
  rw [keys_insert_eq, Finset.card_insert_of_notMem (fun m => hNotIn (Finmap.mem_keys.mp m)),
    rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisER, hDisMR⟩, hDisLR⟩),
    rows_union_card (rows_disjoint_union_left.mpr ⟨hDisEL, hDisML⟩),
    rows_union_card hDisEM]
  omega

/-- Initial raw deletion step entering a fork (`enterFork_step` + `fork_raw_after_push`),
landing in `MODE 2` (`CLEAN`) with `pend = newlyVisible t.pts t'.pts` and `out = []`. -/
theorem fork_raw_step_enter (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {capL capR : TNode M → ℕ → ℕ → ℕ}
    {l r : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode b : ℕ} {above topIn : ℕ → Option ℕ}
    {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th baseRows frame : Rows 10} {p : Point} {P_cap : ℕ}
    (hChildL : ChildCapSpec M fl live capL) (hChildR : ChildCapSpec M fr live capR)
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfitsL : TNode.Fits fl true l) (hfitsR : TNode.Fits fr true r)
    (hclean : TreeClean live (.fork l r dir loc phiM ownM))
    (hlinj : LiveInj live (.fork l r dir loc phiM ownM))
    (hr : TreeRep M (.branch isProper fl fr) (.fork l r dir loc phiM ownM) forkNode above topIn leafMap headOpt th)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above topIn leafMap baseRows)
    (hpMem : p ∈ UpperChain (TNode.fork l r dir loc phiM ownM).pts)
    (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf p)
    (habB : above b = none)
    (hdisTB : th.Disjoint baseRows) (hdisTF : th.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 0) (hnode : s.reg (rNode M) = .ptr forkNode)
    (hbase : s.reg (rBase M) = .ptr b) (hloc : s.reg (rLoc M) = optPtr (topIn b))
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5)
    (hCap : ForkRawCap M fl fr capL capR l r baseRows.keys.card frame.keys.card P_cap) :
    let t := TNode.fork l r dir loc phiM ownM
    ∃ (t_st : Store (Regs M) 10) (l' r' : TNode M) (loc' : LocatorTable)
      (phiM' : ℕ) (ownM' th' pendRows' baseRows' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (head' : Option ℕ)
      (rawAddrs : List ℕ) (wStep : ℕ),
      let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
      let R := newlyVisible t.pts t'.pts
      LoopRunsTo (engine M) s t_st wStep P_cap ∧
      ((wStep + treePhi M live t') : ℤ) + (unitWeight M : ℤ) * (15 * liveCount (t'.liveAt live) R + 20) ≤
        (treePhi M live t : ℤ) + (unitWeight M : ℤ) * (17 * deadCount (t'.liveAt live) R) ∧
      t_st.heap = th' ∪ pendRows' ∪ baseRows' ∪ frame ∧
      th'.Disjoint pendRows' ∧ th'.Disjoint baseRows' ∧ th'.Disjoint frame ∧
      pendRows'.Disjoint baseRows' ∧ pendRows'.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      t'.Valid M ∧ SubForm fl l' l ∧ SubForm fr r' r ∧
      TNode.Fits fl true l' ∧ TNode.Fits fr true r' ∧
      TreeClean live t' ∧ LiveInj live t' ∧ TNode.TRemoval live t t' p ∧
      TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
      SubBase live t' above topIn' leafMap' baseRows' ∧
      BaseDelta t t' above baseRows baseRows' ∧
      (∀ q ∈ vertexFinset t.pts, q ≠ p → topIn' (t'.handleOf q) = topIn (t.handleOf q)) ∧
      pendRows'.keys = rawAddrs.toFinset ∧ rawAddrs.Nodup ∧
      Packet10 (nodeDir t') pendRows' (t_st.reg (rPend M)) R rawAddrs ∧
      t_st.reg (rMode M) = .scalar 2 ∧ t_st.reg (rStk M) = s.reg (rStk M) ∧
      t_st.reg (rNode M) = .ptr forkNode ∧ t_st.reg (rOut M) = .nil ∧
      t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  cases hr with
  | fork _ _ _ _ _ _ _ _ _ _ leftNode rightNode _ topL topR leafL leafR headL headR _ lh rh entryRows entries
      hEntries hDll hEntryAddr hL hR hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn hAbOrig =>
    let t := TNode.fork l r dir loc phiM ownM
    have hpU : p ∈ UpperChain (l.pts ∪ r.pts) := by simpa [TNode.pts_fork] using hpMem
    obtain ⟨eU, heMem⟩ := hEntryAddr p hpU
    have hfindP := fork_entries_find_eq hv hEntries heMem
    have hloc' : s.reg (rLoc M) = .ptr eU := by
      dsimp only at hloc; rw [hbEq, hfindP] at hloc; simpa [optPtr] using hloc
    have hBaseB : ∃ bRow, baseRows.lookup b = some bRow := by
      have hmP := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_upperChain.mp hpMem))
      obtain ⟨row, hlk, _⟩ := hsb _ hmP
      exact ⟨row, hbEq.symm ▸ hlk⟩
    have hownCard : ownM.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) := by
      simpa [inputsAt] using M.live_space hv.2.2.2.2
    have hentCard : entryRows.keys.card = (UpperChain (l.pts ∪ r.pts)).length := by
      rw [hDll.card_eq, ← List.length_map Prod.snd, hEntries]
    obtain ⟨hCapSz, hCapL, hCapR, hCapRetL, hCapRetR⟩ :=
      hCap l r lh rh ownM.keys.card 0 (SubForm.refl fl l) (SubForm.refl fr r) hv.1 hv.2.1 hfitsL hfitsR hL.card_eq hR.card_eq hownCard (Nat.zero_le _)
    have hsSz : s.size + 1 ≤ P_cap := by
      change s.heap.keys.card + 1 ≤ P_cap
      rw [hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩), rows_union_card hdisTB,
        fork_card_decomp (isProper := isProper) (l := l) (r := r) (dir := dir) (leftNode := leftNode) (rightNode := rightNode) (headOpt := headOpt)
          hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn, hentCard]
      omega
    obtain ⟨s1, frAddr, entryRows1, lh1, rh1, baseRows1, hrunEnt, hfrFresh, hheap1,
        hE1Keys, hL1Keys, hR1Keys, hB1Keys, hE1Other, hE1Self, hSideStep,
        hB1Other, hB1Self, hmode1, hstk1, hnode1, hbase1, hloc1, hnil1, hdone1⟩ :=
      enterFork_step M (isProper := isProper) hv hEntries hDll hL hR heMem hbEq hBaseB
        hDisLR hDisML hDisMR hDisEL hDisER hNotIn rfl hdisTB hdisTF hdisBF hheap
        hmode hnode hbase hloc' hnil hdone
    let th1 := (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode
      (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir)
    have hth1Keys : th1.keys = ((entryRows ∪ ownM ∪ lh ∪ rh).insert forkNode
        (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir)).keys := by
      simp only [th1, keys_insert_eq, Finmap.keys_union, hE1Keys, hL1Keys, hR1Keys]
    have hdisT1B : th1.Disjoint baseRows1 := fun k ha hb =>
      hdisTB k (Finmap.mem_keys.mp (hth1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr hb))
    have hdisT1F : th1.Disjoint frame := fun k ha hb =>
      hdisTF k (Finmap.mem_keys.mp (hth1Keys ▸ Finmap.mem_keys.mpr ha)) hb
    have hdisBF1 : baseRows1.Disjoint frame := fun k ha hb =>
      hdisBF k (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr ha)) hb
    have hfrFresh1 : frAddr ∉ (th1 ∪ (∅ : Rows 10) ∪ baseRows1 ∪ frame).keys := by
      intro hm; apply hfrFresh
      rw [hheap, Finmap.keys_union, Finmap.keys_union]
      simp only [Finmap.keys_union, Finmap.keys_empty, Finset.union_empty, hth1Keys, hB1Keys] at hm
      exact hm
    have hheap1' : s1.heap = th1 ∪ (∅ : Rows 10) ∪ baseRows1 ∪
        frame.insert frAddr (waitForkRow (s.reg (rStk M)) forkNode eU (optPtr ([] : List ℕ).head?) .nil) := by
      simpa [optPtr] using hheap1
    have hCapChild' :
        if decide (p ∈ vertexFinset r.pts) = false then
          capL l baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + rh.keys.card) + (∅ : Rows 10).keys.card + frame.keys.card + 1) ≤ P_cap
        else
          capR r baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + lh.keys.card) + (∅ : Rows 10).keys.card + frame.keys.card + 1) ≤ P_cap := by
      rw [hentCard, Finmap.keys_empty, Finset.card_empty]
      split_ifs
      · simpa using hCapL
      · simpa using hCapR
    have hCapRet' : ∀ (l' r' : TNode M) (ownM' lh' rh' : Rows 10) (L_len R_len : ℕ),
        SubForm fl l' l → SubForm fr r' r →
        l'.Valid M → r'.Valid M → TNode.Fits fl true l' → TNode.Fits fr true r' →
        (if decide (p ∈ vertexFinset r.pts) = false then L_len = (newlyVisible l.pts l'.pts).length ∧ r' = r ∧ rh' = rh
         else L_len = (newlyVisible r.pts r'.pts).length ∧ l' = l ∧ lh' = lh) →
        R_len = (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r'.pts)).length →
        lh'.keys.card = l'.nodes + l'.entries + l'.mergerSpace →
        rh'.keys.card = r'.nodes + r'.entries + r'.mergerSpace →
        ownM'.keys.card ≤ M.C * (1 + (UpperChain l'.pts).length + (UpperChain r'.pts).length) →
        let base0 := 1 + entryRows.keys.card + lh'.keys.card + rh'.keys.card + L_len + (∅ : Rows 10).keys.card + baseRows.keys.card + frame.keys.card
        max (base0 + ownM.keys.card + 1)
          (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L_len) + base0)
               (base0 + ownM'.keys.card - L_len + 2 * R_len)) ≤ P_cap := by
      intro l' r' ownM' lh' rh' L_len R_len h1 h2 h3 h4 h3f h4f h5 h6 h7 h8 h9
      rw [hentCard, Finmap.keys_empty, Finset.card_empty]
      by_cases hs : decide (p ∈ vertexFinset r.pts) = false
      · simp only [hs, ↓reduceIte] at h5
        rcases h5 with ⟨rfl, rfl, rfl⟩; subst h6
        simpa using hCapRetL l' ownM' lh' h1 h3 h3f h7 h9
      · simp only [hs] at h5
        rcases h5 with ⟨rfl, rfl, rfl⟩; subst h6
        simpa using hCapRetR r' ownM' rh' h2 h4 h4f h8 h9
    obtain ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
        rawAddrs, wStep, hrunAfter, hcredAfter, hheap2,
        hdisT'P, hdisT'B', hdisT'F, hdisPB', hdisPF, hdisBF', hvT', hsideRem,
        hfitsL', hfitsR', hclean', hlinj', hremT', hrT', hsbT', hdeltaT', htopKeep,
        hpendKeys, hpendNd, hpendPkt, hmode2, hstk2, hnode2, hout2, hnil2, hdone2⟩ :=
      fork_raw_after_push M (isProper := isProper) (savedPendRows := ∅) (savedPendPts := []) (savedPendAddrs := [])
        hChildL hChildR hv hfitsL hfitsR hclean hlinj hEntries hEntryAddr hDll hL hR hAbOrig hsb
        heMem hbEq habB hE1Keys hE1Other hE1Self hSideStep hL1Keys hR1Keys hB1Keys hB1Other hB1Self
        rfl (fun _ h => by cases h) (by simp) List.nodup_nil
        hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn rfl
        (Finmap.disjoint_empty _).symm hdisT1B hdisT1F
        (Finmap.disjoint_empty _) (Finmap.disjoint_empty _) hdisBF1 hfrFresh1
        hheap1' hmode1 hstk1 hnode1 hbase1 hloc1 hnil1 hdone1 hCapChild' hCapRet'
    have hsubLR : SubForm fl l' l ∧ SubForm fr r' r := by
      by_cases hs : decide (p ∈ vertexFinset r.pts) = false
      · simp only [hs, ↓reduceIte] at hsideRem; exact ⟨hsideRem.2.1, hsideRem.2.2 ▸ SubForm.refl fr r⟩
      · simp only [hs] at hsideRem; exact ⟨hsideRem.2.2 ▸ SubForm.refl fl l, hsideRem.2.1⟩
    have htopKeep' : ∀ q ∈ vertexFinset t.pts, q ≠ p → topIn' ((TNode.fork l' r' dir loc' phiM' ownM').handleOf q) =
        (fun b_ => match entries.find? (fun eq_ => t.handleOf eq_.2 == b_) with
          | some eq_ => some eq_.1 | none => if b_ ∈ l.addrs then topL b_ else topR b_) (t.handleOf q) := by
      intro q hq hne
      have h1 := htopKeep q hq hne
      have hqU : q ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp (by simpa [t, TNode.pts_fork] using hq))
      obtain ⟨eQ, heQ⟩ := hEntryAddr q hqU
      have hf := fork_entries_find_eq hv hEntries heQ
      dsimp only [t] at h1 ⊢
      rw [h1, hf]; rfl
    refine ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
      rawAddrs, 60 + wStep,
      ((hrunEnt.mono le_rfl hsSz).trans hrunAfter).mono le_rfl (by simp),
      by push_cast at hcredAfter ⊢; linarith,
      hheap2, hdisT'P, hdisT'B', hdisT'F, hdisPB', hdisPF, hdisBF', hvT',
      hsubLR.1, hsubLR.2, hfitsL', hfitsR', hclean', hlinj', hremT',
      hrT', hsbT', hdeltaT', htopKeep',
      by simpa using hpendKeys, by simpa using hpendNd, by simpa using hpendPkt,
      hmode2, hstk2, hnode2, hout2, hnil2, hdone2⟩

/-- Raw deletion step popping a dead head `(oa, q)` from `pendRows` during `MODE 2` (`CLEAN`),
composing `cleanDead_step` + `fork_raw_after_push` while keeping `outRows` framed. -/
theorem fork_raw_step_cleanDead (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {capL capR : TNode M → ℕ → ℕ → ℕ}
    {l r : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode oa : ℕ} {above topIn : ℕ → Option ℕ}
    {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th pendRows outRows baseRows outerFrame : Rows 10}
    {q : Point} {restPts : List Point} {restAddrs : List ℕ} {P_cap : ℕ}
    (hChildL : ChildCapSpec M fl live capL) (hChildR : ChildCapSpec M fr live capR)
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfitsL : TNode.Fits fl true l) (hfitsR : TNode.Fits fr true r)
    (hclean : TreeClean live (.fork l r dir loc phiM ownM))
    (hlinj : LiveInj live (.fork l r dir loc phiM ownM))
    (hr : TreeRep M (.branch isProper fl fr) (.fork l r dir loc phiM ownM) forkNode above topIn leafMap headOpt th)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above topIn leafMap baseRows)
    (hqMem : q ∈ UpperChain (TNode.fork l r dir loc phiM ownM).pts)
    (hqDead : (TNode.fork l r dir loc phiM ownM).liveAt live q = false)
    (habQ : above ((TNode.fork l r dir loc phiM ownM).handleOf q) = none)
    (hpktP : Packet10 (nodeDir (.fork l r dir loc phiM ownM)) pendRows (.ptr oa) (q :: restPts) (oa :: restAddrs))
    (hpendKeys : pendRows.keys = (oa :: restAddrs).toFinset) (hpendNd : (oa :: restAddrs).Nodup)
    (hRestVis : ∀ q' ∈ restPts, q' ∈ vertexFinset (l.pts ∪ r.pts) ∧ q' ≠ q)
    (hExCard : pendRows.keys.card + outRows.keys.card ≤ (UpperChain (l.pts ∪ r.pts)).length)
    (hdisTP : th.Disjoint pendRows) (hdisTO : th.Disjoint outRows) (hdisTB : th.Disjoint baseRows) (hdisTF : th.Disjoint outerFrame)
    (hdisPO : pendRows.Disjoint outRows) (hdisPB : pendRows.Disjoint baseRows) (hdisPF : pendRows.Disjoint outerFrame)
    (hdisOB : outRows.Disjoint baseRows) (hdisOF : outRows.Disjoint outerFrame) (hdisBF : baseRows.Disjoint outerFrame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th ∪ pendRows ∪ outRows ∪ baseRows ∪ outerFrame)
    (hmode : s.reg (rMode M) = .scalar 2) (hnode : s.reg (rNode M) = .ptr forkNode)
    (hpendR : s.reg (rPend M) = .ptr oa)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5)
    (hCap : ForkRawCap M fl fr capL capR l r baseRows.keys.card outerFrame.keys.card P_cap) :
    let t := TNode.fork l r dir loc phiM ownM
    ∃ (t_st : Store (Regs M) 10) (l' r' : TNode M) (loc' : LocatorTable)
      (phiM' : ℕ) (ownM' th' pendRows' baseRows' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (head' : Option ℕ)
      (rawAddrs : List ℕ) (wStep : ℕ),
      let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
      let R := newlyVisible t.pts t'.pts
      LoopRunsTo (engine M) s t_st wStep P_cap ∧
      ((wStep + treePhi M live t') : ℤ) + (unitWeight M : ℤ) * (15 * liveCount (t'.liveAt live) R + 20) ≤
        (treePhi M live t : ℤ) + (unitWeight M : ℤ) * (17 * deadCount (t'.liveAt live) R) ∧
      t_st.heap = th' ∪ pendRows' ∪ outRows ∪ baseRows' ∪ outerFrame ∧
      th'.Disjoint pendRows' ∧ th'.Disjoint outRows ∧ th'.Disjoint baseRows' ∧ th'.Disjoint outerFrame ∧
      pendRows'.Disjoint outRows ∧ pendRows'.Disjoint baseRows' ∧ pendRows'.Disjoint outerFrame ∧
      outRows.Disjoint baseRows' ∧ baseRows'.Disjoint outerFrame ∧
      t'.Valid M ∧ SubForm fl l' l ∧ SubForm fr r' r ∧
      TNode.Fits fl true l' ∧ TNode.Fits fr true r' ∧
      TreeClean live t' ∧ LiveInj live t' ∧ TNode.TRemoval live t t' q ∧
      TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
      SubBase live t' above topIn' leafMap' baseRows' ∧
      BaseDelta t t' above baseRows baseRows' ∧
      (∀ q' ∈ vertexFinset t.pts, q' ≠ q → topIn' (t'.handleOf q') = topIn (t.handleOf q')) ∧
      pendRows'.keys = (rawAddrs ++ restAddrs).toFinset ∧ (rawAddrs ++ restAddrs).Nodup ∧
      Packet10 (nodeDir t') pendRows' (t_st.reg (rPend M)) (R ++ restPts) (rawAddrs ++ restAddrs) ∧
      t_st.reg (rMode M) = .scalar 2 ∧ t_st.reg (rStk M) = s.reg (rStk M) ∧
      t_st.reg (rNode M) = .ptr forkNode ∧ t_st.reg (rOut M) = s.reg (rOut M) ∧
      t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  cases hr with
  | fork _ _ _ _ _ _ _ _ _ _ leftNode rightNode _ topL topR leafL leafR headL headR _ lh rh entryRows entries
      hEntries hDll hEntryAddr hL hR hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn hAbOrig =>
    let t := TNode.fork l r dir loc phiM ownM
    let b := t.handleOf q
    have hqU : q ∈ UpperChain (l.pts ∪ r.pts) := by simpa [TNode.pts_fork] using hqMem
    obtain ⟨eU, heMem⟩ := hEntryAddr q hqU
    have hfindQ := fork_entries_find_eq hv hEntries heMem
    have hmQ := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_upperChain.mp hqMem))
    obtain ⟨bRow, hbLk, _, _, hb3, _, _, hb8⟩ := hsb _ hmQ
    have hbDead : bRow 3 = .scalar 1 := by
      have hlf : live b = false := by simpa [TNode.liveAt, b, t] using hqDead
      simpa [b, hlf] using hb3
    have hbTop : bRow 8 = .ptr eU := by
      have h8 := hb8 habQ
      dsimp only [b, t] at h8 ⊢
      rw [hfindQ] at h8; exact h8
    let frame := outRows ∪ outerFrame
    have hdisTFr := rows_disjoint_union_right.mpr ⟨hdisTO, hdisTF⟩
    have hdisPFr : pendRows.Disjoint frame := rows_disjoint_union_right.mpr ⟨hdisPO, hdisPF⟩
    have hdisBFr : baseRows.Disjoint frame := rows_disjoint_union_right.mpr ⟨hdisOB.symm, hdisBF⟩
    have hheapCD := hheap.trans (heap_clean_to_dead hdisOB)
    have hownCard : ownM.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) := by
      simpa [inputsAt] using M.live_space hv.2.2.2.2
    have hentCard : entryRows.keys.card = (UpperChain (l.pts ∪ r.pts)).length := by
      rw [hDll.card_eq, ← List.length_map Prod.snd, hEntries]
    obtain ⟨hCapSz0, _, _, _, _⟩ :=
      hCap l r lh rh ownM.keys.card (pendRows.keys.card + outRows.keys.card)
        (SubForm.refl fl l) (SubForm.refl fr r) hv.1 hv.2.1 hfitsL hfitsR hL.card_eq hR.card_eq hownCard hExCard
    have hsSz : s.size ≤ P_cap := by
      change s.heap.keys.card ≤ P_cap
      rw [hheapCD, rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisTFr, hdisPFr⟩, hdisBFr⟩),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTB, hdisPB⟩), rows_union_card hdisTP,
        rows_union_card hdisOF,
        fork_card_decomp (isProper := isProper) (l := l) (r := r) (dir := dir) (leftNode := leftNode) (rightNode := rightNode) (headOpt := headOpt)
          hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn, hentCard]
      omega
    obtain ⟨s1, frAddr, entryRows1, lh1, rh1, pendRows1, baseRows1, hrunCD, hfrFresh1, hheap1,
        hE1Keys, hL1Keys, hR1Keys, hB1Keys, hP1Keys, hRestNd, hPkt1,
        hE1Other, hE1Self, hSideStep, hB1Other, hB1Self0,
        hmode1, hstk1, hnode1, hbase1, hloc1, hnil1, hdone1⟩ :=
      cleanDead_step M (d := nodeDir t) (isProper := isProper) hv hEntries hDll hL hR heMem rfl rfl
        hpktP hpendKeys hpendNd hbLk hbDead hbTop hDisLR hDisML hDisMR hDisEL hDisER hNotIn rfl
        hdisTP hdisTB hdisTFr hdisPB hdisPFr hdisBFr hheapCD hmode hnode hpendR hnil hdone
    let th1 := (entryRows1 ∪ ownM ∪ lh1 ∪ rh1).insert forkNode
      (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir)
    have hth1Keys : th1.keys = ((entryRows ∪ ownM ∪ lh ∪ rh).insert forkNode
        (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir)).keys := by
      simp only [th1, keys_insert_eq, Finmap.keys_union, hE1Keys, hL1Keys, hR1Keys]
    have hP1Sub : pendRows1.keys ⊆ pendRows.keys := by
      rw [hP1Keys, hpendKeys]; intro k hk; exact List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp hk))
    have hdisT1P1 : th1.Disjoint pendRows1 := fun k ha hb =>
      hdisTP k (Finmap.mem_keys.mp (hth1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hP1Sub (Finmap.mem_keys.mpr hb)))
    have hdisT1B1 : th1.Disjoint baseRows1 := fun k ha hb =>
      hdisTB k (Finmap.mem_keys.mp (hth1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr hb))
    have hdisT1Fr : th1.Disjoint frame := fun k ha hb =>
      hdisTFr k (Finmap.mem_keys.mp (hth1Keys ▸ Finmap.mem_keys.mpr ha)) hb
    have hdisP1B1 : pendRows1.Disjoint baseRows1 := fun k ha hb =>
      hdisPB k (Finmap.mem_keys.mp (hP1Sub (Finmap.mem_keys.mpr ha))) (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr hb))
    have hdisP1Fr : pendRows1.Disjoint frame := fun k ha hb =>
      hdisPFr k (Finmap.mem_keys.mp (hP1Sub (Finmap.mem_keys.mpr ha))) hb
    have hdisB1Fr : baseRows1.Disjoint frame := fun k ha hb =>
      hdisBFr k (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr ha)) hb
    have hB1Self : ∀ row, baseRows.lookup b = some row →
        baseRows1.lookup b = some (Function.update row 8 (optPtr (if decide (q ∈ vertexFinset r.pts) then topR b else topL b))) := by
      intro row hlk; obtain rfl := Option.some.inj (hlk.symm.trans hbLk); exact hB1Self0
    have hEx1 : pendRows1.keys.card + outRows.keys.card ≤ (UpperChain (l.pts ∪ r.pts)).length :=
      (Nat.add_le_add_right (Finset.card_le_card hP1Sub) _).trans hExCard
    obtain ⟨_, hCapL, hCapR, hCapRetL, hCapRetR⟩ :=
      hCap l r lh rh ownM.keys.card (pendRows1.keys.card + outRows.keys.card)
        (SubForm.refl fl l) (SubForm.refl fr r) hv.1 hv.2.1 hfitsL hfitsR hL.card_eq hR.card_eq hownCard hEx1
    have hFrCard : frame.keys.card = outRows.keys.card + outerFrame.keys.card := rows_union_card hdisOF
    have hCapChild' :
        if decide (q ∈ vertexFinset r.pts) = false then
          capL l baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + rh.keys.card) + pendRows1.keys.card + frame.keys.card + 1) ≤ P_cap
        else
          capR r baseRows.keys.card ((1 + entryRows.keys.card + ownM.keys.card + lh.keys.card) + pendRows1.keys.card + frame.keys.card + 1) ≤ P_cap := by
      rw [hentCard, hFrCard]
      have hA : (1 + (UpperChain (l.pts ∪ r.pts)).length + ownM.keys.card + rh.keys.card) + pendRows1.keys.card + (outRows.keys.card + outerFrame.keys.card) + 1 =
          (1 + (UpperChain (l.pts ∪ r.pts)).length + ownM.keys.card + rh.keys.card) + (pendRows1.keys.card + outRows.keys.card) + outerFrame.keys.card + 1 := by omega
      have hB : (1 + (UpperChain (l.pts ∪ r.pts)).length + ownM.keys.card + lh.keys.card) + pendRows1.keys.card + (outRows.keys.card + outerFrame.keys.card) + 1 =
          (1 + (UpperChain (l.pts ∪ r.pts)).length + ownM.keys.card + lh.keys.card) + (pendRows1.keys.card + outRows.keys.card) + outerFrame.keys.card + 1 := by omega
      rw [hA, hB]; split_ifs <;> assumption
    have hCapRet' : ∀ (l' r' : TNode M) (ownM' lh' rh' : Rows 10) (L_len R_len : ℕ),
        SubForm fl l' l → SubForm fr r' r →
        l'.Valid M → r'.Valid M → TNode.Fits fl true l' → TNode.Fits fr true r' →
        (if decide (q ∈ vertexFinset r.pts) = false then L_len = (newlyVisible l.pts l'.pts).length ∧ r' = r ∧ rh' = rh
         else L_len = (newlyVisible r.pts r'.pts).length ∧ l' = l ∧ lh' = lh) →
        R_len = (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r'.pts)).length →
        lh'.keys.card = l'.nodes + l'.entries + l'.mergerSpace →
        rh'.keys.card = r'.nodes + r'.entries + r'.mergerSpace →
        ownM'.keys.card ≤ M.C * (1 + (UpperChain l'.pts).length + (UpperChain r'.pts).length) →
        let base0 := 1 + entryRows.keys.card + lh'.keys.card + rh'.keys.card + L_len + pendRows1.keys.card + baseRows.keys.card + frame.keys.card
        max (base0 + ownM.keys.card + 1)
          (max (M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length + L_len) + base0)
               (base0 + ownM'.keys.card - L_len + 2 * R_len)) ≤ P_cap := by
      intro l' r' ownM' lh' rh' L_len R_len h1 h2 h3 h4 h3f h4f h5 h6 h7 h8 h9
      rw [hentCard, hFrCard]
      have hEq : 1 + (UpperChain (l.pts ∪ r.pts)).length + lh'.keys.card + rh'.keys.card + L_len + pendRows1.keys.card +
          baseRows.keys.card + (outRows.keys.card + outerFrame.keys.card) =
          1 + (UpperChain (l.pts ∪ r.pts)).length + lh'.keys.card + rh'.keys.card + L_len +
          (pendRows1.keys.card + outRows.keys.card) + baseRows.keys.card + outerFrame.keys.card := by omega
      by_cases hs : decide (q ∈ vertexFinset r.pts) = false
      · simp only [hs, ↓reduceIte] at h5
        rcases h5 with ⟨rfl, rfl, rfl⟩; subst h6
        dsimp only; rw [hEq]; exact hCapRetL l' ownM' lh' h1 h3 h3f h7 h9
      · simp only [hs] at h5
        rcases h5 with ⟨rfl, rfl, rfl⟩; subst h6
        dsimp only; rw [hEq]; exact hCapRetR r' ownM' rh' h2 h4 h4f h8 h9
    obtain ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
        rawAddrs, wStep, hrunAfter, hcredAfter, hheap2,
        hdisT'P, hdisT'B', hdisT'Fr, hdisPB', hdisPFr', hdisBFr', hvT', hsideRem,
        hfitsL', hfitsR', hclean', hlinj', hremT', hrT', hsbT', hdeltaT', htopKeep,
        hpendKeys', hpendNd', hpendPkt', hmode2, hstk2, hnode2, hout2, hnil2, hdone2⟩ :=
      fork_raw_after_push M (isProper := isProper) (savedPendRows := pendRows1) (savedPendPts := restPts) (savedPendAddrs := restAddrs)
        hChildL hChildR hv hfitsL hfitsR hclean hlinj hEntries hEntryAddr hDll hL hR hAbOrig hsb
        heMem rfl habQ hE1Keys hE1Other hE1Self hSideStep hL1Keys hR1Keys hB1Keys hB1Other hB1Self
        hPkt1 hRestVis hP1Keys hRestNd
        hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn rfl
        hdisT1P1 hdisT1B1 hdisT1Fr hdisP1B1 hdisP1Fr hdisB1Fr hfrFresh1
        hheap1 hmode1 hstk1 hnode1 hbase1 hloc1 hnil1 hdone1 hCapChild' hCapRet'
    have hdisT'O : th'.Disjoint outRows := fun k ha hb => hdisT'Fr k ha (Finmap.mem_union.mpr (.inl hb))
    have hdisT'F : th'.Disjoint outerFrame := fun k ha hb => hdisT'Fr k ha (Finmap.mem_union.mpr (.inr hb))
    have hdisPO' : pendRows'.Disjoint outRows := fun k ha hb => hdisPFr' k ha (Finmap.mem_union.mpr (.inl hb))
    have hdisPF' : pendRows'.Disjoint outerFrame := fun k ha hb => hdisPFr' k ha (Finmap.mem_union.mpr (.inr hb))
    have hdisOB' : outRows.Disjoint baseRows'' := fun k ha hb => hdisBFr' k hb (Finmap.mem_union.mpr (.inl ha))
    have hdisBF' : baseRows''.Disjoint outerFrame := fun k ha hb => hdisBFr' k ha (Finmap.mem_union.mpr (.inr hb))
    have hheap2' : t_st.heap = th' ∪ pendRows' ∪ outRows ∪ baseRows'' ∪ outerFrame :=
      hheap2.trans (heap_clean_to_dead hdisOB').symm
    have hsubLR : SubForm fl l' l ∧ SubForm fr r' r := by
      by_cases hs : decide (q ∈ vertexFinset r.pts) = false
      · simp only [hs, ↓reduceIte] at hsideRem; exact ⟨hsideRem.2.1, hsideRem.2.2 ▸ SubForm.refl fr r⟩
      · simp only [hs] at hsideRem; exact ⟨hsideRem.2.2 ▸ SubForm.refl fl l, hsideRem.2.1⟩
    have htopKeep' : ∀ q' ∈ vertexFinset t.pts, q' ≠ q → topIn' ((TNode.fork l' r' dir loc' phiM' ownM').handleOf q') =
        (fun b_ => match entries.find? (fun eq_ => t.handleOf eq_.2 == b_) with
          | some eq_ => some eq_.1 | none => if b_ ∈ l.addrs then topL b_ else topR b_) (t.handleOf q') := by
      intro q' hq' hne
      have h1 := htopKeep q' hq' hne
      have hq'U : q' ∈ UpperChain (l.pts ∪ r.pts) := mem_upperChain.mpr (mem_vertexFinset.mp (by simpa [t, TNode.pts_fork] using hq'))
      obtain ⟨eQ, heQ⟩ := hEntryAddr q' hq'U
      have hf := fork_entries_find_eq hv hEntries heQ
      dsimp only [t] at h1 ⊢
      rw [h1, hf]; rfl
    refine ⟨t_st, l', r', loc', phiM', ownM', th', pendRows', baseRows'', topIn', leafMap', head',
      rawAddrs, 75 + wStep,
      ((hrunCD.mono le_rfl hsSz).trans hrunAfter).mono le_rfl (by simp),
      by push_cast at hcredAfter ⊢; linarith,
      hheap2', hdisT'P, hdisT'O, hdisT'B', hdisT'F, hdisPO', hdisPB', hdisPF', hdisOB', hdisBF',
      hvT', hsubLR.1, hsubLR.2, hfitsL', hfitsR', hclean', hlinj', hremT',
      hrT', hsbT', hdeltaT', htopKeep', hpendKeys', hpendNd', hpendPkt',
      hmode2, hstk2, hnode2, hout2, hnil2, hdone2⟩

/-- Full `MODE 2` (`CLEAN`) loop for a fork node: drains `pendPts` by forwarding live
points to `outRows` (`cleanLive_step`) and recursively flushing dead points
(`fork_raw_step_cleanDead`), then finishes via `cleanDone_step` into `MODE (if isProper then 3 else 1)`. -/
theorem fork_clean_runs (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {capL capR : TNode M → ℕ → ℕ → ℕ}
    {t0 t_init : TNode M} {A B : List Point} {p : Point} {forkNode : ℕ}
    {above : ℕ → Option ℕ} {outerFrame : Rows 10} {P_cap : ℕ}
    (hChildL : ChildCapSpec M fl live capL) (hChildR : ChildCapSpec M fr live capR)
    (hvInit : t_init.Valid M) (hremInit : TNode.TRemoval live t0 t_init p)
    (hBefore : UpperChain t0.pts = A ++ p :: B)
    (n : ℕ) :
    ∀ {l r : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
      {topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
      {th pendRows outRows baseRows : Rows 10}
      {outPts pendPts : List Point} {outAddrs pendAddrs : List ℕ}
      {s : Store (Regs M) 10},
      (TNode.fork l r dir loc phiM ownM).elems.card * (t_init.elems.card + 2) + pendPts.length ≤ n →
      (TNode.fork l r dir loc phiM ownM).Valid M → TNode.Fits fl true l → TNode.Fits fr true r →
      TreeClean live (TNode.fork l r dir loc phiM ownM) → LiveInj live (TNode.fork l r dir loc phiM ownM) →
      (TNode.fork l r dir loc phiM ownM).elems ⊆ t_init.elems →
      (∀ e ∈ t_init.elems, live e.1 = true → e ∈ (TNode.fork l r dir loc phiM ownM).elems) →
      UpperChain (TNode.fork l r dir loc phiM ownM).pts = A ++ outPts.reverse ++ pendPts ++ B →
      (∀ q ∈ outPts, (TNode.fork l r dir loc phiM ownM).liveAt live q = true) →
      (∀ q ∈ pendPts, above ((TNode.fork l r dir loc phiM ownM).handleOf q) = none) →
      TreeRep M (.branch isProper fl fr) (TNode.fork l r dir loc phiM ownM) forkNode above topIn leafMap headOpt th →
      SubBase live (TNode.fork l r dir loc phiM ownM) above topIn leafMap baseRows →
      pendRows.keys = pendAddrs.toFinset → pendAddrs.Nodup →
      Packet10 (nodeDir (TNode.fork l r dir loc phiM ownM)) pendRows (s.reg (rPend M)) pendPts pendAddrs →
      outRows.keys = outAddrs.toFinset → outAddrs.Nodup →
      Packet10 (nodeDir (TNode.fork l r dir loc phiM ownM)) outRows (s.reg (rOut M)) outPts outAddrs →
      th.Disjoint pendRows → th.Disjoint outRows → th.Disjoint baseRows → th.Disjoint outerFrame →
      pendRows.Disjoint outRows → pendRows.Disjoint baseRows → pendRows.Disjoint outerFrame →
      outRows.Disjoint baseRows → outRows.Disjoint outerFrame → baseRows.Disjoint outerFrame →
      s.heap = th ∪ pendRows ∪ outRows ∪ baseRows ∪ outerFrame →
      s.reg (rMode M) = .scalar 2 → s.reg (rNode M) = .ptr forkNode →
      s.reg (rNil M) = .nil → s.reg (rDone M) = .scalar 5 →
      ForkRawCap M fl fr capL capR l r baseRows.keys.card outerFrame.keys.card P_cap →
      ∃ (t_st : Store (Regs M) 10) (l' r' : TNode M) (loc' : LocatorTable)
        (phiM' : ℕ) (ownM' th' retRows baseRows' : Rows 10)
        (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (head' : Option ℕ)
        (retAddrs : List ℕ) (wLoop : ℕ),
        let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
        let R := newlyVisible t0.pts t'.pts
        LoopRunsTo (engine M) s t_st wLoop P_cap ∧
        ((wLoop + treePhi M live t') : ℤ) + (unitWeight M : ℤ) * (13 * (R.length : ℤ)) ≤
          (treePhi M live (TNode.fork l r dir loc phiM ownM) : ℤ) + (unitWeight M : ℤ) *
            (14 * (outPts.length : ℤ) + 15 * liveCount ((TNode.fork l r dir loc phiM ownM).liveAt live) pendPts -
              17 * deadCount ((TNode.fork l r dir loc phiM ownM).liveAt live) pendPts + 1) ∧
        t_st.heap = th' ∪ retRows ∪ baseRows' ∪ outerFrame ∧
        th'.Disjoint retRows ∧ th'.Disjoint baseRows' ∧ th'.Disjoint outerFrame ∧
        retRows.Disjoint baseRows' ∧ retRows.Disjoint outerFrame ∧ baseRows'.Disjoint outerFrame ∧
        retRows.keys = retAddrs.toFinset ∧ retAddrs.Nodup ∧
        Packet10 (nodeDir t') retRows (t_st.reg (rRet M)) R retAddrs ∧
        t'.Valid M ∧ SubForm fl l' l ∧ SubForm fr r' r ∧
        TNode.Fits fl true l' ∧ TNode.Fits fr true r' ∧
        TreeClean live t' ∧ LiveInj live t' ∧
        TNode.TRemoval live t0 t' p ∧
        (∀ q ∈ R, t'.liveAt live q = true) ∧
        TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
        SubBase live t' above topIn' leafMap' baseRows' ∧
        BaseDelta (TNode.fork l r dir loc phiM ownM) t' above baseRows baseRows' ∧
        (∀ q ∈ A ++ B, topIn' (t'.handleOf q) = topIn ((TNode.fork l r dir loc phiM ownM).handleOf q)) ∧
        t_st.reg (rMode M) = .scalar (if isProper then 3 else 1) ∧
        t_st.reg (rStk M) = s.reg (rStk M) ∧
        t_st.reg (rNode M) = .ptr forkNode ∧
        t_st.reg (rRet M) = optPtr retAddrs.head? ∧
        t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  induction n with
  | zero =>
    intro l r dir loc phiM ownM topIn leafMap headOpt th pendRows outRows baseRows outPts pendPts outAddrs pendAddrs s
      hmeas hv hfitsL hfitsR hclean hlinj hsubI hkeepI hSplit houtLive hpendAb hr hsb
      hpendKeys hpendNd hpendPkt houtKeys houtNd houtPkt
      hdisTP hdisTO hdisTB hdisTF hdisPO hdisPB hdisPF hdisOB hdisOF hdisBF
      hheap hmode hnode hnil hdone hCap
    have hpendNil : pendPts = [] := by
      have : pendPts.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero this
    subst hpendNil
    have hpendANil : pendAddrs = [] := by
      have := packet10_length hpendPkt; exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
    subst hpendANil
    have hpendEmpty : pendRows = ∅ := by
      apply Finmap.ext_lookup; intro k
      have hk : k ∉ pendRows.keys := by rw [hpendKeys]; simp
      exact Finmap.lookup_eq_none.mpr (fun m => hk (Finmap.mem_keys.mpr m))
    have hpendR : s.reg (rPend M) = .nil := by simpa [optPtr] using packet10_head_eq hpendPkt
    have houtR : s.reg (rOut M) = optPtr outAddrs.head? := packet10_head_eq houtPkt
    obtain ⟨hrem0, hREq⟩ := TNode.TRemoval.after_clean hremInit hBefore (by simpa [List.append_assoc] using hSplit) hsubI hkeepI hvInit
    have hfRow : ∃ fRow, (th ∪ baseRows ∪ outerFrame).lookup forkNode = some fRow ∧
        fRow 0 = .scalar (if isProper then 2 else 1) := by
      cases hr with
      | fork _ _ _ _ _ _ _ _ _ _ leftNode rightNode _ _ _ _ _ _ _ _ lh rh entryRows entries _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        refine ⟨forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir, ?_, by simp [forkNodeRow, mkRow]⟩
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    obtain ⟨fRow, hfLk, hf0⟩ := hfRow
    have hdisOAll : outRows.Disjoint (th ∪ baseRows ∪ outerFrame) :=
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisTO.symm, hdisOB⟩, hdisOF⟩
    have hheapDone : s.heap = outRows ∪ (th ∪ baseRows ∪ outerFrame) :=
      (hpendEmpty ▸ hheap).trans (heap_clean_to_done hdisTO hdisOB)
    have hSzCap : s.size ≤ P_cap := by
      cases hr with
      | fork _ _ _ _ _ _ _ _ _ _ leftNode rightNode _ _ _ _ _ _ _ _ lh rh entryRows entries hEntries hDll _ hL hR hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn _ =>
        have hownCard : ownM.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) := by
          simpa [inputsAt] using M.live_space hv.2.2.2.2
        have hentCard : entryRows.keys.card = (UpperChain (l.pts ∪ r.pts)).length := by
          rw [hDll.card_eq, ← List.length_map Prod.snd, hEntries]
        have houtLen : outRows.keys.card ≤ (UpperChain (l.pts ∪ r.pts)).length := by
          rw [houtKeys, List.toFinset_card_of_nodup houtNd, ← packet10_length houtPkt]
          have h1 : (UpperChain (l.pts ∪ r.pts)).length = A.length + outPts.length + B.length := by
            have hsp : UpperChain (l.pts ∪ r.pts) = A ++ outPts.reverse ++ B := by
              simpa [TNode.pts_fork, List.append_assoc] using hSplit
            rw [hsp]; simp; omega
          omega
        obtain ⟨hCapSz, _, _, _, _⟩ := hCap l r lh rh ownM.keys.card outRows.keys.card
          (SubForm.refl fl l) (SubForm.refl fr r) hv.1 hv.2.1 hfitsL hfitsR hL.card_eq hR.card_eq hownCard houtLen
        change s.heap.keys.card ≤ P_cap
        rw [hheapDone, rows_union_card hdisOAll, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩),
          rows_union_card hdisTB,
          fork_card_decomp (isProper := isProper) (l := l) (r := r) (dir := dir) (leftNode := leftNode) (rightNode := rightNode) (headOpt := headOpt)
            hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn, hentCard]
        omega
    obtain ⟨t_st, retRows, hrunD, hheapD, hdisRAll, hretKeys, hretNd, hretPkt, hmodeD, hstkD, hnodeD, hnilD, hdoneD⟩ :=
      cleanDone_step M (houtR ▸ houtPkt) houtKeys houtNd hfLk hf0 hdisOAll hheapDone hmode hnode hpendR houtR hnil hdone
    have hdisTR : th.Disjoint retRows := fun k ha hb => hdisRAll k hb (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl ha))))
    have hdisRB : retRows.Disjoint baseRows := fun k ha hb => hdisRAll k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
    have hdisRF : retRows.Disjoint outerFrame := fun k ha hb => hdisRAll k ha (Finmap.mem_union.mpr (.inr hb))
    have hheapD' : t_st.heap = th ∪ retRows ∪ baseRows ∪ outerFrame := by
      rw [hheapD]; apply Finmap.ext_lookup; intro k
      by_cases hr_ : k ∈ retRows
      · have hnt : k ∉ th := fun m => hdisTR k m hr_
        simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hr_, hnt]
      by_cases ht_ : k ∈ th
      · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hr_, ht_]
      by_cases hb_ : k ∈ baseRows
      · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hr_, ht_, hb_]
      · simp [Finmap.lookup_union_right, hr_, ht_, hb_]
    have huw : 400 ≤ unitWeight M := by unfold unitWeight; omega
    have houtLenEq : outAddrs.length = outPts.length := (packet10_length houtPkt).symm
    have hRlen : (newlyVisible t0.pts (TNode.fork l r dir loc phiM ownM).pts).length = outPts.length := by
      rw [← hREq, List.length_reverse]
    refine ⟨t_st, l, r, loc, phiM, ownM, th, retRows, baseRows, topIn, leafMap, headOpt,
      outAddrs.reverse, 9 * outAddrs.length + 35,
      hrunD.mono le_rfl hSzCap,
      by
        simp only [liveCount, deadCount, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero, sub_zero]
        rw [houtLenEq, hRlen]; push_cast; nlinarith,
      hheapD', hdisTR, hdisTB, hdisTF, hdisRB, hdisRF, hdisBF,
      hretKeys, hretNd, hREq ▸ hretPkt,
      hv, SubForm.refl fl l, SubForm.refl fr r, hfitsL, hfitsR, hclean, hlinj, hrem0,
      fun q hq => houtLive q (List.mem_reverse.mp (hREq ▸ hq)),
      hr, hsb, BaseDelta.refl .., fun _ _ => rfl,
      hmodeD, hstkD, hnodeD, packet10_head_eq hretPkt, hnilD, hdoneD⟩
  | succ n ih =>
    intro l r dir loc phiM ownM topIn leafMap headOpt th pendRows outRows baseRows outPts pendPts outAddrs pendAddrs s
      hmeas hv hfitsL hfitsR hclean hlinj hsubI hkeepI hSplit houtLive hpendAb hr hsb
      hpendKeys hpendNd hpendPkt houtKeys houtNd houtPkt
      hdisTP hdisTO hdisTB hdisTF hdisPO hdisPB hdisPF hdisOB hdisOF hdisBF
      hheap hmode hnode hnil hdone hCap
    let t := TNode.fork l r dir loc phiM ownM
    cases pendPts with
    | nil =>
      have hpendANil : pendAddrs = [] := by
        have := packet10_length hpendPkt; exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
      subst hpendANil
      have hpendEmpty : pendRows = ∅ := by
        apply Finmap.ext_lookup; intro k
        have hk : k ∉ pendRows.keys := by rw [hpendKeys]; simp
        exact Finmap.lookup_eq_none.mpr (fun m => hk (Finmap.mem_keys.mpr m))
      have hpendR : s.reg (rPend M) = .nil := by simpa [optPtr] using packet10_head_eq hpendPkt
      have houtR : s.reg (rOut M) = optPtr outAddrs.head? := packet10_head_eq houtPkt
      obtain ⟨hrem0, hREq⟩ := TNode.TRemoval.after_clean hremInit hBefore (by simpa [List.append_assoc] using hSplit) hsubI hkeepI hvInit
      have hfRow : ∃ fRow, (th ∪ baseRows ∪ outerFrame).lookup forkNode = some fRow ∧
          fRow 0 = .scalar (if isProper then 2 else 1) := by
        cases hr with
        | fork _ _ _ _ _ _ _ _ _ _ leftNode rightNode _ _ _ _ _ _ _ _ lh rh entryRows entries _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          refine ⟨forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt leftNode rightNode dir, ?_, by simp [forkNodeRow, mkRow]⟩
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
      obtain ⟨fRow, hfLk, hf0⟩ := hfRow
      have hdisOAll : outRows.Disjoint (th ∪ baseRows ∪ outerFrame) :=
        rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisTO.symm, hdisOB⟩, hdisOF⟩
      have hheapDone : s.heap = outRows ∪ (th ∪ baseRows ∪ outerFrame) :=
        (hpendEmpty ▸ hheap).trans (heap_clean_to_done hdisTO hdisOB)
      have hSzCap : s.size ≤ P_cap := by
        cases hr with
        | fork _ _ _ _ _ _ _ _ _ _ leftNode rightNode _ _ _ _ _ _ _ _ lh rh entryRows entries hEntries hDll _ hL hR hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn _ =>
          have hownCard : ownM.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) := by
            simpa [inputsAt] using M.live_space hv.2.2.2.2
          have hentCard : entryRows.keys.card = (UpperChain (l.pts ∪ r.pts)).length := by
            rw [hDll.card_eq, ← List.length_map Prod.snd, hEntries]
          have houtLen : outRows.keys.card ≤ (UpperChain (l.pts ∪ r.pts)).length := by
            rw [houtKeys, List.toFinset_card_of_nodup houtNd, ← packet10_length houtPkt]
            have h1 : (UpperChain (l.pts ∪ r.pts)).length = A.length + outPts.length + B.length := by
              have hsp : UpperChain (l.pts ∪ r.pts) = A ++ outPts.reverse ++ B := by
                simpa [TNode.pts_fork, List.append_assoc] using hSplit
              rw [hsp]; simp; omega
            omega
          obtain ⟨hCapSz, _, _, _, _⟩ := hCap l r lh rh ownM.keys.card outRows.keys.card
            (SubForm.refl fl l) (SubForm.refl fr r) hv.1 hv.2.1 hfitsL hfitsR hL.card_eq hR.card_eq hownCard houtLen
          change s.heap.keys.card ≤ P_cap
          rw [hheapDone, rows_union_card hdisOAll, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩),
            rows_union_card hdisTB,
            fork_card_decomp (isProper := isProper) (l := l) (r := r) (dir := dir) (leftNode := leftNode) (rightNode := rightNode) (headOpt := headOpt)
              hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn, hentCard]
          omega
      obtain ⟨t_st, retRows, hrunD, hheapD, hdisRAll, hretKeys, hretNd, hretPkt, hmodeD, hstkD, hnodeD, hnilD, hdoneD⟩ :=
        cleanDone_step M (houtR ▸ houtPkt) houtKeys houtNd hfLk hf0 hdisOAll hheapDone hmode hnode hpendR houtR hnil hdone
      have hdisTR : th.Disjoint retRows := fun k ha hb => hdisRAll k hb (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl ha))))
      have hdisRB : retRows.Disjoint baseRows := fun k ha hb => hdisRAll k ha (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
      have hdisRF : retRows.Disjoint outerFrame := fun k ha hb => hdisRAll k ha (Finmap.mem_union.mpr (.inr hb))
      have hheapD' : t_st.heap = th ∪ retRows ∪ baseRows ∪ outerFrame := by
        rw [hheapD]; apply Finmap.ext_lookup; intro k
        by_cases hr_ : k ∈ retRows
        · have hnt : k ∉ th := fun m => hdisTR k m hr_
          simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hr_, hnt]
        by_cases ht_ : k ∈ th
        · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hr_, ht_]
        by_cases hb_ : k ∈ baseRows
        · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hr_, ht_, hb_]
        · simp [Finmap.lookup_union_right, hr_, ht_, hb_]
      have huw : 400 ≤ unitWeight M := by unfold unitWeight; omega
      have houtLenEq : outAddrs.length = outPts.length := (packet10_length houtPkt).symm
      have hRlen : (newlyVisible t0.pts t.pts).length = outPts.length := by
        rw [← hREq, List.length_reverse]
      refine ⟨t_st, l, r, loc, phiM, ownM, th, retRows, baseRows, topIn, leafMap, headOpt,
        outAddrs.reverse, 9 * outAddrs.length + 35,
        hrunD.mono le_rfl hSzCap,
        by
          simp only [liveCount, deadCount, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero, sub_zero]
          rw [houtLenEq, hRlen]; push_cast; nlinarith,
        hheapD', hdisTR, hdisTB, hdisTF, hdisRB, hdisRF, hdisBF,
        hretKeys, hretNd, hREq ▸ hretPkt,
        hv, SubForm.refl fl l, SubForm.refl fr r, hfitsL, hfitsR, hclean, hlinj, hrem0,
        fun q hq => houtLive q (List.mem_reverse.mp (hREq ▸ hq)),
        hr, hsb, BaseDelta.refl .., fun _ _ => rfl,
        hmodeD, hstkD, hnodeD, packet10_head_eq hretPkt, hnilD, hdoneD⟩
    | cons q restPts =>
      cases pendAddrs with
      | nil => have := packet10_length hpendPkt; simp at this
      | cons oa restAddrs =>
        have hpendR : s.reg (rPend M) = .ptr oa := by simpa [optPtr] using packet10_head_eq hpendPkt
        have houtR : s.reg (rOut M) = optPtr outAddrs.head? := packet10_head_eq houtPkt
        have hqMem : q ∈ UpperChain t.pts := by rw [hSplit]; simp
        have hExCard : pendRows.keys.card + outRows.keys.card ≤ (UpperChain (l.pts ∪ r.pts)).length := by
          rw [hpendKeys, houtKeys, List.toFinset_card_of_nodup hpendNd, List.toFinset_card_of_nodup houtNd,
            ← packet10_length hpendPkt, ← packet10_length houtPkt]
          have hlen := congrArg List.length hSplit
          simp only [TNode.pts_fork, List.length_append, List.length_reverse, List.length_cons] at hlen ⊢
          omega
        cases hqLive : t.liveAt live q with
        | true =>
          have hmQ := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_upperChain.mp hqMem))
          obtain ⟨bRow, hbLk, _, _, hb3, _, _, _⟩ := hsb _ hmQ
          have hbLive : bRow 3 = .nil := by
            have hlt : live (t.handleOf q) = true := by simpa [TNode.liveAt] using hqLive
            simpa [hlt] using hb3
          have hdisPTF : pendRows.Disjoint (th ∪ outerFrame) := rows_disjoint_union_right.mpr ⟨hdisTP.symm, hdisPF⟩
          have hdisOTF : outRows.Disjoint (th ∪ outerFrame) := rows_disjoint_union_right.mpr ⟨hdisTO.symm, hdisOF⟩
          have hheapLive : s.heap = pendRows ∪ outRows ∪ baseRows ∪ (th ∪ outerFrame) :=
            hheap.trans (heap_clean_to_live hdisTP hdisTO hdisTB)
          have hSzCap : s.size ≤ P_cap := by
            cases hr with
            | fork _ _ _ _ _ _ _ _ _ _ leftNode rightNode _ _ _ _ _ _ _ _ lh rh entryRows entries hEntries hDll _ hL hR hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn _ =>
              have hownCard : ownM.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) := by
                simpa [inputsAt] using M.live_space hv.2.2.2.2
              have hentCard : entryRows.keys.card = (UpperChain (l.pts ∪ r.pts)).length := by
                rw [hDll.card_eq, ← List.length_map Prod.snd, hEntries]
              obtain ⟨hCapSz, _, _, _, _⟩ := hCap l r lh rh ownM.keys.card (pendRows.keys.card + outRows.keys.card)
                (SubForm.refl fl l) (SubForm.refl fr r) hv.1 hv.2.1 hfitsL hfitsR hL.card_eq hR.card_eq hownCard hExCard
              change s.heap.keys.card ≤ P_cap
              rw [hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisTF, hdisPF⟩, hdisOF⟩, hdisBF⟩),
                rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisTB, hdisPB⟩, hdisOB⟩),
                rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTO, hdisPO⟩), rows_union_card hdisTP,
                fork_card_decomp (isProper := isProper) (l := l) (r := r) (dir := dir) (leftNode := leftNode) (rightNode := rightNode) (headOpt := headOpt)
                  hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn, hentCard]
              omega
          obtain ⟨s1, pendRows1, outRows1, hrunL, hheap1, hP1Keys, hO1Keys, hO1Nd,
              hdisP1O1, hdisP1B, hdisP1TF, hdisO1B, hdisO1TF, hPkt1, hOut1,
              hmode1, hstk1, hnode1, hpend1, hout1, hnil1, hdone1⟩ :=
            cleanLive_step M (d := nodeDir t) (hpendR ▸ hpendPkt) hpendKeys hpendNd
              (houtR ▸ houtPkt) houtKeys houtNd hbLk hbLive
              hdisPO hdisPB hdisPTF hdisOB hdisOTF hheapLive hmode hpendR houtR hnil hdone
          have hdisTP1 : th.Disjoint pendRows1 := fun k ha hb => hdisP1TF k hb (Finmap.mem_union.mpr (.inl ha))
          have hdisPF1 : pendRows1.Disjoint outerFrame := fun k ha hb => hdisP1TF k ha (Finmap.mem_union.mpr (.inr hb))
          have hdisTO1 : th.Disjoint outRows1 := fun k ha hb => hdisO1TF k hb (Finmap.mem_union.mpr (.inl ha))
          have hdisOF1 : outRows1.Disjoint outerFrame := fun k ha hb => hdisO1TF k ha (Finmap.mem_union.mpr (.inr hb))
          have hheap1' : s1.heap = th ∪ pendRows1 ∪ outRows1 ∪ baseRows ∪ outerFrame :=
            hheap1.trans (heap_clean_to_live hdisTP1 hdisTO1 hdisTB).symm
          have hSplit1 : UpperChain t.pts = A ++ (q :: outPts).reverse ++ restPts ++ B := by
            rw [hSplit]; simp [List.append_assoc]
          have hmeas1 : t.elems.card * (t_init.elems.card + 2) + restPts.length ≤ n := by
            dsimp only [t]; simp only [List.length_cons] at hmeas; omega
          obtain ⟨t_st, l', r', loc', phiM', ownM', th', retRows, baseRows', topIn', leafMap', head',
              retAddrs, wRest, hrunRest, hcredRest, hheap2,
              hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
              hretKeys, hretNd, hretPkt, hv', hsubL', hsubR', hfitsL', hfitsR', hclean', hlinj', hrem0,
              hRlive, hr', hsb', hdelta', htopKeep', hmode2, hstk2, hnode2, hret2, hnil2, hdone2⟩ :=
            ih hmeas1 hv hfitsL hfitsR hclean hlinj hsubI hkeepI hSplit1
              (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hqLive) (houtLive x))
              (fun x hx => hpendAb x (.tail _ hx))
              hr hsb hP1Keys (List.nodup_cons.mp hpendNd).2 (hpend1 ▸ hPkt1)
              hO1Keys hO1Nd (by simpa [optPtr, hout1] using hOut1)
              hdisTP1 hdisTO1 hdisTB hdisTF hdisP1O1 hdisP1B hdisPF1 hdisO1B hdisOF1 hdisBF
              hheap1' hmode1 (hnode1.trans hnode) hnil1 hdone1 hCap
          have huw : 400 ≤ unitWeight M := by unfold unitWeight; omega
          have hLC : liveCount (t.liveAt live) (q :: restPts) = liveCount (t.liveAt live) restPts + 1 := by
            simp [liveCount, hqLive]
          have hDC : deadCount (t.liveAt live) (q :: restPts) = deadCount (t.liveAt live) restPts := by
            simp [deadCount, hqLive]
          refine ⟨t_st, l', r', loc', phiM', ownM', th', retRows, baseRows', topIn', leafMap', head',
            retAddrs, 35 + wRest,
            ((hrunL.mono le_rfl hSzCap).trans hrunRest).mono le_rfl (by simp),
            by
              rw [hLC, hDC]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hcredRest ⊢
              push_cast at hcredRest ⊢; nlinarith,
            hheap2, hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
            hretKeys, hretNd, hretPkt, hv', hsubL', hsubR', hfitsL', hfitsR', hclean', hlinj', hrem0,
            hRlive, hr', hsb', hdelta', htopKeep', hmode2, hstk2.trans hstk1, hnode2, hret2, hnil2, hdone2⟩
        | false =>
          have hndT : (UpperChain t.pts).Nodup := upperChain_nodup' _
          have hRestVis : ∀ q' ∈ restPts, q' ∈ vertexFinset (l.pts ∪ r.pts) ∧ q' ≠ q := by
            intro q' hq'
            have hq'In : q' ∈ UpperChain t.pts := by rw [hSplit]; simp [hq']
            refine ⟨by simpa [t, TNode.pts_fork] using mem_vertexFinset.mpr (mem_upperChain.mp hq'In), ?_⟩
            intro eq; subst eq
            rw [hSplit] at hndT
            have hsp : A ++ outPts.reverse ++ q' :: restPts ++ B = (A ++ outPts.reverse) ++ q' :: (restPts ++ B) := by
              simp [List.append_assoc]
            rw [hsp, List.nodup_append] at hndT
            exact (List.nodup_cons.mp hndT.2.1).1 (List.mem_append_left _ hq')
          obtain ⟨s1, l1, r1, loc1, phiM1, ownM1, th1, pendRows1, baseRows1, topIn1, leafMap1, head1,
              rawAddrs, wRaw, hrunRaw, hcredRaw, hheap1,
              hdisT1P1, hdisT1O, hdisT1B1, hdisT1F, hdisP1O, hdisP1B1, hdisP1F, hdisOB1, hdisB1F,
              hv1, hsubL1, hsubR1, hfitsL1, hfitsR1, hclean1, hlinj1, hrem1,
              hr1, hsb1, hdelta1, htopKeep1, hP1Keys, hP1Nd, hP1Pkt,
              hmode1, hstk1, hnode1, hout1, hnil1, hdone1⟩ :=
            fork_raw_step_cleanDead M hChildL hChildR hv hfitsL hfitsR hclean hlinj hr hsb
              hqMem hqLive (hpendAb q (.head _)) (hpendR ▸ hpendPkt) hpendKeys hpendNd hRestVis hExCard
              hdisTP hdisTO hdisTB hdisTF hdisPO hdisPB hdisPF hdisOB hdisOF hdisBF
              hheap hmode hnode hpendR hnil hdone hCap
          let t1 := TNode.fork l1 r1 dir loc1 phiM1 ownM1
          let R1 := newlyVisible t.pts t1.pts
          have hSplit1 : UpperChain t1.pts = A ++ outPts.reverse ++ (R1 ++ restPts) ++ B := by
            have hsp : UpperChain t.pts = (A ++ outPts.reverse) ++ q :: (restPts ++ B) := by
              rw [hSplit]; simp [List.append_assoc]
            have hsp1 := hrem1.splice hsp
            simpa [t, t1, R1, List.append_assoc] using hsp1
          have hOutNeQ : ∀ x ∈ outPts, x ∈ vertexFinset t.pts ∧ x ≠ q := by
            intro x hx
            have hxR : x ∈ outPts.reverse := List.mem_reverse.mpr hx
            have hxIn : x ∈ UpperChain t.pts := by rw [hSplit]; simp [hxR]
            refine ⟨mem_vertexFinset.mpr (mem_upperChain.mp hxIn), ?_⟩
            intro eq; subst eq
            rw [hSplit] at hndT
            have hsp : A ++ outPts.reverse ++ x :: restPts ++ B = (A ++ outPts.reverse) ++ x :: (restPts ++ B) := by
              simp [List.append_assoc]
            rw [hsp, List.nodup_append] at hndT
            exact hndT.2.2 x (List.mem_append_right _ hxR) x List.mem_cons_self rfl
          have hABNeQ : ∀ x ∈ A ++ B, x ∈ vertexFinset t.pts ∧ x ≠ q := by
            intro x hx
            have hxIn : x ∈ UpperChain t.pts := by
              rw [hSplit]; rcases List.mem_append.mp hx with hA | hB
              · simp [hA]
              · simp [hB]
            refine ⟨mem_vertexFinset.mpr (mem_upperChain.mp hxIn), ?_⟩
            intro eq; subst eq
            rw [hSplit] at hndT
            have hsp : A ++ outPts.reverse ++ x :: restPts ++ B = (A ++ outPts.reverse) ++ x :: (restPts ++ B) := by
              simp [List.append_assoc]
            rw [hsp, List.nodup_append] at hndT
            rcases List.mem_append.mp hx with hA | hB
            · exact hndT.2.2 x (List.mem_append_left _ hA) x List.mem_cons_self rfl
            · exact (List.nodup_cons.mp hndT.2.1).1 (List.mem_append_right _ hB)
          have houtPkt1 : Packet10 (nodeDir t1) outRows (s1.reg (rOut M)) outPts outAddrs := by
            rw [hout1]
            refine packet10_congr_dir houtPkt fun x hx => ?_
            obtain ⟨hxV, hxNe⟩ := hOutNeQ x hx
            exact (TRemoval.handleOf_eq hv hrem1 hxV hxNe).2
          have houtLive1 : ∀ x ∈ outPts, t1.liveAt live x = true := by
            intro x hx
            obtain ⟨hxV, hxNe⟩ := hOutNeQ x hx
            have hEq := (TRemoval.handleOf_eq hv hrem1 hxV hxNe).2
            simpa [TNode.liveAt, t1, hEq] using houtLive x hx
          have hpendAb1 : ∀ x ∈ R1 ++ restPts, above (t1.handleOf x) = none := by
            intro x hx
            rcases List.mem_append.mp hx with hR | hS
            · by_contra hne
              cases hr with
              | fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hAbOrig =>
                obtain ⟨q0, hq0V, hq0Eq⟩ := hAbOrig (t1.handleOf x) hne
                have hxV1 : x ∈ vertexFinset t1.pts := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hR).1)
                have hxm := hrem1.subset (TNode.handleOf_mem (t := t1) (upperVertices_subset _ (mem_vertexFinset.mp hxV1)))
                have hq0m := TNode.handleOf_mem (t := t) ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hq0V))
                have hEqPt : x = q0 := congrArg Prod.snd (hv.addr_unique hxm hq0m hq0Eq.symm)
                have hxNot : x ∉ UpperChain t.pts := by simpa using (List.mem_filter.mp hR).2
                exact hxNot (hEqPt ▸ (by simpa [t, TNode.pts_fork] using mem_upperChain.mpr (mem_vertexFinset.mp hq0V)))
            · obtain ⟨hxV, hxNe⟩ := hRestVis x hS
              have hEq := (TRemoval.handleOf_eq hv hrem1 (by simpa [t, TNode.pts_fork] using hxV) hxNe).2
              rw [hEq]; exact hpendAb x (.tail _ hS)
          have hkeepI1 : ∀ e ∈ t_init.elems, live e.1 = true → e ∈ t1.elems := by
            intro e he hl
            have heT := hkeepI e he hl
            have heNe : e.2 ≠ q := by
              intro eq
              have hqV : q ∈ vertexFinset t.pts := mem_vertexFinset.mpr (mem_upperChain.mp hqMem)
              have hmQ := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp hqV))
              have heT' : (e.1, q) ∈ t.elems := by rwa [← eq]
              have haddr := hv.visible_unique hqV heT' hmQ
              have hlf : live (t.handleOf q) = false := by simpa [TNode.liveAt] using hqLive
              rw [haddr, hlf] at hl; cases hl
            exact hrem1.preserve e heT heNe (.inl hl)
          have hcardDrop : t1.elems.card + 1 ≤ t.elems.card := by
            have hmQ := TNode.handleOf_mem (t := t) (upperVertices_subset _ (mem_upperChain.mp hqMem))
            have hnot1 : (t.handleOf q, q) ∉ t1.elems := fun m => hrem1.absent (mem_image.mpr ⟨_, m, rfl⟩)
            have hsubE : t1.elems ⊆ t.elems.erase (t.handleOf q, q) :=
              fun e he => mem_erase.mpr ⟨fun eq => hnot1 (eq ▸ he), hrem1.subset he⟩
            have h1 := (Finset.card_le_card hsubE).trans_eq (Finset.card_erase_of_mem hmQ)
            have hpos : 1 ≤ t.elems.card := Finset.one_le_card.mpr ⟨_, hmQ⟩
            omega
          have hR1Len : R1.length ≤ t_init.elems.card := by
            have h1 : R1.length ≤ (UpperChain t1.pts).length := List.length_filter_le ..
            have h2 : (UpperChain t1.pts).length = (vertexFinset t1.pts).card := by
              rw [← List.toFinset_card_of_nodup (upperChain_nodup' _)]
              congr 1; ext x; simp [mem_vertexFinset]
            have h3 : (vertexFinset t1.pts).card ≤ t1.elems.card := vertexFinset_card_le_elems t1
            have h4 : t1.elems.card ≤ t_init.elems.card := Finset.card_le_card (hrem1.subset.trans hsubI)
            omega
          have hmeas1 : t1.elems.card * (t_init.elems.card + 2) + (R1 ++ restPts).length ≤ n := by
            rw [List.length_append]
            have hmul : (t1.elems.card + 1) * (t_init.elems.card + 2) ≤ t.elems.card * (t_init.elems.card + 2) :=
              Nat.mul_le_mul_right _ hcardDrop
            simp only [List.length_cons] at hmeas
            nlinarith
          have hCap1 : ForkRawCap M fl fr capL capR l1 r1 baseRows1.keys.card outerFrame.keys.card P_cap := by
            rw [hdelta1.keys_eq]; exact hCap.mono hsubL1 hsubR1
          obtain ⟨t_st, l', r', loc', phiM', ownM', th', retRows, baseRows', topIn', leafMap', head',
              retAddrs, wRest, hrunRest, hcredRest, hheap2,
              hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
              hretKeys, hretNd, hretPkt, hv', hsubL', hsubR', hfitsL', hfitsR', hclean', hlinj', hrem0,
              hRlive, hr', hsb', hdelta', htopKeep', hmode2, hstk2, hnode2, hret2, hnil2, hdone2⟩ :=
            ih hmeas1 hv1 hfitsL1 hfitsR1 hclean1 hlinj1 (hrem1.subset.trans hsubI) hkeepI1 hSplit1
              houtLive1 hpendAb1 hr1 hsb1 hP1Keys hP1Nd hP1Pkt houtKeys houtNd houtPkt1
              hdisT1P1 hdisT1O hdisT1B1 hdisT1F hdisP1O hdisP1B1 hdisP1F hdisOB1 hdisOF hdisB1F
              hheap1 hmode1 hnode1 hnil1 hdone1 hCap1
          have hRestAgree : ∀ x ∈ restPts, t1.liveAt live x = t.liveAt live x := by
            intro x hx
            obtain ⟨hxV, hxNe⟩ := hRestVis x hx
            have hEq := (TRemoval.handleOf_eq hv hrem1 (by simpa [t, TNode.pts_fork] using hxV) hxNe).2
            simp [TNode.liveAt, t1, t, hEq]
          have hLC1 : liveCount (t1.liveAt live) (R1 ++ restPts) =
              liveCount (t1.liveAt live) R1 + liveCount (t.liveAt live) restPts := by
            have hfl : restPts.filter (t1.liveAt live) = restPts.filter (t.liveAt live) := List.filter_congr hRestAgree
            unfold liveCount; rw [List.filter_append, List.length_append, Nat.cast_add, hfl]
          have hDC1 : deadCount (t1.liveAt live) (R1 ++ restPts) =
              deadCount (t1.liveAt live) R1 + deadCount (t.liveAt live) restPts := by
            have hfl : restPts.filter (fun p => !(t1.liveAt live p)) = restPts.filter (fun p => !(t.liveAt live p)) :=
              List.filter_congr (fun x hx => by rw [hRestAgree x hx])
            unfold deadCount; rw [List.filter_append, List.length_append, Nat.cast_add, hfl]
          have hLC0 : liveCount (t.liveAt live) (q :: restPts) = liveCount (t.liveAt live) restPts := by
            simp [liveCount, hqLive]
          have hDC0 : deadCount (t.liveAt live) (q :: restPts) = deadCount (t.liveAt live) restPts + 1 := by
            simp [deadCount, hqLive]
          have htopKeepFull : ∀ x ∈ A ++ B, topIn' ((TNode.fork l' r' dir loc' phiM' ownM').handleOf x) = topIn (t.handleOf x) := by
            intro x hx
            obtain ⟨hxV, hxNe⟩ := hABNeQ x hx
            have hEq1 := (TRemoval.handleOf_eq hv hrem1 hxV hxNe).2
            exact (htopKeep' x hx).trans (htopKeep1 x hxV hxNe)
          refine ⟨t_st, l', r', loc', phiM', ownM', th', retRows, baseRows', topIn', leafMap', head',
            retAddrs, wRaw + wRest,
            (hrunRaw.trans hrunRest).mono le_rfl (by simp),
            by
              rw [hLC1, hDC1] at hcredRest
              rw [hLC0, hDC0]
              have huw : (0 : ℤ) ≤ unitWeight M := Int.natCast_nonneg _
              push_cast at hcredRaw hcredRest ⊢
              nlinarith,
            hheap2, hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
            hretKeys, hretNd, hretPkt, hv', hsubL'.trans hsubL1, hsubR'.trans hsubR1,
            hfitsL', hfitsR', hclean', hlinj', hrem0, hRlive, hr', hsb',
            hdelta1.trans hrem1.addrs_subset hdelta', htopKeepFull,
            hmode2, hstk2.trans hstk1, hnode2, hret2, hnil2, hdone2⟩

/-- Combined `enterFork` + `CLEAN` loop for any fork (both ordinary `isProper = false`
and proper `isProper = true`), landing in `MODE (if isProper then 3 else 1)` with
`13 * R.length + 19` units of spare credit. -/
theorem fork_enter_and_clean (M : PhysMerger) {live : ℕ → Bool} {isProper : Bool} {fl fr : Form}
    {capL capR : TNode M → ℕ → ℕ → ℕ}
    {l r : TNode M} {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {forkNode b : ℕ} {above topIn : ℕ → Option ℕ}
    {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th baseRows frame : Rows 10} {p : Point} {P_cap : ℕ}
    (hChildL : ChildCapSpec M fl live capL) (hChildR : ChildCapSpec M fr live capR)
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfitsL : TNode.Fits fl true l) (hfitsR : TNode.Fits fr true r)
    (hclean : TreeClean live (.fork l r dir loc phiM ownM))
    (hlinj : LiveInj live (.fork l r dir loc phiM ownM))
    (hr : TreeRep M (.branch isProper fl fr) (.fork l r dir loc phiM ownM) forkNode above topIn leafMap headOpt th)
    (hsb : SubBase live (.fork l r dir loc phiM ownM) above topIn leafMap baseRows)
    (hpMem : p ∈ UpperChain (TNode.fork l r dir loc phiM ownM).pts)
    (hbEq : b = (TNode.fork l r dir loc phiM ownM).handleOf p)
    (habB : above b = none)
    (hdisTB : th.Disjoint baseRows) (hdisTF : th.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 0) (hnode : s.reg (rNode M) = .ptr forkNode)
    (hbase : s.reg (rBase M) = .ptr b) (hloc : s.reg (rLoc M) = optPtr (topIn b))
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5)
    (hCap : ForkRawCap M fl fr capL capR l r baseRows.keys.card frame.keys.card P_cap) :
    let t := TNode.fork l r dir loc phiM ownM
    ∃ (t_st : Store (Regs M) 10) (l' r' : TNode M) (loc' : LocatorTable)
      (phiM' : ℕ) (ownM' th' retRows baseRows' : Rows 10)
      (topIn' : ℕ → Option ℕ) (leafMap' : ℕ → Option (ℕ × ℕ)) (head' : Option ℕ)
      (retAddrs : List ℕ) (w : ℕ),
      let t' : TNode M := .fork l' r' dir loc' phiM' ownM'
      let R := newlyVisible t.pts t'.pts
      LoopRunsTo (engine M) s t_st w P_cap ∧
      w + treePhi M live t' + unitWeight M * (13 * R.length + 19) ≤ treePhi M live t ∧
      t_st.heap = th' ∪ retRows ∪ baseRows' ∪ frame ∧
      th'.Disjoint retRows ∧ th'.Disjoint baseRows' ∧ th'.Disjoint frame ∧
      retRows.Disjoint baseRows' ∧ retRows.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      retRows.keys = retAddrs.toFinset ∧ retAddrs.Nodup ∧
      Packet10 (nodeDir t') retRows (t_st.reg (rRet M)) R retAddrs ∧
      t'.Valid M ∧ SubForm fl l' l ∧ SubForm fr r' r ∧
      TNode.Fits fl true l' ∧ TNode.Fits fr true r' ∧
      TreeClean live t' ∧ LiveInj live t' ∧ TNode.TRemoval live t t' p ∧
      (∀ q ∈ R, t'.liveAt live q = true) ∧
      TreeRep M (.branch isProper fl fr) t' forkNode above topIn' leafMap' head' th' ∧
      SubBase live t' above topIn' leafMap' baseRows' ∧
      BaseDelta t t' above baseRows baseRows' ∧
      (∀ q ∈ vertexFinset t.pts, q ≠ p → topIn' (t.handleOf q) = topIn (t.handleOf q)) ∧
      t_st.reg (rMode M) = .scalar (if isProper then 3 else 1) ∧
      t_st.reg (rStk M) = s.reg (rStk M) ∧
      t_st.reg (rNode M) = .ptr forkNode ∧
      t_st.reg (rRet M) = optPtr retAddrs.head? ∧
      t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  let t := TNode.fork l r dir loc phiM ownM
  obtain ⟨A, B, hBefore⟩ := List.append_of_mem hpMem
  obtain ⟨s1, l1, r1, loc1, phiM1, ownM1, th1, pendRows1, baseRows1, topIn1, leafMap1, head1,
      rawAddrs, wEnt, hrunEnt, hcredEnt, hheap1,
      hdisT1P, hdisT1B1, hdisT1F, hdisPB1, hdisPF, hdisB1F,
      hv1, hsubL1, hsubR1, hfitsL1, hfitsR1, hclean1, hlinj1, hrem1,
      hr1, hsb1, hdelta1, htopKeep1, hP1Keys, hP1Nd, hP1Pkt,
      hmode1, hstk1, hnode1, hout1, hnil1, hdone1⟩ :=
    fork_raw_step_enter M hChildL hChildR hv hfitsL hfitsR hclean hlinj hr hsb
      hpMem hbEq habB hdisTB hdisTF hdisBF hheap hmode hnode hbase hloc hnil hdone hCap
  let t1 := TNode.fork l1 r1 dir loc1 phiM1 ownM1
  let R1 := newlyVisible t.pts t1.pts
  have hSplit1 : UpperChain t1.pts = A ++ ([] : List Point).reverse ++ R1 ++ B := by
    simpa [t, t1, R1, List.append_assoc] using hrem1.splice hBefore
  have hpendAb1 : ∀ q ∈ R1, above (t1.handleOf q) = none := by
    intro q hq
    by_contra hne
    cases hr with
    | fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hAbOrig =>
      obtain ⟨q0, hq0V, hq0Eq⟩ := hAbOrig (t1.handleOf q) hne
      have hqV1 : q ∈ vertexFinset t1.pts := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
      have hqm := hrem1.subset (TNode.handleOf_mem (t := t1) (upperVertices_subset _ (mem_vertexFinset.mp hqV1)))
      have hq0m := TNode.handleOf_mem (t := t) ((TNode.pts_fork ..) ▸ upperVertices_subset _ (mem_vertexFinset.mp hq0V))
      have hEqPt : q = q0 := congrArg Prod.snd (hv.addr_unique hqm hq0m hq0Eq.symm)
      have hqNot : q ∉ UpperChain t.pts := by simpa using (List.mem_filter.mp hq).2
      exact hqNot (hEqPt ▸ (by simpa [t, TNode.pts_fork] using mem_upperChain.mpr (mem_vertexFinset.mp hq0V)))
  have hheap1' : s1.heap = th1 ∪ pendRows1 ∪ (∅ : Rows 10) ∪ baseRows1 ∪ frame := by
    simpa using hheap1
  have hCap1 : ForkRawCap M fl fr capL capR l1 r1 baseRows1.keys.card frame.keys.card P_cap := by
    rw [hdelta1.keys_eq]; exact hCap.mono hsubL1 hsubR1
  obtain ⟨t_st, l', r', loc', phiM', ownM', th', retRows, baseRows', topIn', leafMap', head',
      retAddrs, wLoop, hrunLoop, hcredLoop, hheap2,
      hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
      hretKeys, hretNd, hretPkt, hv', hsubL', hsubR', hfitsL', hfitsR', hclean', hlinj', hrem0,
      hRlive, hr', hsb', hdelta', htopKeep', hmode2, hstk2, hnode2, hret2, hnil2, hdone2⟩ :=
    fork_clean_runs M (isProper := isProper) (t0 := t) (t_init := t1)
      hChildL hChildR hv1 hrem1 hBefore
      (t1.elems.card * (t1.elems.card + 2) + R1.length)
      le_rfl hv1 hfitsL1 hfitsR1 hclean1 hlinj1 Subset.rfl (fun _ he _ => he) hSplit1
      (fun _ h => by cases h) hpendAb1 hr1 hsb1
      hP1Keys hP1Nd hP1Pkt (by simp) List.nodup_nil hout1
      hdisT1P (Finmap.disjoint_empty _).symm hdisT1B1 hdisT1F
      (Finmap.disjoint_empty _).symm hdisPB1 hdisPF
      (Finmap.disjoint_empty _) (Finmap.disjoint_empty _) hdisB1F
      hheap1' hmode1 hnode1 hnil1 hdone1 hCap1
  have htopFull : ∀ q ∈ vertexFinset t.pts, q ≠ p →
      topIn' (t.handleOf q) = topIn (t.handleOf q) := by
    intro q hq hne
    have hqCh : q ∈ UpperChain t.pts := mem_upperChain.mpr (mem_vertexFinset.mp hq)
    have hqAB : q ∈ A ++ B := by
      rw [hBefore] at hqCh; simp only [List.mem_append, List.mem_cons] at hqCh ⊢
      rcases hqCh with hA | rfl | hB
      · exact .inl hA
      · exact (hne rfl).elim
      · exact .inr hB
    have hEqFinal := (TRemoval.handleOf_eq hv hrem0 hq hne).2
    calc topIn' (t.handleOf q)
        = topIn' ((TNode.fork l' r' dir loc' phiM' ownM').handleOf q) := by rw [hEqFinal]
      _ = topIn1 (t1.handleOf q) := htopKeep' q hqAB
      _ = topIn (t.handleOf q) := htopKeep1 q hq hne
  refine ⟨t_st, l', r', loc', phiM', ownM', th', retRows, baseRows', topIn', leafMap', head',
    retAddrs, wEnt + wLoop,
    (hrunEnt.trans hrunLoop).mono le_rfl (by simp),
    by
      have hInt : ((wEnt + wLoop + treePhi M live (TNode.fork l' r' dir loc' phiM' ownM') +
          unitWeight M * (13 * (newlyVisible t.pts (TNode.fork l' r' dir loc' phiM' ownM').pts).length + 19)) : ℤ) ≤
          (treePhi M live t : ℤ) := by
        simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add] at hcredLoop
        linarith
      exact_mod_cast hInt,
    hheap2, hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
    hretKeys, hretNd, hretPkt, hv', hsubL'.trans hsubL1, hsubR'.trans hsubR1,
    hfitsL', hfitsR', hclean', hlinj', hrem0, hRlive, hr', hsb',
    hdelta1.trans hrem1.addrs_subset hdelta', htopFull,
    hmode2, hstk2.trans hstk1, hnode2, hret2, hnil2, hdone2⟩

/-- Ordinary fork (`isProper = false`) deletion specification: directly wraps
`fork_enter_and_clean` given a peak-space cap witness `hCapFn`. -/
theorem ordinaryFork_delAt (M : PhysMerger) {fl fr : Form} {live : ℕ → Bool}
    {capL capR capF : TNode M → ℕ → ℕ → ℕ}
    (hChildL : ChildCapSpec M fl live capL) (hChildR : ChildCapSpec M fr live capR)
    (hCapFn : ∀ (l r : TNode M) (dir loc phiM ownM nB nF),
      (TNode.fork l r dir loc phiM ownM).Valid M →
      TNode.Fits fl true l → TNode.Fits fr true r →
      ForkRawCap M fl fr capL capR l r nB nF (capF (.fork l r dir loc phiM ownM) nB nF)) :
    ChildCapSpec M (.branch false fl fr) live capF := by
  intro t rootNd b above topIn leafMap headOpt th baseRows frame p s
    hv hfits hclean hlinj hr hsb hpMem hbEq habB hdisTB hdisTF hdisBF
    hheap hmode hnode hbase hloc hnil hdone
  cases t with
  | leaf xs => cases hfits
  | fork l r dir loc phiM ownM =>
    obtain ⟨hfitsL, hfitsR, _⟩ := hfits
    obtain ⟨t_st, l', r', loc', phiM', ownM', th', retRows, baseRows', topIn', leafMap', head',
        retAddrs, w, hrun, hphi, hheap', hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
        hretKeys, hretNd, hretPkt, hv', hsubL', hsubR', hfitsL', hfitsR', hclean', _, hrem,
        hRlive, hr', hsb', hdelta', htopKeep, hmode', hstk', _, hret', hnil', hdone'⟩ :=
      fork_enter_and_clean M (isProper := false) hChildL hChildR hv hfitsL hfitsR hclean hlinj
        hr hsb hpMem hbEq habB hdisTB hdisTF hdisBF hheap hmode hnode hbase hloc hnil hdone
        (hCapFn l r dir loc phiM ownM baseRows.keys.card frame.keys.card hv hfitsL hfitsR)
    refine ⟨t_st, .fork l' r' dir loc' phiM' ownM', th', retRows, baseRows', topIn', leafMap', head',
      retAddrs, w, hrun, ?_, hheap', hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF', hdisBF',
      hretKeys, hretNd, hretPkt, hv', ⟨hfitsL', hfitsR', fun h => by cases h⟩, hclean', hrem,
      ⟨hrem.subset, hsubL'.elems_subset, hsubR'.elems_subset⟩, hRlive,
      hr', hsb', hdelta', htopKeep, by simpa using hmode', hstk', hret', hnil', hdone'⟩
    simp only [remUnits]
    have : unitWeight M * ((newlyVisible (TNode.fork l r dir loc phiM ownM).pts
        (TNode.fork l' r' dir loc' phiM' ownM').pts).length + 17) ≤
        unitWeight M * (13 * (newlyVisible (TNode.fork l r dir loc phiM ownM).pts
        (TNode.fork l' r' dir loc' phiM' ownM').pts).length + 19) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- Monotone peak-space capacity envelope for `CheckExtractor` (`check_step`,
`extractSkip_step`, `extractMove_step` + child `ChildCapSpec` + `returnWaitExtract_step`,
and `extractFinish_step`) at a proper fork `u0 = .fork c0 (.leaf xElems) ...`. -/
def ExtractPeakCap (M : PhysMerger) (fc : Form) (capC : TNode M → ℕ → ℕ → ℕ)
    (c0 : TNode M) (xLen entriesLen oldOwnMCard nB nF P_cap : ℕ) : Prop :=
  ∀ (c : TNode M) (ch : Rows 10),
    SubFork c c0 → c.Valid M → TNode.Fits fc true c →
    ch.keys.card = c.nodes + c.entries + c.mergerSpace →
    (1 + entriesLen + oldOwnMCard + ch.keys.card + (1 + xLen) + nB + nF + 1 ≤ P_cap) ∧
    (capC c nB ((1 + entriesLen + oldOwnMCard + (1 + xLen)) + nF + 1) ≤ P_cap) ∧
    (∀ (c' : TNode M) (ch' : Rows 10),
      SubFork c' c → c'.Valid M → TNode.Fits fc true c' →
      ch'.keys.card = c'.nodes + c'.entries + c'.mergerSpace →
      1 + entriesLen + oldOwnMCard + ch'.keys.card + (1 + xLen) +
        (newlyVisible c.pts c'.pts).length + nB + nF + 1 ≤ P_cap) ∧
    (M.C * (1 + (UpperChain c.pts).length + entriesLen) +
      (1 + entriesLen + ch.keys.card + 1 + entriesLen + nB + nF) ≤ P_cap)

theorem ExtractPeakCap.mono {M : PhysMerger} {fc : Form} {capC : TNode M → ℕ → ℕ → ℕ}
    {c0 c1 : TNode M} {xLen entriesLen oldOwnMCard nB nF P_cap : ℕ}
    (h : ExtractPeakCap M fc capC c0 xLen entriesLen oldOwnMCard nB nF P_cap)
    (hc : SubFork c1 c0) :
    ExtractPeakCap M fc capC c1 xLen entriesLen oldOwnMCard nB nF P_cap :=
  fun c ch hsub => h c ch (hsub.trans hc)

private theorem upperChain_len_le_add_newlyVisible {A B : Finset Point} :
    (UpperChain B).length ≤ (UpperChain A).length + (newlyVisible A B).length := by
  have hpart : ∀ (L : List Point) (p : Point → Bool),
      L.length = (L.filter p).length + (L.filter (fun x => !p x)).length := by
    intro L p; induction L with
    | nil => rfl
    | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega
  have h1 := hpart (UpperChain B) (fun q => decide (q ∈ UpperChain A))
  have h2 : ((UpperChain B).filter (fun q => decide (q ∈ UpperChain A))).length ≤ (UpperChain A).length := by
    rw [← List.toFinset_card_of_nodup ((upperChain_nodup' B).filter _),
      ← List.toFinset_card_of_nodup (upperChain_nodup' A)]
    exact Finset.card_le_card fun q hq => by
      have := List.mem_filter.mp (List.mem_toFinset.mp hq)
      exact List.mem_toFinset.mpr (of_decide_eq_true this.2)
  have h3 : ((UpperChain B).filter (fun q => !decide (q ∈ UpperChain A))).length = (newlyVisible A B).length := rfl
  omega

private theorem heap_extract_to_child {F : ℕ} {e m c x base f : Rows F} {uNode : ℕ} {uRow : Fin F → Word}
    (hEC : e.Disjoint c) (hMC : m.Disjoint c) (hCX : c.Disjoint x)
    (huNot : uNode ∉ e ∪ m ∪ c ∪ x)
    (hRestB : ((e ∪ m ∪ x).insert uNode uRow).Disjoint base) :
    ((e ∪ m ∪ c ∪ x).insert uNode uRow) ∪ base ∪ f =
      c ∪ base ∪ (((e ∪ m ∪ x).insert uNode uRow) ∪ f) := by
  have hdecomp : (e ∪ m ∪ c ∪ x).insert uNode uRow = c ∪ ((e ∪ m ∪ x).insert uNode uRow) :=
    th_decomp_left (fRow := uRow) hEC hMC hCX huNot
  rw [hdecomp]
  apply Finmap.ext_lookup; intro k
  by_cases hc : k ∈ c
  · simp [Finmap.lookup_union_left, hc]
  by_cases hr : k ∈ (e ∪ m ∪ x).insert uNode uRow
  · have hnb : k ∉ base := fun mb => hRestB k hr mb
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hc, hr, hnb]
  by_cases hb : k ∈ base
  · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hc, hr, hb]
  · simp [Finmap.lookup_union_right, hc, hr, hb]

private theorem heap_extract_from_child {F : ℕ} {c ret base rest f : Rows F} {frAddr : ℕ} {frRow : Fin F → Word}
    (hCRet : c.Disjoint ret) (hCB : c.Disjoint base)
    (hfrNotC : frAddr ∉ c) (hfrNotRet : frAddr ∉ ret) (hfrNotB : frAddr ∉ base) :
    c ∪ ret ∪ base ∪ ((rest ∪ f).insert frAddr frRow) =
      ret ∪ base ∪ ((c ∪ rest ∪ f).insert frAddr frRow) := by
  apply Finmap.ext_lookup; intro k
  by_cases hkr : k ∈ ret
  · have hnc : k ∉ c := fun m => hCRet k m hkr
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hkr, hnc]
  by_cases hkb : k ∈ base
  · have hnc : k ∉ c := fun m => hCB k m hkb
    simp [Finmap.lookup_union_right, Finmap.lookup_union_left, hkr, hkb, hnc]
  by_cases hkf : k = frAddr
  · subst hkf
    simp [Finmap.lookup_union_right, Finmap.lookup_insert, hfrNotC, hfrNotRet, hfrNotB]
  by_cases hkc : k ∈ c
  · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, Finmap.lookup_insert_of_ne _ hkf, hkr, hkb, hkc]
  by_cases hkrest : k ∈ rest
  · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, Finmap.lookup_insert_of_ne _ hkf, hkr, hkb, hkc, hkrest]
  · simp [Finmap.lookup_union_right, Finmap.lookup_insert_of_ne _ hkf, hkr, hkb, hkc, hkrest]

private theorem heap_extract_restore {F : ℕ} {c rest base f : Rows F}
    (hCB : c.Disjoint base) (hRestB : rest.Disjoint base) :
    base ∪ (c ∪ rest ∪ f) = (c ∪ rest) ∪ base ∪ f := by
  apply Finmap.ext_lookup; intro k
  by_cases hkb : k ∈ base
  · have hnc : k ∉ c := fun m => hCB k m hkb
    have hnr : k ∉ rest := fun m => hRestB k m hkb
    simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hkb, hnc, hnr]
  by_cases hkc : k ∈ c
  · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hkb, hkc]
  by_cases hkr : k ∈ rest
  · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hkb, hkc, hkr]
  · simp [Finmap.lookup_union_right, hkb, hkc, hkr]

private theorem extFrame_insert_decomp {F : ℕ} {e m x f : Rows F} {uNode cur : ℕ} {uRow newCurRow : Fin F → Word}
    (hcurNeU : cur ≠ uNode) (hcurInE : cur ∈ e) :
    (((e ∪ m ∪ x).insert uNode uRow) ∪ f).insert cur newCurRow =
      (((e.insert cur newCurRow) ∪ m ∪ x).insert uNode uRow) ∪ f := by
  apply Finmap.ext_lookup; intro k
  by_cases hkc : k = cur
  · subst hkc
    rw [Finmap.lookup_insert,
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))))),
      Finmap.lookup_insert_of_ne _ hcurNeU,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ hkc]
    by_cases hku : k = uNode
    · subst hku
      rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)),
        Finmap.lookup_insert, Finmap.lookup_insert]
    · by_cases hke : k ∈ e
      · have hke1 : k ∈ e.insert cur newCurRow := Finmap.mem_insert.mpr (.inr hke)
        rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke)))))),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hke1)))))),
          Finmap.lookup_insert_of_ne _ hku, Finmap.lookup_insert_of_ne _ hku,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke)),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke1)),
          Finmap.lookup_union_left hke, Finmap.lookup_union_left hke1,
          Finmap.lookup_insert_of_ne _ hkc]
      · have hke1 : k ∉ e.insert cur newCurRow := fun hm =>
          (Finmap.mem_insert.mp hm).elim hkc hke
        by_cases hkm : k ∈ m
        · rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))),
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkm)))))),
            Finmap.lookup_insert_of_ne _ hku, Finmap.lookup_insert_of_ne _ hku,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkm)),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkm)),
            Finmap.lookup_union_right hke, Finmap.lookup_union_right hke1]
        · by_cases hkx : k ∈ x
          · rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hkx)))),
              Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hkx)))),
              Finmap.lookup_insert_of_ne _ hku, Finmap.lookup_insert_of_ne _ hku,
              Finmap.lookup_union_right (fun hm => (Finmap.mem_union.mp hm).elim hke hkm),
              Finmap.lookup_union_right (fun hm => (Finmap.mem_union.mp hm).elim hke1 hkm)]
          · have hnr0 : k ∉ (e ∪ m ∪ x).insert uNode uRow := fun hm =>
              (Finmap.mem_insert.mp hm).elim hku fun hm1 =>
                (Finmap.mem_union.mp hm1).elim (fun hm2 => (Finmap.mem_union.mp hm2).elim hke hkm) hkx
            have hnr1 : k ∉ (e.insert cur newCurRow ∪ m ∪ x).insert uNode uRow := fun hm =>
              (Finmap.mem_insert.mp hm).elim hku fun hm1 =>
                (Finmap.mem_union.mp hm1).elim (fun hm2 => (Finmap.mem_union.mp hm2).elim hke1 hkm) hkx
            rw [Finmap.lookup_union_right hnr0, Finmap.lookup_union_right hnr1]

/-- Single move step of `properFork_extract_loop` when the head entry `(cur, q)` comes from `c`
(`q ∉ vertexFinset x0.pts`): runs `extractMove_step` + `hChildC` + `returnWaitExtract_step`. -/
private theorem extract_move_dll (M : PhysMerger) {c0 c : TNode M} {xElems : List Elem}
    {oldDir : ℕ} {oldLoc : LocatorTable} {oldPhi : ℕ} {oldOwnM : Rows 10}
    {uNode cur : ℕ} {above topC topC1 : ℕ → Option ℕ} {headOpt prevOpt : Option ℕ}
    {entryRows : Rows 10} {entries P S' : List (ℕ × Point)} {q : Point}
    (hSplit : entries = P ++ (cur, q) :: S')
    (hndPts : (entries.map Prod.snd).Nodup)
    (hqX : q ∉ vertexFinset (TNode.leaf (M := M) xElems).pts)
    (hqNotS' : q ∉ S'.map Prod.snd)
    (hSIn : ∀ q_ ∈ ((cur, q) :: S').map Prod.snd, q_ ∉ vertexFinset (TNode.leaf (M := M) xElems).pts →
      q_ ∈ vertexFinset c.pts ∧ c.handleOf q_ = (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_)
    (htopCKeep : ∀ q_ ∈ vertexFinset c.pts, q_ ≠ q → topC1 (c.handleOf q_) = topC (c.handleOf q_))
    (hDll : DLL (fun q_ n p =>
      let b := (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_
      let sd := decide (q_ ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
      let bel := if q_ ∈ ((cur, q) :: S').map Prod.snd ∧ !sd then topC b else none
      locEntryRow b n p (oldLoc.locate q_) uNode sd bel (above b)) entryRows none headOpt entries)
    {curRow : Fin 10 → Word}
    (hcurRowDef : curRow =
      let u0 : TNode M := .fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM
      let sd := decide (q ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
      locEntryRow (u0.handleOf q) (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode sd
        (if q ∈ ((cur, q) :: S').map Prod.snd ∧ !sd then topC (u0.handleOf q) else none)
        (above (u0.handleOf q)))
    (hlkCurE : entryRows.lookup cur = some curRow) :
    DLL (fun q_ n p =>
      let b_ := (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_
      let sd := decide (q_ ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
      let bel := if q_ ∈ S'.map Prod.snd ∧ !sd then topC1 b_ else none
      locEntryRow b_ n p (oldLoc.locate q_) uNode sd bel (above b_))
      (entryRows.insert cur (Function.update curRow 6 .nil)) none headOpt entries := by
  let u0 : TNode M := .fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM
  let b := u0.handleOf q
  have hdecF : decide (q ∈ vertexFinset (TNode.leaf (M := M) xElems).pts) = false := decide_eq_false hqX
  have hDllUpd : DLL (fun q_ n p =>
      let b_ := u0.handleOf q_
      let sd := decide (q_ ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
      let bel := if q_ ∈ S'.map Prod.snd ∧ !sd then topC b_ else none
      locEntryRow b_ n p (oldLoc.locate q_) uNode sd bel (above b_))
      (entryRows.insert cur (Function.update curRow 6 .nil)) none headOpt entries := by
    have hrowEq : Function.update curRow 6 .nil =
        locEntryRow b (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode false none (above b) := by
      have hcurEq : curRow = locEntryRow b (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode false (topC b) (above b) := by
        rw [hcurRowDef]; dsimp only [u0, b]
        simp only [hdecF, Bool.not_false, List.map_cons, List.mem_cons, true_or, and_true, ↓reduceIte]
      rw [hcurEq]; funext k; fin_cases k <;> rfl
    have hUp := DLL.update_point hDll (f2 := fun q_ n p =>
      let b_ := u0.handleOf q_
      let sd := decide (q_ ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
      let bel := if q_ ∈ S'.map Prod.snd ∧ !sd then topC b_ else none
      locEntryRow b_ n p (oldLoc.locate q_) uNode sd bel (above b_))
      (a := cur) (x := q) (n := S'.head?.map Prod.fst) (p := prevOpt)
      (hSplit ▸ List.mem_append_right _ (.head _))
      (hcurRowDef ▸ hlkCurE)
      (fun y hy hyNe n' p' => by
        have hne : y.2 ≠ q := by
          intro eq
          have hmem1 : (cur, q) ∈ entries := hSplit ▸ List.mem_append_right _ (.head _)
          obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hy
          obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hmem1
          have hij : i = j := by
            by_contra hneij
            have h1 : (entries.map Prod.snd)[i]'(by simpa using hi) = (entries.map Prod.snd)[j]'(by simpa using hj) := by
              simp [hxi, hxj, eq]
            exact hneij ((List.Nodup.getElem_inj_iff hndPts).mp h1)
          subst hij; rw [hxi] at hxj; exact hyNe (congrArg Prod.fst hxj)
        have hmemEq : (y.2 ∈ ((cur, q) :: S').map Prod.snd) ↔ y.2 ∈ S'.map Prod.snd := by simp [hne]
        dsimp only; simp only [hmemEq]; rfl)
      (fun n' p' heq => by
        have hupd : ∀ n_ p_, locEntryRow b n_ p_ (oldLoc.locate q) uNode false none (above b) =
            Function.update (locEntryRow b n_ p_ (oldLoc.locate q) uNode false (topC b) (above b)) 6 .nil := by
          intro n_ p_; funext k; fin_cases k <;> rfl
        dsimp only at heq ⊢
        simp only [hdecF, Bool.not_false, List.map_cons, List.mem_cons, true_or, and_true, ↓reduceIte] at heq
        simp only [hdecF, hqNotS', false_and, ↓reduceIte]
        change locEntryRow b n' p' (oldLoc.locate q) uNode false none (above b) =
          locEntryRow b (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode false none (above b)
        rw [hupd n' p', hupd (S'.head?.map Prod.fst) prevOpt]
        exact congrArg (fun r => Function.update r 6 .nil) heq)
    have hf2Eq : (let b_ := u0.handleOf q
        let sd := decide (q ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
        let bel := if q ∈ S'.map Prod.snd ∧ !sd then topC b_ else none
        locEntryRow b_ (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode sd bel (above b_)) =
        Function.update curRow 6 .nil := by
      dsimp only; simp only [hdecF, hqNotS', false_and, ↓reduceIte]; exact hrowEq.symm
    rw [hf2Eq] at hUp
    exact hUp
  refine DLL.congr hDllUpd fun ax _ n p => ?_
  dsimp only
  by_cases hcond : ax.2 ∈ S'.map Prod.snd ∧ (!decide (ax.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)) = true
  · have hnx : ax.2 ∉ vertexFinset (TNode.leaf (M := M) xElems).pts := by simpa using hcond.2
    obtain ⟨hqVC', hqHnd'⟩ := hSIn ax.2 (List.mem_cons_of_mem _ hcond.1) hnx
    have hqNeQ : ax.2 ≠ q := fun eq => hqNotS' (eq ▸ hcond.1)
    have htk := htopCKeep ax.2 hqVC' hqNeQ
    rw [hqHnd'] at htk
    simp only [eq_true hcond, ↓reduceIte]
    dsimp only [u0]; rw [htk]
  · simp only [eq_false hcond, ↓reduceIte]; rfl

private theorem extract_move_base_fields (M : PhysMerger) {c0 c c1 : TNode M} {xElems : List Elem}
    {oldDir : ℕ} {oldLoc : LocatorTable} {oldPhi : ℕ} {oldOwnM : Rows 10}
    {cur : ℕ} {topC : ℕ → Option ℕ} {baseRows baseRows1 baseRows2 baseRows3 : Rows 10}
    {entries P S' : List (ℕ × Point)} {q : Point} {bRow bRow2 : Fin 10 → Word}
    (hvu0 : (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).Valid M)
    (hEntries : entries.map Prod.snd = UpperChain (c0.pts ∪ (TNode.leaf (M := M) xElems).pts))
    (hSplit : entries = P ++ (cur, q) :: S')
    (hcSub : c.elems ⊆ c0.elems)
    (hPOut : ∀ q_ ∈ P.map Prod.snd, q_ ∉ vertexFinset (TNode.leaf (M := M) xElems).pts → q_ ∉ c.pts)
    (hB1Keys : baseRows1.keys = baseRows.keys)
    (hB1Other : ∀ k, k ≠ (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q →
      baseRows1.lookup k = baseRows.lookup k)
    (hbLk : baseRows.lookup ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) = some bRow)
    (hB1Self : baseRows1.lookup ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) =
      some (Function.update bRow 8 (optPtr (topC ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q)))))
    (hdeltaC : BaseDelta c c1
      (Function.update (fun b_ => if b_ ∈ c.addrs then (((cur, q) :: S').find? (fun eq_ =>
        (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2 == b_)).map Prod.fst else none)
        ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) none)
      baseRows1 baseRows2)
    (hbLk2 : baseRows2.lookup ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) = some bRow2)
    (hB3Other : ∀ k, k ≠ (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q →
      baseRows3.lookup k = baseRows2.lookup k)
    (hB3Self : baseRows3.lookup ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) =
      some (Function.update bRow2 8 (bRow 8))) :
    ∀ k r0 r3, baseRows.lookup k = some r0 → baseRows3.lookup k = some r3 →
      r3 0 = r0 0 ∧ r3 1 = r0 1 ∧ r3 2 = r0 2 ∧ r3 3 = r0 3 ∧
      r3 4 = r0 4 ∧ r3 5 = r0 5 ∧ r3 9 = r0 9 ∧
      (k ∈ entries.map (fun eq_ => (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2) → r3 8 = r0 8) := by
  let x0 : TNode M := .leaf xElems
  let u0 : TNode M := .fork c0 x0 oldDir oldLoc oldPhi oldOwnM
  let b := u0.handleOf q
  have hdisA0 : Disjoint c0.addrs x0.addrs := hvu0.2.2.1
  intro k r0 r3 hlk0 hlk3
  have hm1 : k ∈ baseRows1.keys := by rw [hB1Keys]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk0)
  obtain ⟨r1, hlk1⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hm1))
  have hm2 : k ∈ baseRows2.keys := by rw [hdeltaC.keys_eq]; exact hm1
  obtain ⟨r2, hlk2⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hm2))
  have hf12 := hdeltaC.fields_keep k r1 r2 hlk1 hlk2
  by_cases hkb : k = b
  · rw [hkb] at hlk0 hlk1 hlk2 hlk3
    obtain rfl := Option.some.inj (hlk0.symm.trans hbLk)
    obtain rfl := Option.some.inj (hlk1.symm.trans hB1Self)
    obtain rfl := Option.some.inj (hlk2.symm.trans hbLk2)
    obtain rfl := Option.some.inj (hlk3.symm.trans hB3Self)
    exact ⟨by simp [hf12.1], by simp [hf12.2.1], by simp [hf12.2.2.1], by simp [hf12.2.2.2.1],
      by simp [hf12.2.2.2.2.1], by simp [hf12.2.2.2.2.2.1], by simp [hf12.2.2.2.2.2.2.1], fun _ => by simp⟩
  · obtain rfl := Option.some.inj (hlk1.symm.trans ((hB1Other k hkb).trans hlk0))
    obtain rfl := Option.some.inj (hlk3.symm.trans ((hB3Other k hkb).trans hlk2))
    refine ⟨hf12.1, hf12.2.1, hf12.2.2.1, hf12.2.2.2.1, hf12.2.2.2.2.1, hf12.2.2.2.2.2.1, hf12.2.2.2.2.2.2.1, fun hkE => ?_⟩
    by_cases hkc : k ∈ c.addrs
    · obtain ⟨⟨e0, q0⟩, hmem0, hq0Eq⟩ := List.mem_map.mp hkE
      have hq0InS : (e0, q0) ∈ S' := by
        rw [hSplit] at hmem0
        rcases List.mem_append.mp hmem0 with hPm | hSm
        · exfalso
          by_cases hq0X : q0 ∈ vertexFinset x0.pts
          · have hmX := TNode.handleOf_mem (t := x0) (upperVertices_subset _ (mem_vertexFinset.mp hq0X))
            have hq0VT : q0 ∈ vertexFinset u0.pts := by
              have : q0 ∈ UpperChain (c0.pts ∪ x0.pts) := hEntries ▸ (hSplit ▸ List.mem_map_of_mem (f := Prod.snd) (List.mem_append_left _ hPm))
              simpa [u0, TNode.pts_fork] using mem_vertexFinset.mpr (mem_upperChain.mp this)
            have haddrX : u0.handleOf q0 ∈ x0.addrs := by
              have := hvu0.visible_unique hq0VT (mem_union_right _ hmX) (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hq0VT)))
              rw [← this]; exact mem_image_of_mem Prod.fst hmX
            exact Finset.disjoint_left.mp hdisA0 (image_subset_image hcSub hkc) (hq0Eq ▸ haddrX)
          · have hnotC := hPOut q0 (List.mem_map_of_mem hPm) hq0X
            obtain ⟨e', he', he'1⟩ := mem_image.mp hkc
            have hq0VT : q0 ∈ vertexFinset u0.pts := by
              have : q0 ∈ UpperChain (c0.pts ∪ x0.pts) := hEntries ▸ (hSplit ▸ List.mem_map_of_mem (f := Prod.snd) (List.mem_append_left _ hPm))
              simpa [u0, TNode.pts_fork] using mem_vertexFinset.mpr (mem_upperChain.mp this)
            have hmU := TNode.handleOf_mem (t := u0) (upperVertices_subset _ (mem_vertexFinset.mp hq0VT))
            have hEq := hvu0.addr_unique (mem_union_left _ (hcSub he')) hmU (he'1.trans hq0Eq.symm)
            exact hnotC (mem_image.mpr ⟨e', he', congrArg Prod.snd hEq⟩)
        · rcases List.mem_cons.mp hSm with hEq | hS'm
          · cases hEq; exact (hkb hq0Eq.symm).elim
          · exact hS'm
      have hfindSome : (((cur, q) :: S').find? (fun eq_ => u0.handleOf eq_.2 == k)).isSome := by
        rw [List.find?_isSome]; exact ⟨(e0, q0), .tail _ hq0InS, by simpa [u0, x0] using hq0Eq⟩
      have habNe : Function.update (fun b_ => if b_ ∈ c.addrs then (((cur, q) :: S').find? (fun eq_ => u0.handleOf eq_.2 == b_)).map Prod.fst else none) b none k ≠ none := by
        rw [Function.update_of_ne hkb]; simp only [hkc, ↓reduceIte]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hfindSome
        simp [hx]
      exact hf12.2.2.2.2.2.2.2 habNe
    · exact congrArg (fun r => r 8) (Option.some.inj (hlk2.symm.trans ((hdeltaC.outside k hkc).trans hlk1)))

private theorem properFork_extract_move_one (M : PhysMerger) {live : ℕ → Bool} {fa fb : Form}
    {capC : TNode M → ℕ → ℕ → ℕ}
    {c0 c : TNode M} {xElems : List Elem} {oldDir : ℕ} {oldLoc : LocatorTable} {oldPhi : ℕ} {oldOwnM : Rows 10}
    {uNode cNode xNode cur : ℕ} {above topC : ℕ → Option ℕ} {leafC : ℕ → Option (ℕ × ℕ)}
    {headOpt headC : Option ℕ} {xRows ch entryRows baseRows baseRows0 frame : Rows 10}
    {entries P S' : List (ℕ × Point)} {q : Point} {parentStk savedRet : Word} {P_cap : ℕ}
    (hChildC : ChildCapSpec M (.branch false fa fb) live capC)
    (hvu0 : (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).Valid M)
    (hclean0 : TreeClean live (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM))
    (hEntries : entries.map Prod.snd = UpperChain (c0.pts ∪ (TNode.leaf (M := M) xElems).pts))
    (hxCard : xRows.keys.card = 1 + xElems.length)
    (hCap : ExtractPeakCap M (.branch false fa fb) capC c0 xElems.length entries.length oldOwnM.keys.card baseRows0.keys.card frame.keys.card P_cap)
    (hSplit : entries = P ++ (cur, q) :: S')
    (hqX : q ∉ vertexFinset (TNode.leaf (M := M) xElems).pts)
    (hcSub : SubFork c c0) (hvc : c.Valid M) (hfitsC : TNode.Fits (.branch false fa fb) true c)
    (hcleanC : TreeClean live c) (hlinjC : LiveInj live c)
    (hdisVX : Disjoint (vertexFinset c.pts) (vertexFinset (TNode.leaf (M := M) xElems).pts))
    (hPOut : ∀ q_ ∈ P.map Prod.snd, q_ ∉ vertexFinset (TNode.leaf (M := M) xElems).pts → q_ ∉ c.pts)
    (hSIn : ∀ q_ ∈ ((cur, q) :: S').map Prod.snd, q_ ∉ vertexFinset (TNode.leaf (M := M) xElems).pts →
      q_ ∈ vertexFinset c.pts ∧ c.handleOf q_ = (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_)
    (hKeepAll : ∀ e ∈ c0.elems, live e.1 = true →
      e ∈ c.elems ∨ ∃ a, (a, e.2) ∈ P ∧ e.1 = (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf e.2)
    (hC : TreeRep M (.branch false fa fb) c cNode
      (fun b => if b ∈ c.addrs then (((cur, q) :: S').find? (fun eq_ => (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2 == b)).map Prod.fst else none)
      topC leafC headC ch)
    (hsbC : SubBase live c
      (fun b => if b ∈ c.addrs then (((cur, q) :: S').find? (fun eq_ => (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2 == b)).map Prod.fst else none)
      topC leafC baseRows)
    (hDll : DLL (fun q_ n p =>
      let b := (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_
      let sd := decide (q_ ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
      let bel := if q_ ∈ ((cur, q) :: S').map Prod.snd ∧ !sd then topC b else none
      locEntryRow b n p (oldLoc.locate q_) uNode sd bel (above b)) entryRows none headOpt entries)
    (hBKeys : baseRows.keys = baseRows0.keys)
    (hBaseE : ∀ e q_, (e, q_) ∈ entries → ∃ row, baseRows.lookup ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_) = some row ∧
      row 0 = .scalar q_.1 ∧ row 1 = .scalar q_.2 ∧
      row 3 = (if live ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_) then .nil else .scalar 1) ∧
      (above ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_) = none → row 8 = .ptr e))
    (hDisCX : ch.Disjoint xRows) (hDisMC : oldOwnM.Disjoint ch) (hDisMX : oldOwnM.Disjoint xRows)
    (hDisEC : entryRows.Disjoint ch) (hDisEX : entryRows.Disjoint xRows) (hDisEM : entryRows.Disjoint oldOwnM)
    (huNotIn : uNode ∉ entryRows ∪ oldOwnM ∪ ch ∪ xRows)
    (hdisTB : ((entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode (forkNodeRow true entries.length headOpt cNode xNode oldDir)).Disjoint baseRows)
    (hdisTF : ((entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode (forkNodeRow true entries.length headOpt cNode xNode oldDir)).Disjoint frame)
    (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = ((entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode (forkNodeRow true entries.length headOpt cNode xNode oldDir)) ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 4) (hstk : s.reg (rStk M) = parentStk)
    (hnode : s.reg (rNode M) = .ptr uNode) (hret : s.reg (rRet M) = savedRet)
    (hpend : s.reg (rPend M) = .ptr cur) (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    let x0 : TNode M := .leaf xElems
    let u0 : TNode M := .fork c0 x0 oldDir oldLoc oldPhi oldOwnM
    ∃ (s3 : Store (Regs M) 10) (c1 : TNode M) (ch2 entryRows1 baseRows3 : Rows 10)
      (topC1 : ℕ → Option ℕ) (leafC1 : ℕ → Option (ℕ × ℕ)) (headC1 : Option ℕ) (wStep : ℕ),
      LoopRunsTo (engine M) s s3 wStep P_cap ∧
      wStep + treePhi M live c1 + M.C * (newlyVisible c.pts c1.pts).length + 16 * unitWeight M ≤ treePhi M live c ∧
      (UpperChain c1.pts).length ≤ (UpperChain c.pts).length + (newlyVisible c.pts c1.pts).length ∧
      SubFork c1 c ∧ c1.Valid M ∧ TNode.Fits (.branch false fa fb) true c1 ∧
      TreeClean live c1 ∧ LiveInj live c1 ∧ TNode.TRemoval live c c1 q ∧
      Disjoint (vertexFinset c1.pts) (vertexFinset x0.pts) ∧
      (∀ q_ ∈ (P ++ [(cur, q)]).map Prod.snd, q_ ∉ vertexFinset x0.pts → q_ ∉ c1.pts) ∧
      (∀ q_ ∈ S'.map Prod.snd, q_ ∉ vertexFinset x0.pts → q_ ∈ vertexFinset c1.pts ∧ c1.handleOf q_ = u0.handleOf q_) ∧
      (∀ e ∈ c0.elems, live e.1 = true → e ∈ c1.elems ∨ ∃ a, (a, e.2) ∈ P ++ [(cur, q)] ∧ e.1 = u0.handleOf e.2) ∧
      TreeRep M (.branch false fa fb) c1 cNode (fun b => if b ∈ c1.addrs then (S'.find? (fun eq_ => u0.handleOf eq_.2 == b)).map Prod.fst else none) topC1 leafC1 headC1 ch2 ∧
      SubBase live c1 (fun b => if b ∈ c1.addrs then (S'.find? (fun eq_ => u0.handleOf eq_.2 == b)).map Prod.fst else none) topC1 leafC1 baseRows3 ∧
      DLL (fun q_ n p =>
        let b := u0.handleOf q_
        let sd := decide (q_ ∈ vertexFinset x0.pts)
        let bel := if q_ ∈ S'.map Prod.snd ∧ !sd then topC1 b else none
        locEntryRow b n p (oldLoc.locate q_) uNode sd bel (above b)) entryRows1 none headOpt entries ∧
      baseRows3.keys = baseRows.keys ∧
      (∀ k, k ∉ c.addrs → baseRows3.lookup k = baseRows.lookup k) ∧
      (∀ k r0 r3, baseRows.lookup k = some r0 → baseRows3.lookup k = some r3 →
        r3 0 = r0 0 ∧ r3 1 = r0 1 ∧ r3 2 = r0 2 ∧ r3 3 = r0 3 ∧
        r3 4 = r0 4 ∧ r3 5 = r0 5 ∧ r3 9 = r0 9 ∧
        (k ∈ entries.map (fun eq_ => u0.handleOf eq_.2) → r3 8 = r0 8)) ∧
      (∀ k ∈ c.addrs, k ∉ c1.addrs → k ∉ entries.map (fun eq_ => u0.handleOf eq_.2) →
        ∃ r3, baseRows3.lookup k = some r3 ∧ r3 6 = .nil ∧ r3 7 = .nil ∧ r3 8 = .nil) ∧
      (∀ e q_, (e, q_) ∈ entries → ∃ row, baseRows3.lookup (u0.handleOf q_) = some row ∧
        row 0 = .scalar q_.1 ∧ row 1 = .scalar q_.2 ∧
        row 3 = (if live (u0.handleOf q_) then .nil else .scalar 1) ∧
        (above (u0.handleOf q_) = none → row 8 = .ptr e)) ∧
      ch2.Disjoint xRows ∧ oldOwnM.Disjoint ch2 ∧ entryRows1.Disjoint ch2 ∧
      entryRows1.Disjoint xRows ∧ entryRows1.Disjoint oldOwnM ∧
      uNode ∉ entryRows1 ∪ oldOwnM ∪ ch2 ∪ xRows ∧
      ((entryRows1 ∪ oldOwnM ∪ ch2 ∪ xRows).insert uNode (forkNodeRow true entries.length headOpt cNode xNode oldDir)).Disjoint baseRows3 ∧
      ((entryRows1 ∪ oldOwnM ∪ ch2 ∪ xRows).insert uNode (forkNodeRow true entries.length headOpt cNode xNode oldDir)).Disjoint frame ∧
      baseRows3.Disjoint frame ∧
      s3.heap = ((entryRows1 ∪ oldOwnM ∪ ch2 ∪ xRows).insert uNode (forkNodeRow true entries.length headOpt cNode xNode oldDir)) ∪ baseRows3 ∪ frame ∧
      s3.reg (rMode M) = .scalar 4 ∧ s3.reg (rStk M) = parentStk ∧
      s3.reg (rNode M) = .ptr uNode ∧ s3.reg (rRet M) = savedRet ∧
      s3.reg (rPend M) = optPtr (S'.head?.map Prod.fst) ∧ s3.reg (rNil M) = .nil ∧ s3.reg (rDone M) = .scalar 5 := by
  let x0 : TNode M := .leaf xElems
  let u0 : TNode M := .fork c0 x0 oldDir oldLoc oldPhi oldOwnM
  have hndPts : (entries.map Prod.snd).Nodup := by rw [hEntries]; exact upperChain_nodup' _
  have hdisA0 : Disjoint c0.addrs x0.addrs := hvu0.2.2.1
  let uRow := forkNodeRow true entries.length headOpt cNode xNode oldDir
  let prevOpt : Option ℕ := if h0 : P.length = 0 then none else some (P ++ (cur, q) :: S')[P.length - 1].1
  have hlkCurRaw := DLL.lookup_at (hSplit ▸ hDll) (i := P.length) (by simp)
  have hidxCur : (P ++ (cur, q) :: S')[P.length]'(by simp) = (cur, q) := by simp
  have hidxNext : (P ++ (cur, q) :: S')[P.length + 1]?.map Prod.fst = S'.head?.map Prod.fst := by
    cases S' with | nil => simp | cons z zs => simp
  let curRow : Fin 10 → Word :=
    locEntryRow (u0.handleOf q) (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode
      (decide (q ∈ vertexFinset x0.pts))
      (if q ∈ ((cur, q) :: S').map Prod.snd ∧ !decide (q ∈ vertexFinset x0.pts) then topC (u0.handleOf q) else none)
      (above (u0.handleOf q))
  have hlkCurE : entryRows.lookup cur = some curRow := by
    have hfst : (P ++ (cur, q) :: S')[P.length].1 = cur := congrArg Prod.fst hidxCur
    rw [hfst, hidxCur, hidxNext] at hlkCurRaw
    simpa only [prevOpt, curRow, x0, u0] using hlkCurRaw
  have hcurInE : cur ∈ entryRows := Finmap.mem_of_lookup_eq_some hlkCurE
  have hcurNeU : cur ≠ uNode := fun eq => huNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcurInE))))))
  have hcur1 : curRow 1 = optPtr (S'.head?.map Prod.fst) := by simp [curRow, locEntryRow, mkRow]
  have hqNotS' : q ∉ S'.map Prod.snd := by
    intro hm; rw [hSplit, List.map_append, List.map_cons, List.nodup_append] at hndPts
    exact (List.nodup_cons.mp hndPts.2.1).1 hm
  obtain ⟨hSz1, hCapC, hCapRet, _⟩ := hCap c ch hcSub hvc hfitsC hC.card_eq
  have hsSz : s.size + 1 ≤ P_cap := by
    change s.heap.keys.card + 1 ≤ P_cap
    rw [hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩), rows_union_card hdisTB,
      keys_insert_eq, Finset.card_insert_of_notMem (fun m => huNotIn (Finmap.mem_keys.mp m)),
      rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisEX, hDisMX⟩, hDisCX⟩),
      rows_union_card (rows_disjoint_union_left.mpr ⟨hDisEC, hDisMC⟩), rows_union_card hDisEM,
      hDll.card_eq, hxCard, hBKeys]
    omega
  obtain ⟨hqVC, hbEq⟩ := hSIn q (.head _) hqX
  let b := u0.handleOf q
  have hqX0 : q ∉ vertexFinset x0.pts := hqX
  have hcur0 : curRow 0 = .ptr b := by simp [curRow, locEntryRow, mkRow, b]
  have hcur5 : curRow 5 = .scalar 0 := by simp [curRow, locEntryRow, mkRow, hqX0]
  have hcur6 : curRow 6 = optPtr (topC b) := by simp [curRow, locEntryRow, mkRow, hqX0, b]
  have hmQC := TNode.handleOf_mem (t := c) (upperVertices_subset _ (mem_vertexFinset.mp hqVC))
  obtain ⟨bRow, hbLk, _, _, _, _, _, _⟩ := hsbC _ hmQC
  rw [hbEq] at hbLk
  let restTh := (entryRows ∪ oldOwnM ∪ xRows).insert uNode uRow
  let extFrame := restTh ∪ frame
  have hdisRestC : restTh.Disjoint ch := by
    intro k ha hb
    rcases Finmap.mem_insert.mp ha with rfl | h1
    · exact huNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb))))
    · rcases Finmap.mem_union.mp h1 with h2 | h3
      · rcases Finmap.mem_union.mp h2 with h4 | h5
        · exact hDisEC k h4 hb
        · exact hDisMC k h5 hb
      · exact hDisCX k hb h3
  have hthDecomp : ((entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode uRow) = ch ∪ restTh :=
    th_decomp_left (fRow := uRow) hDisEC hDisMC hDisCX huNotIn
  have hdisCB : ch.Disjoint baseRows := fun k ha hb => hdisTB k (by rw [hthDecomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestB : restTh.Disjoint baseRows := fun k ha hb => hdisTB k (by rw [hthDecomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisCF : ch.Disjoint frame := fun k ha hb => hdisTF k (by rw [hthDecomp]; exact Finmap.mem_union.mpr (.inl ha)) hb
  have hdisRestF : restTh.Disjoint frame := fun k ha hb => hdisTF k (by rw [hthDecomp]; exact Finmap.mem_union.mpr (.inr ha)) hb
  have hdisCExt : ch.Disjoint extFrame := rows_disjoint_union_right.mpr ⟨hdisRestC.symm, hdisCF⟩
  have hdisBExt : baseRows.Disjoint extFrame := rows_disjoint_union_right.mpr ⟨hdisRestB.symm, hdisBF⟩
  have hheapExt : s.heap = ch ∪ baseRows ∪ extFrame :=
    hheap.trans (heap_extract_to_child hDisEC hDisMC hDisCX huNotIn hdisRestB)
  have huLkExt : extFrame.lookup uNode = some uRow := by
    rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have hcurInRest : cur ∈ restTh :=
    Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcurInE)))))
  have hcurLkExt : extFrame.lookup cur = some curRow := by
    rw [Finmap.lookup_union_left hcurInRest, Finmap.lookup_insert_of_ne _ hcurNeU,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcurInE)),
      Finmap.lookup_union_left hcurInE, hlkCurE]
  have hu3 : uRow 3 = .ptr cNode := by simp [uRow, forkNodeRow, mkRow]
  obtain ⟨s1, frAddr, ch1, baseRows1, extFrame1, hrunMv, hfrFresh, hext1Eq, hheap1,
      _, hch1Keys, hC1, hB1Keys, hB1Other, hB1Self,
      hmode1, hstk1, hnode1, hbase1, hloc1, hnil1, hdone1⟩ :=
    extractMove_step M hvc hqVC hbEq hC huLkExt hu3 hcurLkExt hcur0 hcur5 hcur6 hbLk
      hdisCB hdisCExt hdisBExt hheapExt hmode hnode hpend hnil hdone
  have hbInC : b ∈ c.addrs := by dsimp only [b]; rw [← hbEq]; exact mem_image_of_mem Prod.fst hmQC
  have hsbC1 : SubBase live c (Function.update (fun b_ => if b_ ∈ c.addrs then (((cur, q) :: S').find? (fun eq_ => u0.handleOf eq_.2 == b_)).map Prod.fst else none) b none)
      topC leafC baseRows1 := by
    intro e he
    obtain ⟨r0, hlk0, r0_0, r0_1, r0_3, r0_6, r0_7, r0_8⟩ := hsbC e he
    by_cases hbe : e.1 = b
    · rw [hbe] at hlk0 r0_3 r0_6 r0_7 ⊢
      obtain rfl := Option.some.inj (hbLk.symm.trans hlk0)
      refine ⟨Function.update bRow 8 (optPtr (topC b)), hB1Self,
        by simp [r0_0], by simp [r0_1], by simp [r0_3], by simp [r0_6], by simp [r0_7], fun _ => by simp⟩
    · refine ⟨r0, (hB1Other e.1 hbe).trans hlk0, r0_0, r0_1, r0_3, r0_6, r0_7, fun hab => ?_⟩
      rw [Function.update_of_ne hbe] at hab
      exact r0_8 hab
  let extFrame1' := extFrame1.insert frAddr (waitExtractRow parentStk uNode cur b (bRow 8) savedRet)
  have hext1Keys : extFrame1.keys = extFrame.keys := by
    rw [hext1Eq, keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inl hcurInRest)))]
  have hfrNotC1 : frAddr ∉ ch1 := fun m => hfrFresh (by
    rw [hheapExt]; exact Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hch1Keys ▸ Finmap.mem_keys.mpr m)))))))
  have hfrNotB1 : frAddr ∉ baseRows1 := fun m => hfrFresh (by
    rw [hheapExt]; exact Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr m)))))))
  have hfrNotExt1 : frAddr ∉ extFrame1 := fun m => hfrFresh (by
    rw [hheapExt]; exact Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hext1Keys ▸ Finmap.mem_keys.mpr m)))))
  have hdisC1B1 : ch1.Disjoint baseRows1 := fun k ha hb =>
    hdisCB k (Finmap.mem_keys.mp (hch1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr hb))
  have hdisC1Ext1 : ch1.Disjoint extFrame1' := fun k ha hb => by
    rcases Finmap.mem_insert.mp hb with rfl | hb'
    · exact hfrNotC1 ha
    · exact hdisCExt k (Finmap.mem_keys.mp (hch1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hext1Keys ▸ Finmap.mem_keys.mpr hb'))
  have hdisB1Ext1 : baseRows1.Disjoint extFrame1' := fun k ha hb => by
    rcases Finmap.mem_insert.mp hb with rfl | hb'
    · exact hfrNotB1 ha
    · exact hdisBExt k (Finmap.mem_keys.mp (hB1Keys ▸ Finmap.mem_keys.mpr ha)) (Finmap.mem_keys.mp (hext1Keys ▸ Finmap.mem_keys.mpr hb'))
  have hheap1' : s1.heap = ch1 ∪ baseRows1 ∪ extFrame1' := by
    dsimp only [extFrame1', b, u0, x0]; rw [← hstk, ← hret]; exact hheap1
  have hext1'Card : extFrame1'.keys.card = (1 + entries.length + oldOwnM.keys.card + (1 + xElems.length)) + frame.keys.card + 1 := by
    rw [keys_insert_eq, Finset.card_insert_of_notMem (fun m => hfrNotExt1 (Finmap.mem_keys.mp m)),
      hext1Keys, rows_union_card hdisRestF,
      keys_insert_eq, Finset.card_insert_of_notMem (fun m => huNotIn (by
        have hm := Finmap.mem_keys.mp m
        rcases Finmap.mem_union.mp hm with h1 | h3
        · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))
        · exact Finmap.mem_union.mpr (.inr h3))),
      rows_union_card (rows_disjoint_union_left.mpr ⟨hDisEX, hDisMX⟩),
      rows_union_card hDisEM, hDll.card_eq, hxCard]
    omega
  obtain ⟨s2, c1, ch2, retRows, baseRows2, topC1, leafC1, headC1, retAddrs, wChild,
      hrunC, hphiC, hheap2, hdisC2R, hdisC2B2, hdisC2Ext1, hdisRB2, hdisRExt1, hdisB2Ext1,
      hretKeys, hretNd, hretPkt, hvc1, hfitsC1, hcleanC1, hremC, hsubForkC1, hnewLiveC,
      hC2, hsbC2, hdeltaC, htopCKeep, hmode2, hstk2, hret2, hnil2, hdone2⟩ :=
    hChildC hvc hfitsC hcleanC hlinjC hC1 hsbC1 (mem_upperChain.mpr (mem_vertexFinset.mp hqVC))
      hbEq.symm (Function.update_self ..) hdisC1B1 hdisC1Ext1 hdisB1Ext1 hheap1'
      hmode1 hnode1 hbase1 hloc1 hnil1 hdone1
  have hrunC' : LoopRunsTo (engine M) s1 s2 wChild P_cap :=
    hrunC.mono le_rfl (by rw [hB1Keys, hBKeys, hext1'Card]; exact hCapC)
  let entryRows1 := entryRows.insert cur (Function.update curRow 6 .nil)
  let restTh1 := (entryRows1 ∪ oldOwnM ∪ xRows).insert uNode uRow
  have hE1Keys : entryRows1.keys = entryRows.keys := by
    rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hcurInE)]
  have hDisE1X : entryRows1.Disjoint xRows := fun k ha hb => hDisEX k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) hb
  have hDisE1M : entryRows1.Disjoint oldOwnM := fun k ha hb => hDisEM k (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha)) hb
  have hDisE1C2 : entryRows1.Disjoint ch2 := fun k ha hb =>
    hdisC2Ext1 k hb (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (hext1Keys.symm ▸ Finmap.mem_keys.mpr
      (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr ha))))))))))))))
  have hDisMC2 : oldOwnM.Disjoint ch2 := fun k ha hb =>
    hdisC2Ext1 k hb (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (hext1Keys.symm ▸ Finmap.mem_keys.mpr
      (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ha))))))))))))
  have hDisC2X : ch2.Disjoint xRows := fun k ha hb =>
    hdisC2Ext1 k ha (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (hext1Keys.symm ▸ Finmap.mem_keys.mpr
      (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hb))))))))))
  have huNotIn1 : uNode ∉ entryRows1 ∪ oldOwnM ∪ ch2 ∪ xRows := by
    intro hm; simp only [Finmap.mem_union] at hm
    rcases hm with ((he | hown) | hc2) | hx
    · exact huNotIn (by simp [Finmap.mem_union, Finmap.mem_keys.mp (hE1Keys ▸ Finmap.mem_keys.mpr he)])
    · exact huNotIn (by simp [Finmap.mem_union, hown])
    · exact hdisC2Ext1 uNode hc2 (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (hext1Keys.symm ▸ Finmap.mem_keys.mpr
        (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl))))))))
    · exact huNotIn (by simp [Finmap.mem_union, hx])
  have hext1Decomp : extFrame1 = restTh1 ∪ frame :=
    hext1Eq.trans (extFrame_insert_decomp hcurNeU hcurInE)
  have hRest1Keys : restTh1.keys = restTh.keys := by
    simp only [restTh1, restTh, keys_insert_eq, Finmap.keys_union, hE1Keys]
  have hdisC2Rest1 : ch2.Disjoint restTh1 := fun k ha hb =>
    hdisC2Ext1 k ha (Finmap.mem_insert.mpr (.inr (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inl hb))))
  have hdisRRest1 : retRows.Disjoint restTh1 := fun k ha hb =>
    hdisRExt1 k ha (Finmap.mem_insert.mpr (.inr (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inl hb))))
  have hdisB2Rest1 : baseRows2.Disjoint restTh1 := fun k ha hb =>
    hdisB2Ext1 k ha (Finmap.mem_insert.mpr (.inr (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inl hb))))
  have hdisC2F : ch2.Disjoint frame := fun k ha hb =>
    hdisC2Ext1 k ha (Finmap.mem_insert.mpr (.inr (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inr hb))))
  have hdisRF : retRows.Disjoint frame := fun k ha hb =>
    hdisRExt1 k ha (Finmap.mem_insert.mpr (.inr (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inr hb))))
  have hdisB2F : baseRows2.Disjoint frame := fun k ha hb =>
    hdisB2Ext1 k ha (Finmap.mem_insert.mpr (.inr (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inr hb))))
  have hdisRest1F : restTh1.Disjoint frame := fun k ha hb =>
    hdisRestF k (Finmap.mem_keys.mp (hRest1Keys ▸ Finmap.mem_keys.mpr ha)) hb
  have hfrNotC2 : frAddr ∉ ch2 := fun m => hdisC2Ext1 frAddr m (Finmap.mem_insert.mpr (.inl rfl))
  have hfrNotRet : frAddr ∉ retRows := fun m => hdisRExt1 frAddr m (Finmap.mem_insert.mpr (.inl rfl))
  have hfrNotB2 : frAddr ∉ baseRows2 := fun m => hdisB2Ext1 frAddr m (Finmap.mem_insert.mpr (.inl rfl))
  have hfrNotRest1 : frAddr ∉ restTh1 := fun m => hfrNotExt1 (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inl m))
  have hfrNotF : frAddr ∉ frame := fun m => hfrNotExt1 (by rw [hext1Decomp]; exact Finmap.mem_union.mpr (.inr m))
  let wFrame := ch2 ∪ restTh1 ∪ frame
  have hheap2W : s2.heap = retRows ∪ baseRows2 ∪ wFrame.insert frAddr (waitExtractRow parentStk uNode cur b (bRow 8) savedRet) := by
    rw [hheap2]; change ch2 ∪ retRows ∪ baseRows2 ∪ (extFrame1.insert frAddr _) = _
    rw [hext1Decomp]
    exact heap_extract_from_child hdisC2R hdisC2B2 hfrNotC2 hfrNotRet hfrNotB2
  have hcurLkW : wFrame.lookup cur = some (Function.update curRow 6 .nil) := by
    have hnc : cur ∉ ch2 := fun m => hDisE1C2 cur (Finmap.mem_insert.mpr (.inl rfl)) m
    have hcr1 : cur ∈ restTh1 := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))))
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hcr1)), Finmap.lookup_union_right hnc,
      Finmap.lookup_insert_of_ne _ hcurNeU,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have hbInB2 : b ∈ baseRows2.keys := by
    rw [hdeltaC.keys_eq, hB1Keys]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hbLk)
  obtain ⟨bRow2, hbLk2⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hbInB2))
  have hretSp : Spine 1 retRows (optPtr retAddrs.head?) retAddrs := packet10_to_spine (hret2 ▸ hretPkt)
  have hdisRW : retRows.Disjoint wFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisC2R.symm, hdisRRest1⟩, hdisRF⟩
  have hdisB2W : baseRows2.Disjoint wFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisC2B2.symm, hdisB2Rest1⟩, hdisB2F⟩
  have hfrNotW : frAddr ∉ wFrame := fun m => by
    simp only [wFrame, Finmap.mem_union] at m
    rcases m with (h1 | h2) | h3
    · exact hfrNotC2 h1
    · exact hfrNotRest1 h2
    · exact hfrNotF h3
  have hs2Sz : s2.size ≤ P_cap := by
    have hCap2 := hCapRet c1 ch2 hsubForkC1 hvc1 hfitsC1 hC2.card_eq
    have hretLen : retRows.keys.card = (newlyVisible c.pts c1.pts).length := by
      rw [hretKeys, List.toFinset_card_of_nodup hretNd, ← packet10_length hretPkt]
    change s2.heap.keys.card ≤ P_cap
    rw [hheap2, rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisC2Ext1, hdisRExt1⟩, hdisB2Ext1⟩),
      rows_union_card (rows_disjoint_union_left.mpr ⟨hdisC2B2, hdisRB2⟩), rows_union_card hdisC2R,
      hretLen, hdeltaC.keys_eq, hB1Keys, hBKeys, hext1'Card]
    omega
  obtain ⟨s3, baseRows3, hrunRetW, hheap3, hB3Keys, hB3Other, hB3Self,
      hmode3, hstk3, hnode3, hret3, hpend3, hnil3, hdone3⟩ :=
    returnWaitExtract_step M hretKeys hretNd hretSp hcurLkW
      (by rw [Function.update_of_ne (by decide)]) hbLk2
      hfrNotRet hfrNotB2 hfrNotW hdisRB2 hdisRW hdisB2W hheap2W hmode2 (hstk2.trans hstk1) hret2 hnil2 hdone2
  have hdisVX1 : Disjoint (vertexFinset c1.pts) (vertexFinset x0.pts) := by
    rw [Finset.disjoint_left]; intro q' hqc1 hqx0
    by_cases hqc : q' ∈ vertexFinset c.pts
    · exact Finset.disjoint_left.mp hdisVX hqc hqx0
    · have hqN : q' ∈ newlyVisible c.pts c1.pts :=
        List.mem_filter.mpr ⟨mem_upperChain.mpr (mem_vertexFinset.mp hqc1), by
          have : q' ∉ UpperChain c.pts := fun m => hqc (mem_vertexFinset.mpr (mem_upperChain.mp m))
          simp [this]⟩
      have hql := hnewLiveC q' hqN
      have hm := TNode.handleOf_mem (t := c1) (upperVertices_subset _ (mem_vertexFinset.mp hqc1))
      have hlive0 : q' ∈ c0.livePts live :=
        mem_image.mpr ⟨(c1.handleOf q', q'), mem_filter.mpr ⟨hcSub.1 (hremC.subset hm), hql⟩, rfl⟩
      exact Finset.disjoint_left.mp hclean0.2.2.2 hqx0 hlive0
  have hS'In : ∀ q' ∈ S'.map Prod.snd, q' ∉ vertexFinset x0.pts → q' ∈ vertexFinset c1.pts ∧ c1.handleOf q' = u0.handleOf q' := by
    intro q' hq' hnx
    obtain ⟨hq'VC, hq'Hnd⟩ := hSIn q' (List.mem_cons_of_mem _ hq') hnx
    have hq'NeQ : q' ≠ q := fun eq => hqNotS' (eq ▸ hq')
    have hq'Ch : q' ∈ UpperChain c1.pts := by
      obtain ⟨A1, B1, hspC⟩ := List.append_of_mem (mem_upperChain.mpr (mem_vertexFinset.mp hqVC))
      have hspC1 := hremC.splice hspC
      have hq'Old : q' ∈ UpperChain c.pts := mem_upperChain.mpr (mem_vertexFinset.mp hq'VC)
      rw [hspC] at hq'Old; rw [hspC1]
      simp only [List.mem_append, List.mem_cons] at hq'Old ⊢
      rcases hq'Old with hA | rfl | hB
      · exact .inl (.inl hA)
      · exact (hq'NeQ rfl).elim
      · exact .inr hB
    obtain ⟨_, hEq⟩ := TRemoval.handleOf_eq hvc hremC hq'VC hq'NeQ
    exact ⟨mem_vertexFinset.mpr (mem_upperChain.mp hq'Ch), hEq.trans hq'Hnd⟩
  have hbNotC1 : b ∉ c1.addrs := by
    intro hm; obtain ⟨e, he, he1⟩ := mem_image.mp hm
    have heC := hremC.subset he
    have heq := hvc.addr_unique heC hmQC (he1.trans hbEq.symm)
    exact hremC.absent (mem_image.mpr ⟨e, he, congrArg Prod.snd heq⟩)
  have habNextEq : Function.update (fun b_ => if b_ ∈ c.addrs then (((cur, q) :: S').find? (fun eq_ => u0.handleOf eq_.2 == b_)).map Prod.fst else none) b none =
      (fun b_ => if b_ ∈ c1.addrs then (S'.find? (fun eq_ => u0.handleOf eq_.2 == b_)).map Prod.fst else none) := by
    funext k
    by_cases hkb : k = b
    · subst hkb; simp [hbNotC1]
    · rw [Function.update_of_ne hkb]
      by_cases hkc1 : k ∈ c1.addrs
      · have hkc : k ∈ c.addrs := hremC.addrs_subset hkc1
        have hneQ : u0.handleOf q ≠ k := fun eq => hkb eq.symm
        simp [hkc1, hkc, hneQ]
      · simp only [hkc1, ↓reduceIte]
        by_cases hkc : k ∈ c.addrs
        · simp only [hkc, ↓reduceIte]
          cases hf : ((cur, q) :: S').find? (fun eq_ => u0.handleOf eq_.2 == k) with
          | none => rfl
          | some eq_ =>
            exfalso
            have hmem := List.mem_of_find?_eq_some hf
            have hbeq : u0.handleOf eq_.2 = k := by simpa using List.find?_some hf
            rcases List.mem_cons.mp hmem with rfl | hS'm
            · exact hkb hbeq.symm
            · by_cases hX : eq_.2 ∈ vertexFinset x0.pts
              · have hmX := TNode.handleOf_mem (t := x0) (upperVertices_subset _ (mem_vertexFinset.mp hX))
                have hqVT : eq_.2 ∈ vertexFinset u0.pts := by
                  have : eq_.2 ∈ UpperChain (c0.pts ∪ x0.pts) := hEntries ▸ (hSplit ▸ List.mem_map_of_mem (f := Prod.snd) (List.mem_append_right _ (List.mem_cons_of_mem _ hS'm)))
                  simpa [u0, TNode.pts_fork] using mem_vertexFinset.mpr (mem_upperChain.mp this)
                have haddrX : u0.handleOf eq_.2 ∈ x0.addrs := by
                  have := hvu0.visible_unique hqVT (mem_union_right _ hmX) (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqVT)))
                  rw [← this]; exact mem_image_of_mem Prod.fst hmX
                exact Finset.disjoint_left.mp hdisA0 (image_subset_image hcSub.1 hkc) (hbeq ▸ haddrX)
              · obtain ⟨hqV1, hqH1⟩ := hS'In eq_.2 (List.mem_map_of_mem hS'm) hX
                exact hkc1 (hbeq ▸ hqH1 ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV1))))
        · simp [hkc]
  have hsbC3 : SubBase live c1 (fun b_ => if b_ ∈ c1.addrs then (S'.find? (fun eq_ => u0.handleOf eq_.2 == b_)).map Prod.fst else none)
      topC1 leafC1 baseRows3 := by
    intro e he
    have heNeB : e.1 ≠ b := fun eq => hbNotC1 (eq ▸ mem_image_of_mem Prod.fst he)
    obtain ⟨r_, hlk_, h0, h1, h3, h6, h7, h8⟩ := (habNextEq ▸ hsbC2) e he
    exact ⟨r_, (hB3Other e.1 heNeB).trans hlk_, h0, h1, h3, h6, h7, h8⟩
  have hDll1 : DLL (fun q_ n p =>
      let b_ := u0.handleOf q_
      let sd := decide (q_ ∈ vertexFinset x0.pts)
      let bel := if q_ ∈ S'.map Prod.snd ∧ !sd then topC1 b_ else none
      locEntryRow b_ n p (oldLoc.locate q_) uNode sd bel (above b_)) entryRows1 none headOpt entries :=
    extract_move_dll M hSplit hndPts hqX hqNotS' hSIn htopCKeep hDll rfl hlkCurE
  have hB3KeysFull : baseRows3.keys = baseRows.keys := hB3Keys.trans (hdeltaC.keys_eq.trans hB1Keys)
  have hB3Fields := extract_move_base_fields M hvu0 hEntries hSplit hcSub.1 hPOut
    hB1Keys hB1Other hbLk hB1Self hdeltaC hbLk2 hB3Other hB3Self
  have hBaseE3 : ∀ e q_, (e, q_) ∈ entries → ∃ row, baseRows3.lookup (u0.handleOf q_) = some row ∧
      row 0 = .scalar q_.1 ∧ row 1 = .scalar q_.2 ∧
      row 3 = (if live (u0.handleOf q_) then .nil else .scalar 1) ∧
      (above (u0.handleOf q_) = none → row 8 = .ptr e) := by
    intro e q_ hmem
    obtain ⟨r0, hlk0, r0_0, r0_1, r0_3, r0_8⟩ := hBaseE e q_ hmem
    have hm3 : u0.handleOf q_ ∈ baseRows3.keys := by rw [hB3KeysFull]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk0)
    obtain ⟨r3, hlk3⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hm3))
    have hf := hB3Fields (u0.handleOf q_) r0 r3 hlk0 hlk3
    exact ⟨r3, hlk3, hf.1.trans r0_0, hf.2.1.trans r0_1, hf.2.2.2.1.trans r0_3,
      fun hab => (hf.2.2.2.2.2.2.2 (List.mem_map.mpr ⟨(e, q_), hmem, rfl⟩)).trans (r0_8 hab)⟩
  let th1 := (entryRows1 ∪ oldOwnM ∪ ch2 ∪ xRows).insert uNode uRow
  have hth1Decomp : th1 = ch2 ∪ restTh1 := th_decomp_left (fRow := uRow) hDisE1C2 hDisMC2 hDisC2X huNotIn1
  have hdisT1B3 : th1.Disjoint baseRows3 := by
    rw [hth1Decomp]; exact rows_disjoint_union_left.mpr
      ⟨fun k ha hb => hdisC2B2 k ha (Finmap.mem_keys.mp (hB3Keys ▸ Finmap.mem_keys.mpr hb)),
       fun k ha hb => hdisB2Rest1 k (Finmap.mem_keys.mp (hB3Keys ▸ Finmap.mem_keys.mpr hb)) ha⟩
  have hdisT1F : th1.Disjoint frame := by
    rw [hth1Decomp]; exact rows_disjoint_union_left.mpr ⟨hdisC2F, hdisRest1F⟩
  have hdisB3F : baseRows3.Disjoint frame := fun k ha hb =>
    hdisB2F k (Finmap.mem_keys.mp (hB3Keys ▸ Finmap.mem_keys.mpr ha)) hb
  have hheap3' : s3.heap = th1 ∪ baseRows3 ∪ frame := by
    rw [hheap3, hth1Decomp]
    exact heap_extract_restore
      (fun k ha hb => hdisC2B2 k ha (Finmap.mem_keys.mp (hB3Keys ▸ Finmap.mem_keys.mpr hb)))
      (fun k ha hb => hdisB2Rest1 k (Finmap.mem_keys.mp (hB3Keys ▸ Finmap.mem_keys.mpr hb)) ha)
  have hretLen : retAddrs.length = (newlyVisible c.pts c1.pts).length := (packet10_length hretPkt).symm
  have huw1 : 115 ≤ unitWeight M := by unfold unitWeight; omega
  have huw2 : 7 + M.C ≤ unitWeight M := by
    have h1 : M.C ≤ (4 * M.C) * (M.C + 1) :=
      le_trans (by omega : M.C ≤ 4 * M.C) (Nat.le_mul_of_pos_right _ (by omega))
    unfold unitWeight; omega
  have hphiOut : 65 + wChild + (7 * retAddrs.length + 50) + treePhi M live c1 +
      M.C * (newlyVisible c.pts c1.pts).length + 16 * unitWeight M ≤ treePhi M live c := by
    rw [hretLen]; simp only [remUnits] at hphiC
    have hmul : (7 + M.C) * (newlyVisible c.pts c1.pts).length ≤ unitWeight M * (newlyVisible c.pts c1.pts).length :=
      Nat.mul_le_mul_right _ huw2
    have hmul2 : unitWeight M * ((newlyVisible c.pts c1.pts).length + 17) =
        unitWeight M * (newlyVisible c.pts c1.pts).length + 17 * unitWeight M := by ring
    have hmul3 : (7 + M.C) * (newlyVisible c.pts c1.pts).length =
        7 * (newlyVisible c.pts c1.pts).length + M.C * (newlyVisible c.pts c1.pts).length := by ring
    omega
  refine ⟨s3, c1, ch2, entryRows1, baseRows3, topC1, leafC1, headC1, 65 + wChild + (7 * retAddrs.length + 50),
    (((hrunMv.mono le_rfl hsSz).trans hrunC').trans (hrunRetW.mono le_rfl hs2Sz)).mono le_rfl (by simp),
    hphiOut,
    upperChain_len_le_add_newlyVisible,
    hsubForkC1, hvc1, hfitsC1, hcleanC1, hlinjC.mono hremC.subset, hremC, hdisVX1,
    fun q_ hq_ hnx => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hq_
      rcases hq_ with hP | rfl
      · exact fun m => hPOut q_ hP hnx (hremC.pts_subset m)
      · exact hremC.absent,
    hS'In,
    fun e he hl => by
      rcases hKeepAll e he hl with heC | ⟨a, ha, heq⟩
      · by_cases heqQ : e.2 = q
        · right; refine ⟨cur, heqQ ▸ List.mem_append_right _ (.head _), ?_⟩
          have heC' : (e.1, q) ∈ c.elems := by rwa [← heqQ]
          rw [heqQ]; exact (hvc.visible_unique hqVC heC' hmQC).trans hbEq
        · left; exact hremC.preserve e heC heqQ (.inl hl)
      · exact .inr ⟨a, List.mem_append_left _ ha, heq⟩,
    habNextEq ▸ hC2, hsbC3, hDll1, hB3KeysFull,
    fun k hnk => by
      have hneB : k ≠ b := fun eq => hnk (eq ▸ hbInC)
      exact (hB3Other k hneB).trans ((hdeltaC.outside k hnk).trans (hB1Other k hneB)),
    hB3Fields,
    fun k hkC hkNotC1 hkNotE => by
      have hneB : k ≠ b := fun eq => hkNotE (List.mem_map.mpr ⟨(cur, q), hSplit ▸ List.mem_append_right _ (.head _), eq.symm⟩)
      obtain ⟨r2, hlk2, h6, h7, h8⟩ := hdeltaC.removed_nil k hkC hkNotC1
      exact ⟨r2, (hB3Other k hneB).trans hlk2, h6, h7, h8⟩,
    hBaseE3, hDisC2X, hDisMC2, hDisE1C2, hDisE1X, hDisE1M, huNotIn1, hdisT1B3, hdisT1F, hdisB3F,
    hheap3', hmode3, hstk3, hnode3, hret3, hpend3.trans hcur1, hnil3, hdone3⟩

/-- Inner extraction loop (`MODE 4`) walking down the remaining suffix `S` of `u0`'s `entries`:
skips vertices already in `x0` (`extractSkip_step`) and removes vertices from `c`
(`extractMove_step` + child `ChildCapSpec` + `returnWaitExtract_step`), landing at `rPend = .nil`. -/
private theorem properFork_extract_loop (M : PhysMerger) {live : ℕ → Bool} {fa fb : Form}
    {capC : TNode M → ℕ → ℕ → ℕ}
    {c0 : TNode M} {xElems : List Elem} {oldDir : ℕ} {oldLoc : LocatorTable} {oldPhi : ℕ} {oldOwnM : Rows 10}
    {uNode cNode xNode : ℕ} {above : ℕ → Option ℕ} {headOpt : Option ℕ}
    {xRows baseRows0 frame : Rows 10} {entries : List (ℕ × Point)}
    {parentStk savedRet : Word} {P_cap : ℕ}
    (hChildC : ChildCapSpec M (.branch false fa fb) live capC)
    (hvu0 : (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).Valid M)
    (hclean0 : TreeClean live (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM))
    (hEntries : entries.map Prod.snd = UpperChain (c0.pts ∪ (TNode.leaf (M := M) xElems).pts))
    (hxCard : xRows.keys.card = 1 + xElems.length)
    (hCap : ExtractPeakCap M (.branch false fa fb) capC c0 xElems.length entries.length oldOwnM.keys.card baseRows0.keys.card frame.keys.card P_cap)
    (S : List (ℕ × Point)) :
    ∀ {P : List (ℕ × Point)} {c : TNode M}
      {ch entryRows baseRows : Rows 10}
      {topC : ℕ → Option ℕ} {leafC : ℕ → Option (ℕ × ℕ)} {headC : Option ℕ}
      {s : Store (Regs M) 10},
      entries = P ++ S →
      SubFork c c0 → c.Valid M → TNode.Fits (.branch false fa fb) true c →
      TreeClean live c → LiveInj live c →
      Disjoint (vertexFinset c.pts) (vertexFinset (TNode.leaf (M := M) xElems).pts) →
      (∀ q ∈ P.map Prod.snd, q ∉ vertexFinset (TNode.leaf (M := M) xElems).pts → q ∉ c.pts) →
      (∀ q ∈ S.map Prod.snd, q ∉ vertexFinset (TNode.leaf (M := M) xElems).pts →
        q ∈ vertexFinset c.pts ∧ c.handleOf q = (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) →
      (∀ e ∈ c0.elems, live e.1 = true →
        e ∈ c.elems ∨ ∃ a, (a, e.2) ∈ P ∧ e.1 = (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf e.2) →
      TreeRep M (.branch false fa fb) c cNode
        (fun b => if b ∈ c.addrs then (S.find? (fun eq_ => (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2 == b)).map Prod.fst else none)
        topC leafC headC ch →
      SubBase live c
        (fun b => if b ∈ c.addrs then (S.find? (fun eq_ => (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2 == b)).map Prod.fst else none)
        topC leafC baseRows →
      DLL (fun q n p =>
        let b := (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q
        let sd := decide (q ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
        let bel := if q ∈ S.map Prod.snd ∧ !sd then topC b else none
        locEntryRow b n p (oldLoc.locate q) uNode sd bel (above b)) entryRows none headOpt entries →
      baseRows.keys = baseRows0.keys →
      (∀ e q, (e, q) ∈ entries → ∃ row, baseRows.lookup ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) = some row ∧
        row 0 = .scalar q.1 ∧ row 1 = .scalar q.2 ∧
        row 3 = (if live ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) then .nil else .scalar 1) ∧
        (above ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) = none → row 8 = .ptr e)) →
      ch.Disjoint xRows → oldOwnM.Disjoint ch → oldOwnM.Disjoint xRows →
      entryRows.Disjoint ch → entryRows.Disjoint xRows → entryRows.Disjoint oldOwnM →
      uNode ∉ entryRows ∪ oldOwnM ∪ ch ∪ xRows →
      ((entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode
        (forkNodeRow true entries.length headOpt cNode xNode oldDir)).Disjoint baseRows →
      ((entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode
        (forkNodeRow true entries.length headOpt cNode xNode oldDir)).Disjoint frame →
      baseRows.Disjoint frame →
      s.heap = ((entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode
        (forkNodeRow true entries.length headOpt cNode xNode oldDir)) ∪ baseRows ∪ frame →
      s.reg (rMode M) = .scalar 4 → s.reg (rStk M) = parentStk →
      s.reg (rNode M) = .ptr uNode → s.reg (rRet M) = savedRet →
      s.reg (rPend M) = optPtr (S.head?.map Prod.fst) →
      s.reg (rNil M) = .nil → s.reg (rDone M) = .scalar 5 →
      let mRem := (S.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length
      ∃ (t_st : Store (Regs M) 10) (c' : TNode M) (ch' entryRows' baseRows' : Rows 10)
        (topC' : ℕ → Option ℕ) (leafC' : ℕ → Option (ℕ × ℕ)) (headC' : Option ℕ)
        (wLoop Rsum : ℕ),
        LoopRunsTo (engine M) s t_st wLoop P_cap ∧
        wLoop + treePhi M live c' + M.C * Rsum + 16 * unitWeight M * mRem ≤
          treePhi M live c + 25 * (S.length - mRem) ∧
        (UpperChain c'.pts).length ≤ (UpperChain c.pts).length + Rsum ∧
        SubFork c' c ∧ c'.Valid M ∧ TNode.Fits (.branch false fa fb) true c' ∧
        TreeClean live c' ∧ LiveInj live c' ∧
        Disjoint (vertexFinset c'.pts) (vertexFinset (TNode.leaf (M := M) xElems).pts) ∧
        (∀ q ∈ entries.map Prod.snd, q ∉ vertexFinset (TNode.leaf (M := M) xElems).pts → q ∉ c'.pts) ∧
        (∀ e ∈ c0.elems, live e.1 = true → e ∈ c'.elems ∨ ∃ a, (a, e.2) ∈ entries ∧ e.1 = (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf e.2) ∧
        TreeRep M (.branch false fa fb) c' cNode (fun _ => none) topC' leafC' headC' ch' ∧
        SubBase live c' (fun _ => none) topC' leafC' baseRows' ∧
        DLL (fun q n p =>
          let b := (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q
          let sd := decide (q ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
          locEntryRow b n p (oldLoc.locate q) uNode sd none (above b)) entryRows' none headOpt entries ∧
        baseRows'.keys = baseRows.keys ∧
        (∀ k, k ∉ c.addrs → baseRows'.lookup k = baseRows.lookup k) ∧
        (∀ k r1 r2, baseRows.lookup k = some r1 → baseRows'.lookup k = some r2 →
          r2 0 = r1 0 ∧ r2 1 = r1 1 ∧ r2 2 = r1 2 ∧ r2 3 = r1 3 ∧
          r2 4 = r1 4 ∧ r2 5 = r1 5 ∧ r2 9 = r1 9 ∧
          ((k ∈ entries.map (fun eq_ => (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2)) → r2 8 = r1 8)) ∧
        (∀ k ∈ c.addrs, k ∉ c'.addrs → k ∉ entries.map (fun eq_ => (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf eq_.2) →
          ∃ r2, baseRows'.lookup k = some r2 ∧ r2 6 = .nil ∧ r2 7 = .nil ∧ r2 8 = .nil) ∧
        (∀ e q, (e, q) ∈ entries → ∃ row, baseRows'.lookup ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) = some row ∧
          row 0 = .scalar q.1 ∧ row 1 = .scalar q.2 ∧
          row 3 = (if live ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) then .nil else .scalar 1) ∧
          (above ((TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q) = none → row 8 = .ptr e)) ∧
        ch'.Disjoint xRows ∧ oldOwnM.Disjoint ch' ∧ entryRows'.Disjoint ch' ∧
        entryRows'.Disjoint xRows ∧ entryRows'.Disjoint oldOwnM ∧
        uNode ∉ entryRows' ∪ oldOwnM ∪ ch' ∪ xRows ∧
        let th' := (entryRows' ∪ oldOwnM ∪ ch' ∪ xRows).insert uNode
          (forkNodeRow true entries.length headOpt cNode xNode oldDir)
        th'.Disjoint baseRows' ∧ th'.Disjoint frame ∧ baseRows'.Disjoint frame ∧
        t_st.heap = th' ∪ baseRows' ∪ frame ∧
        t_st.reg (rMode M) = .scalar 4 ∧ t_st.reg (rStk M) = parentStk ∧
        t_st.reg (rNode M) = .ptr uNode ∧ t_st.reg (rRet M) = savedRet ∧
        t_st.reg (rPend M) = .nil ∧ t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  let x0 : TNode M := .leaf xElems
  let u0 : TNode M := .fork c0 x0 oldDir oldLoc oldPhi oldOwnM
  have hndPts : (entries.map Prod.snd).Nodup := by rw [hEntries]; exact upperChain_nodup' _
  have hdisA0 : Disjoint c0.addrs x0.addrs := hvu0.2.2.1
  induction S with
  | nil =>
    intro P c ch entryRows baseRows topC leafC headC s
      hSplit hcSub hvc hfitsC hcleanC hlinjC hdisVX hPOut _ hKeepAll hC hsbC hDll hBKeys hBaseE
      hDisCX hDisMC hDisMX hDisEC hDisEX hDisEM huNotIn hdisTB hdisTF hdisBF
      hheap hmode hstk hnode hret hpend hnil hdone
    have hPeq : P = entries := by simpa using hSplit.symm
    subst P
    have habNil : (fun b => if b ∈ c.addrs then (([] : List (ℕ × Point)).find? (fun eq_ => u0.handleOf eq_.2 == b)).map Prod.fst else none) =
        fun _ => none := by funext b; simp
    have hDll' : DLL (fun q n p =>
        let b := u0.handleOf q
        let sd := decide (q ∈ vertexFinset x0.pts)
        locEntryRow b n p (oldLoc.locate q) uNode sd none (above b)) entryRows none headOpt entries := by
      simpa [x0, u0] using hDll
    have hSz : s.size ≤ P_cap := by
      obtain ⟨hSz1, _, _, _⟩ := hCap c ch hcSub hvc hfitsC hC.card_eq
      change s.heap.keys.card ≤ P_cap
      rw [hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩), rows_union_card hdisTB,
        keys_insert_eq, Finset.card_insert_of_notMem (fun m => huNotIn (Finmap.mem_keys.mp m)),
        rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisEX, hDisMX⟩, hDisCX⟩),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hDisEC, hDisMC⟩), rows_union_card hDisEM,
        hDll.card_eq, hxCard, hBKeys]
      omega
    refine ⟨s, c, ch, entryRows, baseRows, topC, leafC, headC, 0, 0,
      (LoopRunsTo.refl (engine M) s).mono le_rfl hSz, by simp, by omega,
      SubFork.refl c, hvc, hfitsC, hcleanC, hlinjC, hdisVX, hPOut, hKeepAll,
      habNil ▸ hC, habNil ▸ hsbC, hDll', rfl, fun _ _ => rfl,
      fun k r1 r2 h1 h2 => by obtain rfl := Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      fun k hm hnot _ => (hnot hm).elim, hBaseE,
      hDisCX, hDisMC, hDisEC, hDisEX, hDisEM, huNotIn, hdisTB, hdisTF, hdisBF, hheap,
      hmode, hstk, hnode, hret, by simpa [optPtr] using hpend, hnil, hdone⟩
  | cons cq S' ih =>
    rcases cq with ⟨cur, q⟩
    intro P c ch entryRows baseRows topC leafC headC s
      hSplit hcSub hvc hfitsC hcleanC hlinjC hdisVX hPOut hSIn hKeepAll hC hsbC hDll hBKeys hBaseE
      hDisCX hDisMC hDisMX hDisEC hDisEX hDisEM huNotIn hdisTB hdisTF hdisBF
      hheap hmode hstk hnode hret hpend hnil hdone
    let uRow := forkNodeRow true entries.length headOpt cNode xNode oldDir
    let th := (entryRows ∪ oldOwnM ∪ ch ∪ xRows).insert uNode uRow
    have hpendCur : s.reg (rPend M) = .ptr cur := by simpa [optPtr] using hpend
    have hSplit' : entries = (P ++ [(cur, q)]) ++ S' := by rw [hSplit]; simp [List.append_assoc]
    let prevOpt : Option ℕ := if h0 : P.length = 0 then none else some (P ++ (cur, q) :: S')[P.length - 1].1
    have hlkCurRaw := DLL.lookup_at (hSplit ▸ hDll) (i := P.length) (by simp)
    have hidxCur : (P ++ (cur, q) :: S')[P.length]'(by simp) = (cur, q) := by simp
    have hidxNext : (P ++ (cur, q) :: S')[P.length + 1]?.map Prod.fst = S'.head?.map Prod.fst := by
      cases S' with
      | nil => simp
      | cons z zs => simp
    let curRow : Fin 10 → Word :=
      locEntryRow (u0.handleOf q) (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode
        (decide (q ∈ vertexFinset x0.pts))
        (if q ∈ ((cur, q) :: S').map Prod.snd ∧ !decide (q ∈ vertexFinset x0.pts) then topC (u0.handleOf q) else none)
        (above (u0.handleOf q))
    have hlkCurE : entryRows.lookup cur = some curRow := by
      have hfst : (P ++ (cur, q) :: S')[P.length].1 = cur := congrArg Prod.fst hidxCur
      rw [hfst, hidxCur, hidxNext] at hlkCurRaw
      simpa only [prevOpt, curRow, x0, u0] using hlkCurRaw
    have hcurRowEq : curRow =
        locEntryRow (u0.handleOf q) (S'.head?.map Prod.fst) prevOpt (oldLoc.locate q) uNode
          (decide (q ∈ vertexFinset x0.pts))
          (if q ∈ ((cur, q) :: S').map Prod.snd ∧ !decide (q ∈ vertexFinset x0.pts) then topC (u0.handleOf q) else none)
          (above (u0.handleOf q)) := rfl
    have hcurInE : cur ∈ entryRows := Finmap.mem_of_lookup_eq_some hlkCurE
    have hcurInTh : cur ∈ th := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcurInE)))))))
    have hcurNeU : cur ≠ uNode := fun eq => huNotIn (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcurInE))))))
    have hlkCurTh : th.lookup cur = some curRow := by
      rw [Finmap.lookup_insert_of_ne _ hcurNeU,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hcurInE)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcurInE)),
        Finmap.lookup_union_left hcurInE, hlkCurE]
    have hlkCurS : s.heap.lookup cur = some curRow := by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcurInTh)), Finmap.lookup_union_left hcurInTh, hlkCurTh]
    have hcur1 : curRow 1 = optPtr (S'.head?.map Prod.fst) := by
      rw [hcurRowEq]; simp [locEntryRow, mkRow]
    have hqNotP : q ∉ P.map Prod.snd := by
      intro hm; rw [hSplit, List.map_append, List.map_cons, List.nodup_append] at hndPts
      exact hndPts.2.2 q hm q List.mem_cons_self rfl
    have hqNotS' : q ∉ S'.map Prod.snd := by
      intro hm; rw [hSplit, List.map_append, List.map_cons, List.nodup_append] at hndPts
      exact (List.nodup_cons.mp hndPts.2.1).1 hm
    obtain ⟨hSz1, hCapC, hCapRet, _⟩ := hCap c ch hcSub hvc hfitsC hC.card_eq
    have hsSz : s.size + 1 ≤ P_cap := by
      change s.heap.keys.card + 1 ≤ P_cap
      rw [hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩), rows_union_card hdisTB,
        keys_insert_eq, Finset.card_insert_of_notMem (fun m => huNotIn (Finmap.mem_keys.mp m)),
        rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisEX, hDisMX⟩, hDisCX⟩),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hDisEC, hDisMC⟩), rows_union_card hDisEM,
        hDll.card_eq, hxCard, hBKeys]
      omega
    by_cases hqX : q ∈ vertexFinset x0.pts
    · -- Case 1: `q ∈ vertexFinset x0.pts` -> `extractSkip_step`
      have hcur5 : curRow 5 = .scalar 1 := by rw [hcurRowEq]; simp [locEntryRow, mkRow, hqX]
      obtain ⟨s1, hrunSk, hheap1, hmode1, hpend1, hstk1, hnode1, hret1, hnil1, hdone1⟩ :=
        extractSkip_step M hlkCurS hcur5 hcur1 hmode hpendCur hnil hdone
      have hqHndX : u0.handleOf q ∈ x0.addrs := by
        have hmX := TNode.handleOf_mem (t := x0) (upperVertices_subset _ (mem_vertexFinset.mp hqX))
        have hqVT : q ∈ vertexFinset u0.pts := by
          have : q ∈ UpperChain (c0.pts ∪ x0.pts) := hEntries ▸ (hSplit ▸ List.mem_map_of_mem (f := Prod.snd) (List.mem_append_right _ (.head _)))
          simpa [u0, TNode.pts_fork] using mem_vertexFinset.mpr (mem_upperChain.mp this)
        have hmU := TNode.handleOf_mem (t := u0) (upperVertices_subset _ (mem_vertexFinset.mp hqVT))
        have heq := hvu0.visible_unique hqVT (mem_union_right _ hmX) hmU
        rw [← heq]; exact mem_image_of_mem Prod.fst hmX
      have habEq : (fun b => if b ∈ c.addrs then (((cur, q) :: S').find? (fun eq_ => u0.handleOf eq_.2 == b)).map Prod.fst else none) =
          (fun b => if b ∈ c.addrs then (S'.find? (fun eq_ => u0.handleOf eq_.2 == b)).map Prod.fst else none) := by
        funext b
        by_cases hbc : b ∈ c.addrs
        · have hne : u0.handleOf q ≠ b := fun eq =>
            Finset.disjoint_left.mp hdisA0 (image_subset_image hcSub.1 hbc) (eq ▸ hqHndX)
          simp [hbc, hne]
        · simp [hbc]
      have hdecX : decide (q ∈ vertexFinset (TNode.leaf (M := M) xElems).pts) = true := decide_eq_true hqX
      have hDllNext : DLL (fun q_ n p =>
          let b := (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).handleOf q_
          let sd := decide (q_ ∈ vertexFinset (TNode.leaf (M := M) xElems).pts)
          let bel := if q_ ∈ S'.map Prod.snd ∧ !sd then topC b else none
          locEntryRow b n p (oldLoc.locate q_) uNode sd bel (above b)) entryRows none headOpt entries := by
        refine DLL.congr hDll fun ax _ n p => ?_
        dsimp only
        by_cases hqq : ax.2 = q
        · rw [hqq]; simp only [hdecX, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte]
        · have hmemEq : (ax.2 ∈ ((cur, q) :: S').map Prod.snd) ↔ ax.2 ∈ S'.map Prod.snd := by simp [hqq]
          simp only [hmemEq]
      obtain ⟨t_st, c', ch', entryRows', baseRows', topC', leafC', headC', wRest, Rsum,
          hrunRest, hphiRest, hUlen, hcSub', hvc', hfitsC', hcleanC', hlinjC', hdisVX', hOut', hKeep',
          hC', hsbC', hDll', hBKeys', hBOut', hBKeep', hBRem', hBaseE',
          hDisCX', hDisMC', hDisEC', hDisEX', hDisEM', huNotIn', hdisT'B', hdisT'F', hdisB'F',
          hheap', hmode', hstk', hnode', hret', hpend', hnil', hdone'⟩ :=
        ih hSplit' hcSub hvc hfitsC hcleanC hlinjC hdisVX
          (fun q_ hq_ hnx => by
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hq_
            rcases hq_ with hP | rfl
            · exact hPOut q_ hP hnx
            · exact (hnx hqX).elim)
          (fun q_ hq_ hnx => hSIn q_ (List.mem_cons_of_mem _ hq_) hnx)
          (fun e he hl => (hKeepAll e he hl).imp_right fun ⟨a, ha, heq⟩ => ⟨a, List.mem_append_left _ ha, heq⟩)
          (habEq ▸ hC) (habEq ▸ hsbC) hDllNext hBKeys hBaseE
          hDisCX hDisMC hDisMX hDisEC hDisEX hDisEM huNotIn hdisTB hdisTF hdisBF
          (hheap1.trans hheap) hmode1 (hstk1.trans hstk) (hnode1.trans hnode) (hret1.trans hret) hpend1 hnil1 hdone1
      have hmEq : (((cur, q) :: S').filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length =
          (S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length := by
        simp only [List.filter_cons, hdecX, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hflLe : (S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length ≤ S'.length :=
        List.length_filter_le ..
      refine ⟨t_st, c', ch', entryRows', baseRows', topC', leafC', headC', 25 + wRest, Rsum,
        (hrunSk.trans hrunRest).mono le_rfl (max_le (by omega) le_rfl),
        by rw [hmEq]; simp only [List.length_cons]; omega,
        hUlen, hcSub', hvc', hfitsC', hcleanC', hlinjC', hdisVX', hOut', hKeep',
        hC', hsbC', hDll', hBKeys', hBOut', hBKeep', hBRem', hBaseE',
        hDisCX', hDisMC', hDisEC', hDisEX', hDisEM', huNotIn', hdisT'B', hdisT'F', hdisB'F',
        hheap', hmode', hstk', hnode', hret', hpend', hnil', hdone'⟩
    · -- Case 2: `q ∉ vertexFinset x0.pts` -> `properFork_extract_move_one` + `ih`
      obtain ⟨s3, c1, ch2, entryRows1, baseRows3, topC1, leafC1, headC1, wStep,
          hrunStep, hphiStep, hUlen1, hcSub1, hvc1, hfitsC1, hcleanC1, hlinjC1, hremC,
          hdisVX1, hPOut1, hS'In, hKeepAll1, hC2, hsbC3, hDll1, hB3KeysFull, hB3Out, hB3Fields, hB3Rem, hBaseE3,
          hDisC2X, hDisMC2, hDisE1C2, hDisE1X, hDisE1M, huNotIn1, hdisT1B3, hdisT1F, hdisB3F,
          hheap3', hmode3, hstk3, hnode3, hret3, hpend3, hnil3, hdone3⟩ :=
        properFork_extract_move_one M hChildC hvu0 hclean0 hEntries hxCard hCap
          hSplit hqX hcSub hvc hfitsC hcleanC hlinjC hdisVX hPOut hSIn hKeepAll hC hsbC hDll hBKeys hBaseE
          hDisCX hDisMC hDisMX hDisEC hDisEX hDisEM huNotIn hdisTB hdisTF hdisBF
          hheap hmode hstk hnode hret hpendCur hnil hdone
      obtain ⟨t_st, c', ch', entryRows', baseRows', topC', leafC', headC', wRest, RsumRest,
          hrunRest, hphiRest, hUlenRest, hcSub', hvc', hfitsC', hcleanC', hlinjC', hdisVX', hOut', hKeep',
          hC', hsbC', hDll', hBKeys', hBOut', hBKeep', hBRem', hBaseE',
          hDisCX', hDisMC', hDisEC', hDisEX', hDisEM', huNotIn', hdisT'B', hdisT'F', hdisB'F',
          hheap', hmode', hstk', hnode', hret', hpend', hnil', hdone'⟩ :=
        ih hSplit' (hcSub1.trans hcSub) hvc1 hfitsC1 hcleanC1 hlinjC1 hdisVX1
          hPOut1 hS'In hKeepAll1 hC2 hsbC3 hDll1 (hB3KeysFull.trans hBKeys) hBaseE3
          hDisC2X hDisMC2 hDisMX hDisE1C2 hDisE1X hDisE1M huNotIn1 hdisT1B3 hdisT1F hdisB3F
          hheap3' hmode3 hstk3 hnode3 hret3 hpend3 hnil3 hdone3
      have hdecX : decide (q ∈ vertexFinset (TNode.leaf (M := M) xElems).pts) = false := decide_eq_false hqX
      have hmEq : (((cur, q) :: S').filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length =
          (S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length + 1 := by
        simp only [List.filter_cons, hdecX, Bool.not_false, ↓reduceIte, List.length_cons]
      have hflLe : (S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length ≤ S'.length :=
        List.length_filter_le ..
      refine ⟨t_st, c', ch', entryRows', baseRows', topC', leafC', headC',
        wStep + wRest, (newlyVisible c.pts c1.pts).length + RsumRest,
        (hrunStep.trans hrunRest).mono le_rfl (by simp),
        by
          rw [hmEq]; simp only [List.length_cons]
          have hsub : (S'.length + 1) - ((S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length + 1) =
              S'.length - (S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length := by omega
          have hmul1 : M.C * ((newlyVisible c.pts c1.pts).length + RsumRest) =
              M.C * (newlyVisible c.pts c1.pts).length + M.C * RsumRest := Nat.mul_add ..
          have hmul2 : 16 * unitWeight M * ((S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length + 1) =
              16 * unitWeight M * (S'.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length + 16 * unitWeight M := Nat.mul_succ ..
          rw [hsub, hmul1, hmul2]; omega,
        by omega,
        hcSub'.trans hcSub1, hvc', hfitsC', hcleanC', hlinjC', hdisVX', hOut', hKeep',
        hC', hsbC', hDll', hBKeys'.trans hB3KeysFull,
        fun k hnk => (hBOut' k (fun m => hnk (hremC.addrs_subset m))).trans (hB3Out k hnk),
        fun k r0 rF hlk0 hlkF => by
          have hm3 : k ∈ baseRows3.keys := by rw [hB3KeysFull]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk0)
          obtain ⟨r3, hlk3⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hm3))
          have h03 := hB3Fields k r0 r3 hlk0 hlk3
          have h3F := hBKeep' k r3 rF hlk3 hlkF
          exact ⟨h3F.1.trans h03.1, h3F.2.1.trans h03.2.1, h3F.2.2.1.trans h03.2.2.1,
            h3F.2.2.2.1.trans h03.2.2.2.1, h3F.2.2.2.2.1.trans h03.2.2.2.2.1,
            h3F.2.2.2.2.2.1.trans h03.2.2.2.2.2.1, h3F.2.2.2.2.2.2.1.trans h03.2.2.2.2.2.2.1,
            fun hE => (h3F.2.2.2.2.2.2.2 hE).trans (h03.2.2.2.2.2.2.2 hE)⟩,
        fun k hkC hkNotC' hkNotE => by
          by_cases hk1 : k ∈ c1.addrs
          · exact hBRem' k hk1 hkNotC' hkNotE
          · obtain ⟨r3, hlk3, h6, h7, h8⟩ := hB3Rem k hkC hk1 hkNotE
            exact ⟨r3, (hBOut' k hk1).trans hlk3, h6, h7, h8⟩,
        hBaseE', hDisCX', hDisMC', hDisEC', hDisEX', hDisEM', huNotIn', hdisT'B', hdisT'F', hdisB'F',
        hheap', hmode', hstk', hnode', hret', hpend', hnil', hdone'⟩

private theorem upperChain_sandwich {S T : Finset Point}
    (h1 : vertexFinset S ⊆ T) (h2 : T ⊆ S) : UpperChain T = UpperChain S := by
  have hcl : upperClosure (↑T : Set Point) = upperClosure (↑S : Set Point) := by
    apply le_antisymm
    · exact upperClosure_mono (Finset.coe_subset.mpr h2)
    · rw [← upperClosure_upperVertices S]
      have hsub : upperVertices (↑S : Set Point) ⊆ (↑T : Set Point) := fun p hp =>
        Finset.mem_coe.mpr (h1 (mem_vertexFinset.mpr hp))
      exact upperClosure_mono hsub
  have hv : vertexFinset T = vertexFinset S := by
    ext p
    have hve : upperVertices (↑T : Set Point) = upperVertices (↑S : Set Point) :=
      congrArg (Set.extremePoints ℝ) hcl
    simp [mem_vertexFinset, hve]
  simp only [UpperChain, hv]

private theorem treeRep_root_row_len {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th : Rows 10} (hv : t.Valid M) (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∃ row, th.lookup rNode = some row ∧ row 1 = .scalar (UpperChain t.pts).length := by
  cases hr with
  | leaf xs _ _ _ _ _ _ _ _ _ =>
    refine ⟨_, Finmap.lookup_insert _, ?_⟩
    have hlen : (UpperChain (TNode.leaf (M := M) xs).pts).length = xs.length := by
      rw [TNode.pts_leaf, ← hv.1, List.length_map]
    rw [hlen]; rfl
  | fork _ _ _ l r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨_, Finmap.lookup_insert _, by simp [forkNodeRow, mkRow, TNode.pts_fork]⟩

private theorem properFork_extract_credit_arith (M : PhysMerger) {live : ℕ → Bool}
    {c0 c' : TNode M} {xElems V_elems : List Elem}
    {oldDir newDir oldPhi phiM' wLoop Rsum wRec wCre m oldOwnCard : ℕ}
    {oldLoc locNew : LocatorTable} {oldOwnM ownM' : Rows 10}
    (hvx0 : (TNode.leaf (M := M) xElems).Valid M)
    (hvxNew : (TNode.leaf (M := M) V_elems).Valid M)
    (hvu0 : (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).Valid M)
    (hchain : UpperChain (TNode.fork c' (.leaf V_elems) newDir locNew phiM' ownM').pts =
      UpperChain (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).pts)
    (hsubU : (TNode.fork c' (.leaf V_elems) newDir locNew phiM' ownM').elems ⊆
      (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).elems)
    (hkeepU : ∀ e ∈ (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).elems,
      live e.1 = true → e ∈ (TNode.fork c' (.leaf V_elems) newDir locNew phiM' ownM').elems)
    (P : Finset Elem) (hVeq : V_elems.toFinset = xElems.toFinset ∪ P) (hPcard : P.card ≤ m)
    (hTrig : (UpperChain c0.pts).length + 3 * xElems.length < 2 * (m + xElems.length))
    (hOwnCard : oldOwnCard ≤ M.C * (1 + (UpperChain c0.pts).length + xElems.length))
    (hLoop : wLoop + treePhi M live c' + M.C * Rsum + 16 * unitWeight M * m ≤ treePhi M live c0 + 25 * xElems.length)
    (hC'len : (UpperChain c'.pts).length ≤ (UpperChain c0.pts).length + Rsum)
    (hRec : wRec ≤ M.C * (1 + oldOwnCard))
    (hCre : wCre + phiM' ≤ M.C * (1 + (UpperChain c'.pts).length + (m + xElems.length))) :
    40 + wLoop + (wRec + wCre + 7 * xElems.length + 45 * (m + xElems.length) + 80) +
      treePhi M live (.fork c' (.leaf V_elems) newDir locNew phiM' ownM') ≤
      treePhi M live (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM) + 40 := by
  let x0 : TNode M := .leaf xElems
  let xNew : TNode M := .leaf V_elems
  let u0 : TNode M := .fork c0 x0 oldDir oldLoc oldPhi oldOwnM
  let u' : TNode M := .fork c' xNew newDir locNew phiM' ownM'
  have hmPos : 1 ≤ m := by omega
  have hcLenLe : (UpperChain c0.pts).length + xElems.length + 1 ≤ 2 * m := by omega
  have hownM : oldOwnCard ≤ 2 * M.C * m := by
    have h1 : M.C * (1 + (UpperChain c0.pts).length + xElems.length) ≤ M.C * (2 * m) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : M.C * (2 * m) = 2 * M.C * m := by ring
    omega
  have hwRecM : wRec ≤ (M.C + 2 * M.C * M.C) * m := by
    have h1 : 1 + oldOwnCard ≤ (1 + 2 * M.C) * m := by
      have : 1 + 2 * M.C * m ≤ (1 + 2 * M.C) * m := by nlinarith
      omega
    have h2 : M.C * (1 + oldOwnCard) ≤ M.C * ((1 + 2 * M.C) * m) := Nat.mul_le_mul_left _ h1
    have h3 : M.C * ((1 + 2 * M.C) * m) = (M.C + 2 * M.C * M.C) * m := by ring
    omega
  have hwCreM : wCre + phiM' ≤ 3 * M.C * m + M.C * Rsum := by
    have h1 : 1 + (UpperChain c'.pts).length + (m + xElems.length) ≤ 3 * m + Rsum := by omega
    have h2 : M.C * (1 + (UpperChain c'.pts).length + (m + xElems.length)) ≤ M.C * (3 * m + Rsum) :=
      Nat.mul_le_mul_left _ h1
    have h3 : M.C * (3 * m + Rsum) = 3 * M.C * m + M.C * Rsum := by ring
    omega
  have hlinM : 25 * xElems.length + 7 * xElems.length + 45 * (m + xElems.length) + 80 ≤ 279 * m := by omega
  have hUnitBig : (M.C + 2 * M.C * M.C) + 3 * M.C + 279 ≤ unitWeight M := by
    unfold unitWeight
    have : 2 * M.C * M.C + 4 * M.C ≤ 4 * M.C * (M.C + 1) := by nlinarith
    omega
  have hCostM : wRec + wCre + phiM' + 25 * xElems.length + 7 * xElems.length + 45 * (m + xElems.length) + 80 ≤
      unitWeight M * m + M.C * Rsum := by
    have hmul : ((M.C + 2 * M.C * M.C) + 3 * M.C + 279) * m ≤ unitWeight M * m :=
      Nat.mul_le_mul_right _ hUnitBig
    have hexp : ((M.C + 2 * M.C * M.C) + 3 * M.C + 279) * m =
        (M.C + 2 * M.C * M.C) * m + 3 * M.C * m + 279 * m := by ring
    omega
  have hlev : TNode.levelCredit live u' = TNode.levelCredit live u0 :=
    TNode.levelCredit_relocate live hvu0 hchain hsubU hkeepU
  have hleafCr : xNew.credit live ≤ x0.credit live + 10 * (m : ℤ) := by
    have h1 := TNode.extractor_leaf_credit_bound live hvx0 hvxNew P hVeq
    have h2 : (P.card : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hPcard
    linarith
  have htotU0 : u0.totalCredit live = c0.totalCredit live + x0.credit live + 4 * u0.levelCredit live := by
    simp only [u0, x0, TNode.totalCredit, TNode.credit, TNode.internalCredit]; ring
  have htotU' : u'.totalCredit live = c'.totalCredit live + xNew.credit live + 4 * u'.levelCredit live := by
    simp only [u', xNew, TNode.totalCredit, TNode.credit, TNode.internalCredit]; ring
  have hcrDiff : (u'.totalCredit live).toNat + (c0.totalCredit live).toNat ≤
      (u0.totalCredit live).toNat + (c'.totalCredit live).toNat + 10 * m := by
    have hnnU0 := TNode.totalCredit_nonneg live u0
    have hnnC0 := TNode.totalCredit_nonneg live c0
    have hnnU' := TNode.totalCredit_nonneg live u'
    have hnnC' := TNode.totalCredit_nonneg live c'
    have hZ : u'.totalCredit live + c0.totalCredit live ≤ u0.totalCredit live + c'.totalCredit live + 10 * (m : ℤ) := by
      linarith
    omega
  have hcrMul : unitWeight M * (u'.totalCredit live).toNat + unitWeight M * (c0.totalCredit live).toNat ≤
      unitWeight M * (u0.totalCredit live).toNat + unitWeight M * (c'.totalCredit live).toNat + 10 * unitWeight M * m := by
    have h1 := Nat.mul_le_mul_left (unitWeight M) hcrDiff
    have h2 : unitWeight M * ((u'.totalCredit live).toNat + (c0.totalCredit live).toNat) =
        unitWeight M * (u'.totalCredit live).toNat + unitWeight M * (c0.totalCredit live).toNat := by ring
    have h3 : unitWeight M * ((u0.totalCredit live).toNat + (c'.totalCredit live).toNat + 10 * m) =
        unitWeight M * (u0.totalCredit live).toNat + unitWeight M * (c'.totalCredit live).toNat + 10 * unitWeight M * m := by ring
    omega
  have hphiU0 : treePhi M live u0 = c0.mergerPhi + oldPhi + unitWeight M * (u0.totalCredit live).toNat := by
    simp only [treePhi, u0, x0, TNode.mergerPhi, add_zero]
  have hphiU' : treePhi M live u' = c'.mergerPhi + phiM' + unitWeight M * (u'.totalCredit live).toNat := by
    simp only [treePhi, u', xNew, TNode.mergerPhi, add_zero]
  have hphiC0 : treePhi M live c0 = c0.mergerPhi + unitWeight M * (c0.totalCredit live).toNat := rfl
  have hphiC' : treePhi M live c' = c'.mergerPhi + unitWeight M * (c'.totalCredit live).toNat := rfl
  have h11 : unitWeight M * m + 10 * unitWeight M * m ≤ 16 * unitWeight M * m := by
    have : unitWeight M * m + 10 * unitWeight M * m = 11 * unitWeight M * m := by ring
    have : 11 * unitWeight M * m ≤ 16 * unitWeight M * m :=
      Nat.mul_le_mul_right m (Nat.mul_le_mul_right (unitWeight M) (by omega))
    omega
  change 40 + wLoop + (wRec + wCre + 7 * xElems.length + 45 * (m + xElems.length) + 80) + treePhi M live u' ≤
    treePhi M live u0 + 40
  omega

/-- Mode `3 (CHECK)` at a proper fork `u0 = .fork c0 (.leaf xElems) ...`:
runs `check_step`; if density holds, settles `Fits ... true u0` in 40 steps;
if violated, runs `properFork_extract_loop` + `extractFinish_step` to rebuild `u' = .fork c' (.leaf V_elems) ...`,
paying for everything from `treePhi u0` + 40! Reusable by BOTH `Delete` and `Join`. -/
theorem properFork_check_runs (M : PhysMerger) {live : ℕ → Bool} {fa fb : Form}
    {capC : TNode M → ℕ → ℕ → ℕ}
    {c0 : TNode M} {xElems : List Elem} {oldDir : ℕ} {oldLoc : LocatorTable}
    {oldPhi : ℕ} {oldOwnM : Rows 10}
    {uNode : ℕ} {above topU0 : ℕ → Option ℕ} {leafU0 : ℕ → Option (ℕ × ℕ)} {headU0 : Option ℕ}
    {th0 baseRows frame : Rows 10} {P_cap : ℕ}
    (hChildC : ChildCapSpec M (.branch false fa fb) live capC)
    (hvu0 : (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).Valid M)
    (hfits0 : TNode.Fits (.branch true (.branch false fa fb) .leaf) false (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM))
    (hclean0 : TreeClean live (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM))
    (hlinj0 : LiveInj live (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM))
    (hU0 : TreeRep M (.branch true (.branch false fa fb) .leaf) (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM)
      uNode above topU0 leafU0 headU0 th0)
    (hsbU0 : SubBase live (.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM) above topU0 leafU0 baseRows)
    (hCap : ExtractPeakCap M (.branch false fa fb) capC c0 xElems.length
      (UpperChain (TNode.fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM).pts).length
      oldOwnM.keys.card baseRows.keys.card frame.keys.card P_cap)
    (hdisTB : th0.Disjoint baseRows) (hdisTF : th0.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = th0 ∪ baseRows ∪ frame)
    (hmode : s.reg (rMode M) = .scalar 3) (hnode : s.reg (rNode M) = .ptr uNode)
    (hnil : s.reg (rNil M) = .nil) (hdone : s.reg (rDone M) = .scalar 5) :
    let u0 : TNode M := .fork c0 (.leaf xElems) oldDir oldLoc oldPhi oldOwnM
    ∃ (t_st : Store (Regs M) 10) (u' : TNode M) (th' baseRows' : Rows 10)
      (topU' : ℕ → Option ℕ) (leafU' : ℕ → Option (ℕ × ℕ)) (headU' : Option ℕ) (wCheck : ℕ),
      LoopRunsTo (engine M) s t_st wCheck P_cap ∧
      wCheck + treePhi M live u' ≤ treePhi M live u0 + 40 ∧
      t_st.heap = th' ∪ baseRows' ∪ frame ∧
      th'.Disjoint baseRows' ∧ th'.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      u'.Valid M ∧ TNode.Fits (.branch true (.branch false fa fb) .leaf) true u' ∧ TreeClean live u' ∧
      u'.elems ⊆ u0.elems ∧
      (∀ e ∈ u0.elems, live e.1 = true → e ∈ u'.elems) ∧
      UpperChain u'.pts = UpperChain u0.pts ∧
      (∀ q ∈ vertexFinset u0.pts, u'.handleOf q = u0.handleOf q) ∧
      TreeRep M (.branch true (.branch false fa fb) .leaf) u' uNode above topU' leafU' headU' th' ∧
      SubBase live u' above topU' leafU' baseRows' ∧
      BaseDelta u0 u' above baseRows baseRows' ∧
      (∀ q ∈ vertexFinset u0.pts, topU' (u'.handleOf q) = topU0 (u0.handleOf q)) ∧
      t_st.reg (rMode M) = .scalar 1 ∧ t_st.reg (rStk M) = s.reg (rStk M) ∧
      t_st.reg (rNode M) = .ptr uNode ∧ t_st.reg (rRet M) = s.reg (rRet M) ∧
      t_st.reg (rNil M) = .nil ∧ t_st.reg (rDone M) = .scalar 5 := by
  cases hU0 with
  | @fork _ _ _ _ _ _ _ _ _ _ cNode xNode _ topC0 topX0 leafC0 leafX0 headC0 headX0 _ ch0 xRows entryRows entries
      hEntries hDll hEntryAddr hC0 hX0 hDisCX0 hDisMC0 hDisMX0 hDisEC0 hDisEX0 hDisEM0 huNotIn0 hAbOrig =>
    set x0 : TNode M := .leaf xElems
    set u0 : TNode M := .fork c0 x0 oldDir oldLoc oldPhi oldOwnM
    have ⟨hvc0, hvx0, hdisA0, hdisV0, hRepOld⟩ := hvu0
    have ⟨hfitsC0, _, hRootOK0⟩ := hfits0
    have ⟨hcProp0, _, hxSubV0, _⟩ := hRootOK0 rfl
    have hEntriesLen : entries.length = (UpperChain u0.pts).length := by
      rw [TNode.pts_fork]; exact (List.length_map Prod.snd).symm.trans (congrArg List.length hEntries)
    have hxPtsLen : (UpperChain x0.pts).length = xElems.length := by
      rw [TNode.pts_leaf, ← hvx0.1, List.length_map]
    have hxPtsCard : x0.pts.card = xElems.length := by
      have hndX : (xElems.map Prod.snd).Nodup := hvx0.1 ▸ upperChain_nodup' _
      rw [TNode.pts_leaf, List.toFinset_card_of_nodup hndX, List.length_map]
    have hxVertsEq : vertexFinset x0.pts = x0.pts := by
      ext q; constructor
      · exact fun h => upperVertices_subset _ (mem_vertexFinset.mp h)
      · exact fun h => visible_in_child subset_union_right h (hxSubV0 h)
    have hXCard : xRows.keys.card = 1 + xElems.length := by
      have := hX0.card_eq
      simp only [x0, TNode.nodes, TNode.entries, TNode.mergerSpace, add_zero] at this
      exact this
    let uRow := forkNodeRow true (UpperChain (c0.pts ∪ x0.pts)).length headU0 cNode xNode oldDir
    have huLkS : s.heap.lookup uNode = some uRow := by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    obtain ⟨cRow, hcLkC, hc1⟩ := treeRep_root_row_len hvc0 hC0
    have hcLkS : s.heap.lookup cNode = some cRow := by
      have hmemC : cNode ∈ ch0 := Finmap.mem_keys.mp hC0.root_mem
      have hneU : cNode ≠ uNode := fun eq => huNotIn0 (eq ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hmemC))))
      have hnEM : cNode ∉ entryRows ∪ oldOwnM := fun m =>
        (Finmap.mem_union.mp m).elim (fun m1 => hDisEC0 cNode m1 hmemC) (fun m2 => hDisMC0 cNode m2 hmemC)
      rw [hheap,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hmemC)))))))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hmemC)))))),
        Finmap.lookup_insert_of_ne _ hneU,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hmemC)),
        Finmap.lookup_union_right hnEM]
      exact hcLkC
    obtain ⟨xRow, hxLkX, hx1⟩ := treeRep_root_row_len hvx0 hX0
    have hxLkS : s.heap.lookup xNode = some xRow := by
      have hmemX : xNode ∈ xRows := Finmap.mem_keys.mp hX0.root_mem
      have hneU : xNode ≠ uNode := fun eq => huNotIn0 (eq ▸ Finmap.mem_union.mpr (.inr hmemX))
      have hnEMC : xNode ∉ entryRows ∪ oldOwnM ∪ ch0 := fun m =>
        (Finmap.mem_union.mp m).elim
          (fun m1 => (Finmap.mem_union.mp m1).elim (fun m2 => hDisEX0 xNode m2 hmemX) (fun m2 => hDisMX0 xNode m2 hmemX))
          (fun m1 => hDisCX0 xNode m1 hmemX)
      rw [hheap,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hmemX)))))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hmemX)))),
        Finmap.lookup_insert_of_ne _ hneU,
        Finmap.lookup_union_right hnEMC]
      exact hxLkX
    have hx1' : xRow 1 = .scalar xElems.length := by rwa [hxPtsLen] at hx1
    obtain ⟨hSz1, _, _, _⟩ := hCap c0 ch0 (SubFork.refl c0) hvc0 hfitsC0 hC0.card_eq
    have hsSz : s.size ≤ P_cap := by
      change s.heap.keys.card ≤ P_cap
      rw [hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisTF, hdisBF⟩), rows_union_card hdisTB,
        keys_insert_eq, Finset.card_insert_of_notMem (fun m => huNotIn0 (Finmap.mem_keys.mp m)),
        rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisEX0, hDisMX0⟩, hDisCX0⟩),
        rows_union_card (rows_disjoint_union_left.mpr ⟨hDisEC0, hDisMC0⟩), rows_union_card hDisEM0,
        hDll.card_eq, hEntriesLen, hXCard]
      omega
    obtain ⟨s1, hrunChk, hheap1, hmode1, hpend1, hstk1, hnode1, hret1, hnil1, hdone1⟩ :=
      check_step M (uLen := (UpperChain (c0.pts ∪ x0.pts)).length) (uHead := optPtr headU0)
        huLkS hcLkS hxLkS rfl rfl rfl rfl hc1 hx1' hmode hnode hnil hdone
    by_cases hTrig : (UpperChain c0.pts).length + 3 * xElems.length < 2 * (UpperChain (c0.pts ∪ x0.pts)).length
    · -- Rebuild branch: `properFork_extract_loop` + `extractFinish_step`
      have hmode1' : s1.reg (rMode M) = .scalar 4 := by simpa [hTrig] using hmode1
      have hpend1' : s1.reg (rPend M) = optPtr (entries.head?.map Prod.fst) := by
        have hp := hpend1 hTrig
        have hhd : headU0 = entries.head?.map Prod.fst := by
          cases entries with
          | nil => exact hDll.1
          | cons e es => exact hDll.1
        rwa [← hhd]
      have hTopXNone : ∀ b_, topX0 b_ = none := by
        have hX0' : TreeRep M .leaf (.leaf xElems) xNode _ topX0 leafX0 headX0 xRows := hX0
        cases hX0'; intro _; rfl
      have hDllInit : DLL (fun q_ n p =>
          let b := u0.handleOf q_
          let sd := decide (q_ ∈ vertexFinset x0.pts)
          let bel := if q_ ∈ entries.map Prod.snd ∧ !sd then topC0 b else none
          locEntryRow b n p (oldLoc.locate q_) uNode sd bel (above b)) entryRows none headU0 entries := by
        refine DLL.congr hDll fun ax hax n p => ?_
        dsimp only
        have hmem : ax.2 ∈ entries.map Prod.snd := List.mem_map_of_mem hax
        cases hsd : decide (ax.2 ∈ vertexFinset x0.pts) <;> simp [hmem, hTopXNone]
      have hsbC0 : SubBase live c0
          (fun b => if b ∈ c0.addrs then (entries.find? (fun eq_ => u0.handleOf eq_.2 == b)).map Prod.fst else none)
          topC0 leafC0 baseRows := by
        intro e he
        obtain ⟨r_, hlk_, h0, h1, h3, h6, h7, h8⟩ := hsbU0 e (mem_union_left _ he)
        have heInC0 : e.1 ∈ c0.addrs := mem_image_of_mem Prod.fst he
        refine ⟨r_, hlk_, h0, h1, h3, by simpa [heInC0] using h6, by simpa [heInC0] using h7, fun hab => ?_⟩
        simp only [heInC0, ↓reduceIte] at hab
        have hfind : entries.find? (fun eq_ => u0.handleOf eq_.2 == e.1) = none := by
          cases hf : entries.find? (fun eq_ => u0.handleOf eq_.2 == e.1) with
          | none => rfl
          | some _ => simp [hf] at hab
        have habU : above e.1 = none := by
          by_contra hne
          obtain ⟨q_, hqV, hqH⟩ := hAbOrig e.1 hne
          obtain ⟨a_, ha_⟩ := hEntryAddr q_ (mem_upperChain.mpr (mem_vertexFinset.mp hqV))
          have hsome : (entries.find? (fun eq_ => u0.handleOf eq_.2 == e.1)).isSome :=
            List.find?_isSome.mpr ⟨(a_, q_), ha_, by simp [hqH]⟩
          simp [hfind] at hsome
        have h8' := h8 habU
        simpa [hfind, heInC0] using h8'
      have hBaseE0 : ∀ e q_, (e, q_) ∈ entries → ∃ row, baseRows.lookup (u0.handleOf q_) = some row ∧
          row 0 = .scalar q_.1 ∧ row 1 = .scalar q_.2 ∧
          row 3 = (if live (u0.handleOf q_) then .nil else .scalar 1) ∧
          (above (u0.handleOf q_) = none → row 8 = .ptr e) := by
        intro e q_ hmem
        have hqU : q_ ∈ UpperChain u0.pts := by rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem hmem
        have hmU := TNode.handleOf_mem (t := u0) (upperVertices_subset _ (mem_upperChain.mp hqU))
        obtain ⟨row, hlk, h0, h1, h3, _, _, h8⟩ := hsbU0 (u0.handleOf q_, q_) hmU
        refine ⟨row, hlk, h0, h1, h3, fun hab => ?_⟩
        have h8' := h8 hab
        have hndPts : (entries.map Prod.snd).Nodup := by rw [hEntries]; exact upperChain_nodup' _
        have hfind : entries.find? (fun eq_ => u0.handleOf eq_.2 == u0.handleOf q_) = some (e, q_) := by
          rw [List.find?_eq_some_iff_append]
          refine ⟨beq_iff_eq.mpr rfl, ?_⟩
          obtain ⟨L1, L2, hsp⟩ := List.append_of_mem hmem
          refine ⟨L1, L2, hsp, fun x hx => ?_⟩
          rw [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro heq
          have hxV : x.2 ∈ vertexFinset u0.pts := by
            have : x.2 ∈ UpperChain u0.pts := by rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem (hsp ▸ List.mem_append_left _ hx)
            exact mem_vertexFinset.mpr (mem_upperChain.mp this)
          have hqV : q_ ∈ vertexFinset u0.pts := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
          have hxq := hvu0.handleOf_injOn (Finset.mem_coe.mpr hxV) (Finset.mem_coe.mpr hqV) heq
          rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hndPts
          exact hndPts.2.2 x.2 (List.mem_map_of_mem hx) q_ List.mem_cons_self hxq
        simpa [hfind, optPtr] using h8'
      have hSIn0 : ∀ q_ ∈ entries.map Prod.snd, q_ ∉ vertexFinset x0.pts →
          q_ ∈ vertexFinset c0.pts ∧ c0.handleOf q_ = u0.handleOf q_ := by
        intro q_ hq_ hnx
        have hqV : q_ ∈ vertexFinset (c0.pts ∪ x0.pts) := mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ hq_))
        have hqC : q_ ∈ vertexFinset c0.pts := by
          rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hqV)) with hc | hx
          · exact visible_in_child subset_union_left hc hqV
          · exact (hnx (visible_in_child subset_union_right hx hqV)).elim
        have hHnd := TNode.handleOf_fork_eq hvu0 hqV
        exact ⟨hqC, by simpa [hqC] using hHnd.symm⟩
      have hCap' : ExtractPeakCap M (.branch false fa fb) capC c0 xElems.length entries.length
          oldOwnM.keys.card baseRows.keys.card frame.keys.card P_cap := by
        rwa [hEntriesLen]
      have hLenEq : (UpperChain (c0.pts ∪ x0.pts)).length = entries.length := by
        rw [← TNode.pts_fork (dir := oldDir) (loc := oldLoc) (phiM := oldPhi) (ownM := oldOwnM), ← hEntriesLen]
      have hheap1' : s1.heap =
          ((entryRows ∪ oldOwnM ∪ ch0 ∪ xRows).insert uNode
            (forkNodeRow true entries.length headU0 cNode xNode oldDir)) ∪ baseRows ∪ frame := by
        rw [hheap1, hheap, hLenEq]
      have hdisTB' : ((entryRows ∪ oldOwnM ∪ ch0 ∪ xRows).insert uNode
          (forkNodeRow true entries.length headU0 cNode xNode oldDir)).Disjoint baseRows := by
        simpa only [hLenEq] using hdisTB
      have hdisTF' : ((entryRows ∪ oldOwnM ∪ ch0 ∪ xRows).insert uNode
          (forkNodeRow true entries.length headU0 cNode xNode oldDir)).Disjoint frame := by
        simpa only [hLenEq] using hdisTF
      obtain ⟨s2, c', ch', entryRows', baseRows1, topC', leafC', headC', wLoop, Rsum,
          hrunLoop, hphiLoop, hC'len, hcSub', hvc', hfitsC', hcleanC', _, hdisVX', hOut', hKeep',
          hC', hsbC', hDll', hB1Keys, hB1Out, hB1Keep, hB1Rem, hBaseE1,
          hDisCX', hDisMC', hDisEC', hDisEX', hDisEM', huNotIn', hdisT1B1, hdisT1F, hdisB1F,
          hheap2, hmode2, hstk2, hnode2, hret2, hpend2, hnil2, hdone2⟩ :=
        properFork_extract_loop M hChildC hvu0 hclean0 hEntries hXCard hCap'
          (P := []) (S := entries) rfl (SubFork.refl c0) hvc0 hfitsC0 hclean0.1
          (hlinj0.mono subset_union_left) hdisV0
          (fun _ h => by simp at h) hSIn0 (fun e he _ => .inl he)
          hC0 hsbC0 hDllInit rfl hBaseE0
          hDisCX0 hDisMC0 hDisMX0 hDisEC0 hDisEX0 hDisEM0 huNotIn0 hdisTB' hdisTF' hdisBF
          hheap1' hmode1' hstk1 hnode1 hret1 hpend1' hnil1 hdone1
      -- Prepare `extractFinish_step` from `hX0`
      have hX0' : TreeRep M .leaf (.leaf xElems) xNode _ topX0 leafX0 headX0 xRows := hX0
      cases hX0' with
      | @leaf _ cellsX _ _ _ oldXCells hMatchX hDllX hxNotOldX _ =>
        let V_elems : List Elem := entries.map (fun eq_ => (u0.handleOf eq_.2, eq_.2))
        let xNew : TNode M := .leaf V_elems
        have hVpts : (entries.map Prod.snd).toFinset = vertexFinset u0.pts := by
          rw [hEntries, upperChain_toFinset, TNode.pts_fork]
        have hEntriesV : entries.map Prod.snd = UpperChain (c'.pts ∪ (entries.map Prod.snd).toFinset) := by
          rw [hVpts]
          have h1 := upperChain_sandwich (S := u0.pts) (T := c'.pts ∪ vertexFinset u0.pts)
            subset_union_right
            (union_subset ((image_subset_image hcSub'.1).trans (by rw [TNode.pts_fork]; exact subset_union_left))
              (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)))
          rw [h1, TNode.pts_fork]; exact hEntries
        have hEntriesChain : entries.map Prod.snd = UpperChain (entries.map Prod.snd).toFinset := by
          rw [hVpts, upperChain_vertices, TNode.pts_fork]; exact hEntries
        have hndPts : (entries.map Prod.snd).Nodup := hEntries ▸ upperChain_nodup' _
        have hHndNd : (entries.map (fun eq_ => u0.handleOf eq_.2)).Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          simp only [List.getElem_map] at hij
          have hi : i.val < entries.length := by simpa using i.isLt
          have hj : j.val < entries.length := by simpa using j.isLt
          have hqi : entries[i.val].2 ∈ vertexFinset u0.pts := by
            have : entries[i.val].2 ∈ UpperChain u0.pts := by
              rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem (List.getElem_mem hi)
            exact mem_vertexFinset.mpr (mem_upperChain.mp this)
          have hqj : entries[j.val].2 ∈ vertexFinset u0.pts := by
            have : entries[j.val].2 ∈ UpperChain u0.pts := by
              rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem (List.getElem_mem hj)
            exact mem_vertexFinset.mpr (mem_upperChain.mp this)
          have hptEq := hvu0.handleOf_injOn (Finset.mem_coe.mpr hqi) (Finset.mem_coe.mpr hqj) hij
          have hidx := (List.Nodup.getElem_inj_iff hndPts).mp (by simpa using hptEq : (entries.map Prod.snd)[i.val]'(by simpa using hi) = (entries.map Prod.snd)[j.val]'(by simpa using hj))
          exact Fin.ext hidx
        have hDisAddrs : Disjoint c'.addrs (entries.map (fun eq_ => u0.handleOf eq_.2)).toFinset := by
          rw [Finset.disjoint_left]; intro k hkC' hkE
          obtain ⟨⟨e_, q_⟩, hmemE, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hkE)
          obtain ⟨e1, he1, he1eq⟩ := mem_image.mp hkC'
          have hqV : q_ ∈ vertexFinset u0.pts := by
            have : q_ ∈ UpperChain u0.pts := by rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem hmemE
            exact mem_vertexFinset.mpr (mem_upperChain.mp this)
          have hmU := TNode.handleOf_mem (t := u0) (upperVertices_subset _ (mem_vertexFinset.mp hqV))
          have heq := hvu0.addr_unique (mem_union_left _ (hcSub'.1 he1)) hmU he1eq
          have hqInC' : q_ ∈ c'.pts := mem_image.mpr ⟨e1, he1, congrArg Prod.snd heq⟩
          by_cases hqX : q_ ∈ vertexFinset x0.pts
          · have hmX := TNode.handleOf_mem (t := x0) (upperVertices_subset _ (mem_vertexFinset.mp hqX))
            have haddrX : u0.handleOf q_ ∈ x0.addrs := by
              have := hvu0.visible_unique hqV (mem_union_right _ hmX) hmU
              rw [← this]; exact mem_image_of_mem Prod.fst hmX
            exact Finset.disjoint_left.mp hdisA0 (image_subset_image hcSub'.1 hkC') haddrX
          · exact hOut' q_ (List.mem_map_of_mem hmemE) hqX hqInC'
        have hDisVerts : Disjoint (vertexFinset c'.pts) (vertexFinset (entries.map Prod.snd).toFinset) := by
          rw [Finset.disjoint_left]; intro q_ hqC' hqV
          have hqE : q_ ∈ entries.map Prod.snd := List.mem_toFinset.mp (upperVertices_subset _ (mem_vertexFinset.mp hqV))
          by_cases hqX : q_ ∈ vertexFinset x0.pts
          · exact Finset.disjoint_left.mp hdisVX' hqC' hqX
          · exact hOut' q_ hqE hqX (upperVertices_subset _ (mem_vertexFinset.mp hqC'))
        have hAbEntries : ∀ b_, above b_ ≠ none →
            ∃ q ∈ vertexFinset (c'.pts ∪ (entries.map Prod.snd).toFinset),
              (if q ∈ vertexFinset c'.pts then c'.handleOf q else u0.handleOf q) = b_ := by
          intro b_ hne
          obtain ⟨q, hqV, hqH⟩ := hAbOrig b_ hne
          have hqInE : q ∈ (entries.map Prod.snd).toFinset := by
            rw [hVpts, TNode.pts_fork]; exact hqV
          have hqV' : q ∈ vertexFinset (c'.pts ∪ (entries.map Prod.snd).toFinset) := by
            rw [← upperChain_toFinset, ← hEntriesV]; exact List.mem_toFinset.mpr (List.mem_toFinset.mp hqInE)
          have hqNotC' : q ∉ vertexFinset c'.pts := fun m => by
            have hqVE : q ∈ vertexFinset (entries.map Prod.snd).toFinset := by
              rw [← upperChain_toFinset, ← hEntriesChain]; exact List.mem_toFinset.mpr (List.mem_toFinset.mp hqInE)
            exact Finset.disjoint_left.mp hDisVerts m hqVE
          exact ⟨q, hqV', by simp only [hqNotC', ↓reduceIte]; exact hqH⟩
        have hDllE' : DLL (fun q n p_ => locEntryRow (u0.handleOf q) n p_ (oldLoc.locate q) uNode
            (decide (q ∈ vertexFinset x0.pts)) none (above (u0.handleOf q))) entryRows' none headU0 entries := hDll'
        obtain ⟨s3, newDir, phiM', wRec, wCre, locNew, ownM', th', baseRows', topU', leafU',
            hrunFin, hwRec, hwCre, hheap3, hdisT'B', hdisT'F, hdisB'F, hvu', hU', hsbU',
            htopU'Spec, hB'Keys, hB'Out, hB'KeepE, hmode3, hstk3, hnode3, hret3, hnil3, hdone3⟩ :=
          extractFinish_step M hvc' hC' hRepOld
            (by simp [leafNodeRow, mkRow]) (by simp [leafNodeRow, mkRow])
            (fun k hk => by fin_cases k <;> simp [leafNodeRow, mkRow] at hk ⊢)
            hDllX.keys_eq.1 hDllX.keys_eq.2 (hDllX.to_spine (fun _ _ _ => rfl)) hxNotOldX
            hEntriesV hEntriesChain hHndNd hDisAddrs hDisVerts hDllE' hsbC' hBaseE1 hAbEntries
            hDisCX' hDisMC' hDisMX0 hDisEC' hDisEX' hDisEM' huNotIn' rfl hdisT1B1 hdisT1F hdisB1F
            hheap2 hmode2 hnode2 hpend2 hnil2 hdone2
        let u' : TNode M := .fork c' xNew newDir locNew phiM' ownM'
        -- Peak bound for `extractFinish_step`
        have hs2Size : s2.size = 1 + entries.length + oldOwnM.keys.card + ch'.keys.card + (1 + xElems.length) +
            baseRows.keys.card + frame.keys.card := by
          change s2.heap.keys.card = _
          rw [hheap2, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisT1F, hdisB1F⟩), rows_union_card hdisT1B1,
            keys_insert_eq, Finset.card_insert_of_notMem (fun m => huNotIn' (Finmap.mem_keys.mp m)),
            rows_union_card (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisEX', hDisMX0⟩, hDisCX'⟩),
            rows_union_card (rows_disjoint_union_left.mpr ⟨hDisEC', hDisMC'⟩), rows_union_card hDisEM',
            hDll'.card_eq, hXCard, hB1Keys]
          omega
        have holdXLen : (cellsX.map Prod.fst).length = xElems.length := by
          rw [List.length_map]; simpa using congrArg List.length hMatchX
        have hFinPeak : max s2.size (M.C * (1 + (UpperChain c'.pts).length + entries.length) +
            (s2.size - oldOwnM.keys.card - (cellsX.map Prod.fst).length + entries.length)) ≤ P_cap := by
          obtain ⟨hSzC', _, _, hFinC'⟩ := hCap' c' ch' hcSub' hvc' hfitsC' hC'.card_eq
          have hsubEq : s2.size - oldOwnM.keys.card - (cellsX.map Prod.fst).length + entries.length =
              1 + entries.length + ch'.keys.card + 1 + entries.length + baseRows.keys.card + frame.keys.card := by
            rw [hs2Size, holdXLen]; omega
          rw [hsubEq]
          exact max_le (by omega) hFinC'
        -- Structural properties of `xNew` and `u'`
        have hxNewPts : xNew.pts = vertexFinset u0.pts := by
          rw [TNode.pts_leaf, List.map_map]; exact hVpts
        have hu'Chain : UpperChain u'.pts = UpperChain u0.pts := by
          rw [TNode.pts_fork, hxNewPts]
          exact upperChain_sandwich (S := u0.pts) (T := c'.pts ∪ vertexFinset u0.pts)
            subset_union_right
            (union_subset ((image_subset_image hcSub'.1).trans (by rw [TNode.pts_fork]; exact subset_union_left))
              (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)))
        have hu'Sub : u'.elems ⊆ u0.elems := by
          intro e he
          rcases mem_union.mp he with heC' | heX'
          · exact mem_union_left _ (hcSub'.1 heC')
          · obtain ⟨⟨a_, q_⟩, hmemE, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heX')
            have hqU : q_ ∈ UpperChain u0.pts := by rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem hmemE
            exact TNode.handleOf_mem (t := u0) (upperVertices_subset _ (mem_upperChain.mp hqU))
        have hx0SubXNew : x0.elems ⊆ xNew.elems := by
          intro e he
          have hpV : e.2 ∈ vertexFinset u0.pts := by rw [TNode.pts_fork]; exact hxSubV0 (mem_image_of_mem Prod.snd he)
          have hmemE : e.2 ∈ entries.map Prod.snd := by
            rw [hEntries]; exact mem_upperChain.mpr (mem_vertexFinset.mp (by rwa [TNode.pts_fork] at hpV))
          obtain ⟨⟨a_, q_⟩, haq, hqEq⟩ := List.mem_map.mp hmemE
          have hqE : q_ = e.2 := hqEq
          have hhnd : e.1 = u0.handleOf e.2 :=
            hvu0.visible_unique hpV (mem_union_right _ he) (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hpV)))
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a_, q_), haq, Prod.ext (hqE ▸ hhnd.symm) hqE⟩)
        have hu'Keep : ∀ e ∈ u0.elems, live e.1 = true → e ∈ u'.elems := by
          intro e he hl
          rcases mem_union.mp he with heC0 | heX0
          · rcases hKeep' e heC0 hl with heC' | ⟨a_, ha_, heq⟩
            · exact mem_union_left _ heC'
            · exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a_, e.2), ha_, Prod.ext heq.symm rfl⟩))
          · exact mem_union_right _ (hx0SubXNew heX0)
        have hu'Hnd : ∀ q ∈ vertexFinset u0.pts, u'.handleOf q = u0.handleOf q := by
          intro q hq
          have hqV' : q ∈ vertexFinset u'.pts := by
            rw [← upperChain_toFinset, hu'Chain, upperChain_toFinset]; exact hq
          have hqInE : q ∈ entries.map Prod.snd := by
            rw [hEntries]; exact mem_upperChain.mpr (mem_vertexFinset.mp (by rwa [TNode.pts_fork] at hq))
          obtain ⟨⟨a_, q_⟩, haq, hqEq⟩ := List.mem_map.mp hqInE
          have hmNew : (u0.handleOf q, q) ∈ u'.elems :=
            mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a_, q_), haq, Prod.ext (congrArg u0.handleOf hqEq) hqEq⟩))
          exact (hvu'.handleOf_eq hqV' hmNew).symm
        have hfitsU' : TNode.Fits (.branch true (.branch false fa fb) .leaf) true u' := by
          refine ⟨hfitsC', trivial, fun _ => ⟨hfitsC'.proper_eq.trans (hfitsC0.proper_eq.symm.trans hcProp0), rfl, ?_, fun _ => ?_⟩⟩
          · intro p hp
            rw [← TNode.pts_fork (dir := newDir) (loc := locNew) (phiM := phiM') (ownM := ownM'),
              ← upperChain_toFinset, hu'Chain, upperChain_toFinset]
            exact hxNewPts ▸ hp
          · have hcardU' : (vertexFinset (c'.pts ∪ xNew.pts)).card = (vertexFinset u0.pts).card := by
              rw [← chain_length, ← TNode.pts_fork (r := xNew) (dir := newDir) (loc := locNew) (phiM := phiM') (ownM := ownM'),
                hu'Chain, chain_length]
            rw [hcardU', hxNewPts]; omega
        have hcleanU' : TreeClean live u' := by
          refine ⟨hcleanC', trivial, ?_, ?_⟩
          · rw [Finset.disjoint_left]; intro q hqC' hqXL
            have hqX : q ∈ xNew.pts := image_subset_image (filter_subset ..) hqXL
            have hqVX : q ∈ vertexFinset (entries.map Prod.snd).toFinset := by
              rw [← upperChain_toFinset, ← hEntriesChain, hEntries, upperChain_toFinset, ← TNode.pts_fork, ← hxNewPts]
              exact hqX
            exact Finset.disjoint_left.mp hDisVerts hqC' hqVX
          · rw [Finset.disjoint_left]; intro q hqVX' hqCL
            have hqE : q ∈ entries.map Prod.snd := by
              have : q ∈ xNew.pts := upperVertices_subset _ (mem_vertexFinset.mp hqVX')
              rw [hxNewPts, ← upperChain_toFinset, TNode.pts_fork, ← hEntries] at this
              exact List.mem_toFinset.mp this
            by_cases hqX0 : q ∈ vertexFinset x0.pts
            · have hqCL0 : q ∈ c0.livePts live := image_subset_image
                (fun e he => mem_filter.mpr ⟨hcSub'.1 (mem_filter.mp he).1, (mem_filter.mp he).2⟩) hqCL
              exact Finset.disjoint_left.mp hclean0.2.2.2 hqX0 hqCL0
            · exact hOut' q hqE hqX0 (image_subset_image (filter_subset ..) hqCL)
        -- `BaseDelta u0 u' above baseRows baseRows'`
        have hdeltaU' : BaseDelta u0 u' above baseRows baseRows' := by
          refine ⟨hB'Keys.trans hB1Keys, ?_, ?_, ?_⟩
          · intro k hk
            have hkC0 : k ∉ c0.addrs := fun m => hk (by rw [TNode.addrs_fork]; exact mem_union_left _ m)
            have hkE : k ∉ entries.map (fun eq_ => u0.handleOf eq_.2) := by
              intro hm; obtain ⟨⟨a_, q_⟩, hmem, rfl⟩ := List.mem_map.mp hm
              have hqU : q_ ∈ UpperChain u0.pts := by rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem hmem
              exact hk (mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU))))
            exact (hB'Out k hkE).trans (hB1Out k hkC0)
          · intro k r0 rF hlk0 hlkF
            have hm1 : k ∈ baseRows1.keys := by rw [hB1Keys]; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk0)
            obtain ⟨r1, hlk1⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hm1))
            have h01 := hB1Keep k r0 r1 hlk0 hlk1
            by_cases hkE : k ∈ entries.map (fun eq_ => u0.handleOf eq_.2)
            · obtain ⟨⟨e_, q_⟩, hmem, rfl⟩ := List.mem_map.mp hkE
              have h1F := hB'KeepE e_ q_ hmem r1 rF hlk1 hlkF
              exact ⟨h1F.1.trans h01.1, h1F.2.1.trans h01.2.1, h1F.2.2.1.trans h01.2.2.1,
                h1F.2.2.2.1.trans h01.2.2.2.1, h1F.2.2.2.2.1.trans h01.2.2.2.2.1,
                h1F.2.2.2.2.2.1.trans h01.2.2.2.2.2.1, h1F.2.2.2.2.2.2.2.trans h01.2.2.2.2.2.2.1,
                fun _ => h1F.2.2.2.2.2.2.1.trans (h01.2.2.2.2.2.2.2 hkE)⟩
            · obtain rfl := Option.some.inj (hlkF.symm.trans ((hB'Out k hkE).trans hlk1))
              refine ⟨h01.1, h01.2.1, h01.2.2.1, h01.2.2.2.1, h01.2.2.2.2.1, h01.2.2.2.2.2.1, h01.2.2.2.2.2.2.1, fun hab => ?_⟩
              exfalso
              obtain ⟨q_, hqV, hqH⟩ := hAbOrig k hab
              obtain ⟨a_, ha_⟩ := hEntryAddr q_ (mem_upperChain.mpr (mem_vertexFinset.mp hqV))
              exact hkE (List.mem_map.mpr ⟨(a_, q_), ha_, hqH⟩)
          · intro k hkU0 hkNotU'
            have hkNotC' : k ∉ c'.addrs := fun m => hkNotU' (by rw [TNode.addrs_fork]; exact mem_union_left _ m)
            have hkNotXNew : k ∉ xNew.addrs := fun m => hkNotU' (by rw [TNode.addrs_fork]; exact mem_union_right _ m)
            have hkNotE : k ∉ entries.map (fun eq_ => u0.handleOf eq_.2) := by
              intro hm; obtain ⟨⟨a_, q_⟩, hmem, rfl⟩ := List.mem_map.mp hm
              exact hkNotXNew (mem_image.mpr ⟨(u0.handleOf q_, q_),
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a_, q_), hmem, rfl⟩), rfl⟩)
            have hkC0 : k ∈ c0.addrs := by
              have hkU0' : k ∈ c0.addrs ∪ x0.addrs := by rwa [TNode.addrs_fork] at hkU0
              rcases mem_union.mp hkU0' with hc | hx
              · exact hc
              · exact (hkNotXNew (image_subset_image hx0SubXNew hx)).elim
            obtain ⟨r1, hlk1, h6, h7, h8⟩ := hB1Rem k hkC0 hkNotC' hkNotE
            exact ⟨r1, (hB'Out k hkNotE).trans hlk1, h6, h7, h8⟩
        -- `topU'` preservation on `vertexFinset u0.pts`
        have htopKeepU' : ∀ q ∈ vertexFinset u0.pts, topU' (u'.handleOf q) =
            (match entries.find? (fun eq_ => u0.handleOf eq_.2 == u0.handleOf q) with
             | some eq_ => some eq_.1
             | none => if u0.handleOf q ∈ c0.addrs then topC0 (u0.handleOf q) else none) := by
          intro q hq
          rw [hu'Hnd q hq, htopU'Spec]
          have hfindEq : entries.find? (fun eq_ => u'.handleOf eq_.2 == u0.handleOf q) =
              entries.find? (fun eq_ => u0.handleOf eq_.2 == u0.handleOf q) := by
            apply List.find?_congr; intro x hx
            have hxV : x.2 ∈ vertexFinset u0.pts := by
              have : x.2 ∈ UpperChain u0.pts := by rw [TNode.pts_fork, ← hEntries]; exact List.mem_map_of_mem hx
              exact mem_vertexFinset.mpr (mem_upperChain.mp this)
            rw [hu'Hnd x.2 hxV]
          rw [hfindEq]
          obtain ⟨a_, ha_⟩ := hEntryAddr q (mem_upperChain.mpr (mem_vertexFinset.mp (by rwa [TNode.pts_fork] at hq)))
          have hsome : (entries.find? (fun eq_ => u0.handleOf eq_.2 == u0.handleOf q)).isSome :=
            List.find?_isSome.mpr ⟨(a_, q), ha_, by simp⟩
          obtain ⟨eq_, heq_⟩ := Option.isSome_iff_exists.mp hsome
          simp [heq_]
        -- Credit & work bound via `properFork_extract_credit_arith`
        let m := (entries.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset x0.pts))).length
        have hEntriesSplit : entries.length = m + xElems.length := by
          have hpart : ∀ (L : List (ℕ × Point)) (p : (ℕ × Point) → Bool),
              L.length = (L.filter (fun x => !p x)).length + (L.filter p).length := by
            intro L p; induction L with | nil => rfl | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega
          have h1 := hpart entries (fun eq_ => decide (eq_.2 ∈ vertexFinset x0.pts))
          have hkEq : (entries.filter (fun eq_ => decide (eq_.2 ∈ vertexFinset x0.pts))).length = xElems.length := by
            have hmf : ∀ L : List (ℕ × Point), (L.filter (fun eq_ => decide (eq_.2 ∈ vertexFinset x0.pts))).map Prod.snd =
                (L.map Prod.snd).filter (fun q => decide (q ∈ vertexFinset x0.pts)) := by
              intro L; induction L with
              | nil => rfl
              | cons a as ih => simp only [List.filter_cons, List.map_cons]; split_ifs <;> simp only [List.map_cons, ih]
            have hndF : ((entries.filter (fun eq_ => decide (eq_.2 ∈ vertexFinset x0.pts))).map Prod.snd).Nodup := by
              rw [hmf entries]; exact hndPts.filter _
            have hset : ((entries.filter (fun eq_ => decide (eq_.2 ∈ vertexFinset x0.pts))).map Prod.snd).toFinset = x0.pts := by
              ext q; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
              constructor
              · rintro ⟨⟨a_, q_⟩, ⟨_, hqX⟩, rfl⟩; exact hxVertsEq ▸ hqX
              · intro hqX
                have hqU : q ∈ UpperChain (c0.pts ∪ x0.pts) := mem_upperChain.mpr (mem_vertexFinset.mp (hxSubV0 hqX))
                obtain ⟨a_, ha_⟩ := hEntryAddr q hqU
                exact ⟨(a_, q), ⟨ha_, hxVertsEq.symm ▸ hqX⟩, rfl⟩
            have hc := List.toFinset_card_of_nodup hndF
            rw [hset, hxPtsCard, List.length_map] at hc
            exact hc.symm
          omega
        let P_mov : Finset Elem :=
          ((entries.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset x0.pts))).map (fun eq_ => (u0.handleOf eq_.2, eq_.2))).toFinset
        have hVeq : V_elems.toFinset = xElems.toFinset ∪ P_mov := by
          ext e; constructor
          · intro he
            obtain ⟨⟨a_, q_⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            by_cases hqX : q_ ∈ vertexFinset x0.pts
            · refine mem_union.mpr (.inl ?_)
              have hmX := TNode.handleOf_mem (t := x0) (upperVertices_subset _ (mem_vertexFinset.mp hqX))
              have hqV : q_ ∈ vertexFinset u0.pts := by rw [TNode.pts_fork]; exact hxSubV0 (upperVertices_subset _ (mem_vertexFinset.mp hqX))
              have hh := hvu0.visible_unique hqV (mem_union_right _ hmX) (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV)))
              exact List.mem_toFinset.mpr (List.mem_toFinset.mp (hh ▸ hmX))
            · exact mem_union.mpr (.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a_, q_),
                List.mem_filter.mpr ⟨hmem, by simp [hqX]⟩, rfl⟩)))
          · intro he
            rcases mem_union.mp he with heX | heP
            · exact hx0SubXNew heX
            · obtain ⟨⟨a_, q_⟩, hmf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heP)
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a_, q_), (List.mem_filter.mp hmf).1, rfl⟩)
        have hPcard : P_mov.card ≤ m := by
          calc P_mov.card ≤ ((entries.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset x0.pts))).map _).length := List.toFinset_card_le _
            _ = m := List.length_map ..
        have hOwnCard : oldOwnM.keys.card ≤ M.C * (1 + (UpperChain c0.pts).length + xElems.length) := by
          have h1 := M.live_space hRepOld
          change oldOwnM.keys.card ≤ M.C * (1 + (UpperChain c0.pts).length + (UpperChain x0.pts).length) at h1
          rwa [hxPtsLen] at h1
        have hTrig' : (UpperChain c0.pts).length + 3 * xElems.length < 2 * (m + xElems.length) := by
          rw [← hEntriesSplit, hEntriesLen, TNode.pts_fork]; exact hTrig
        have hLoop' : wLoop + treePhi M live c' + M.C * Rsum + 16 * unitWeight M * m ≤
            treePhi M live c0 + 25 * xElems.length := by
          have hsub : entries.length - m = xElems.length := by omega
          have hmEq : m = (entries.filter (fun eq_ => !decide (eq_.2 ∈ vertexFinset (TNode.leaf (M := M) xElems).pts))).length := rfl
          rw [← hsub, hmEq]; exact hphiLoop
        have hCre' : wCre + phiM' ≤ M.C * (1 + (UpperChain c'.pts).length + (m + xElems.length)) := by
          rwa [← hEntriesSplit]
        have hPhiFinal := properFork_extract_credit_arith M hvx0 hvu'.2.1 hvu0
          hu'Chain hu'Sub hu'Keep P_mov hVeq hPcard hTrig' hOwnCard hLoop' hC'len hwRec hCre'
        refine ⟨s3, u', th', baseRows', topU', leafU', headU0,
          40 + wLoop + (wRec + wCre + 7 * (cellsX.map Prod.fst).length + 45 * entries.length + 80),
          (((hrunChk.mono le_rfl hsSz).trans hrunLoop).trans (hrunFin.mono le_rfl hFinPeak)).mono le_rfl (by simp),
          by rw [holdXLen, hEntriesSplit]; exact hPhiFinal,
          hheap3, hdisT'B', hdisT'F, hdisB'F, hvu', hfitsU', hcleanU',
          hu'Sub, hu'Keep, hu'Chain, hu'Hnd, hU', hsbU', hdeltaU', htopKeepU',
          hmode3, hstk3.trans hstk2, hnode3,
          hret3.trans hret2, hnil3, hdone3⟩
    · -- Density satisfied branch: settle `Fits ... true u0` in 40 steps!
      have hmode1' : s1.reg (rMode M) = .scalar 1 := by simpa [hTrig] using hmode1
      have hNoExt : ¬ needsExtraction c0.pts x0.pts := by
        unfold needsExtraction
        rw [← chain_length, ← chain_length, hxPtsCard]; exact hTrig
      have hfits' : TNode.Fits (.branch true (.branch false fa fb) .leaf) true u0 :=
        TNode.Fits.settle hfits0 hNoExt
      refine ⟨s1, u0, _, baseRows, _, _, headU0, 40,
        hrunChk.mono le_rfl hsSz, by omega, hheap1.trans hheap, hdisTB, hdisTF, hdisBF,
        hvu0, hfits', hclean0, Subset.rfl, fun _ h _ => h, rfl, fun _ _ => rfl,
        TreeRep.fork true (.branch false fa fb) .leaf c0 x0 oldDir oldLoc oldPhi oldOwnM uNode cNode xNode
          above topC0 topX0 leafC0 leafX0 headC0 headX0 headU0 ch0 xRows entryRows entries
          hEntries hDll hEntryAddr hC0 hX0 hDisCX0 hDisMC0 hDisMX0 hDisEC0 hDisEX0 hDisEM0 huNotIn0 hAbOrig,
        hsbU0, BaseDelta.refl u0 above baseRows, fun _ _ => rfl,
        hmode1', hstk1, hnode1, hret1, hnil1, hdone1⟩

/-! ### Peak-Space Algebra and Inductive `delAt_generated` -/

private theorem generated_weight_pos {f : Form} {n : ℕ} (g : Generated f n) : 1 ≤ n := by
  induction g with
  | singleton => exact le_refl 1
  | join _ _ iha ihb => omega

private theorem upperChain_union_len_le {A B : Finset Point} :
    (UpperChain (A ∪ B)).length ≤ (UpperChain A).length + (UpperChain B).length := by
  rw [chain_length, chain_length, chain_length]
  have hsub : vertexFinset (A ∪ B) ⊆ vertexFinset A ∪ vertexFinset B := by
    intro q hq
    rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hq)) with ha | hb
    · exact mem_union_left _ (visible_in_child subset_union_left ha hq)
    · exact mem_union_right _ (visible_in_child subset_union_right hb hq)
  exact (card_le_card hsub).trans (card_union_le _ _)

private theorem newlyVisible_len_le {A B : Finset Point} :
    (newlyVisible A B).length ≤ (UpperChain B).length :=
  List.length_filter_le ..

private theorem card_live_bound {M : PhysMerger} {f : Form} {n : ℕ} {t : TNode M}
    (hg : Generated f n) (hv : t.Valid M) (hf : TNode.Fits f true t) :
    t.nodes + t.entries + t.mergerSpace ≤ 4 * pkC0 M * n + 7 * pkC1 M * t.elems.card ∧
    t.nodes + t.entries + t.mergerSpace ≤ ownPeak M n t := by
  have hcache := TNode.cache_space hv
  obtain ⟨hnodes, hent⟩ := TNode.generated_entries hg t hv hf
  have hvis := vertexFinset_card_le_elems t
  have h1 : t.nodes + t.entries + t.mergerSpace ≤ pkC0 M * t.nodes + pkC1 M * t.entries := by
    unfold pkC0 pkC1; nlinarith
  have hlive : t.nodes + t.entries + t.mergerSpace ≤ 4 * pkC0 M * n + 7 * pkC1 M * t.elems.card := by
    have hmulN := Nat.mul_le_mul_left (pkC0 M) (show t.nodes ≤ 4 * n by omega)
    have hmulE := Nat.mul_le_mul_left (pkC1 M) (show t.entries ≤ 7 * t.elems.card by omega)
    nlinarith
  refine ⟨hlive, ?_⟩
  have hle : t.nodes + t.entries + t.mergerSpace + pkAlpha M * (vertexFinset t.pts).card ≤
      pkK M * n + pkL M * t.elems.card := by
    have hK : 4 * pkC0 M ≤ pkK M := by unfold pkK; omega
    have hL : 7 * pkC1 M + pkAlpha M ≤ pkL M := by unfold pkL; omega
    nlinarith
  unfold ownPeak; omega

private theorem ord_card_bound {M : PhysMerger} {fa fb : Form} {na nb : ℕ}
    {a b : TNode M} {dir loc phiM ownM}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hv : (TNode.fork a b dir loc phiM ownM).Valid M)
    (hfA : TNode.Fits fa true a) (hfB : TNode.Fits fb true b) :
    (TNode.fork a b dir loc phiM ownM).nodes + (TNode.fork a b dir loc phiM ownM).entries +
      (TNode.fork a b dir loc phiM ownM).mergerSpace ≤
      4 * pkC0 M * (na + nb) + 7 * pkC1 M * (a.elems.card + b.elems.card) +
        (M.C + 1) * (1 + (vertexFinset a.pts).card + (vertexFinset b.pts).card) := by
  have ha := (card_live_bound ga hv.1 hfA).1
  have hb := (card_live_bound gb hv.2.1 hfB).1
  have hown : ownM.keys.card ≤ M.C * (1 + (UpperChain a.pts).length + (UpperChain b.pts).length) :=
    M.live_space hv.2.2.2.2
  have huv : (vertexFinset (a.pts ∪ b.pts)).card ≤ (vertexFinset a.pts).card + (vertexFinset b.pts).card := by
    simpa only [chain_length] using upperChain_union_len_le (A := a.pts) (B := b.pts)
  rw [chain_length, chain_length] at hown
  simp only [TNode.nodes, TNode.entries, TNode.mergerSpace]
  have hmul1 : 4 * pkC0 M * (na + nb) = 4 * pkC0 M * na + 4 * pkC0 M * nb := by ring
  have hmul2 : 7 * pkC1 M * (a.elems.card + b.elems.card) = 7 * pkC1 M * a.elems.card + 7 * pkC1 M * b.elems.card := by ring
  have hmul3 : (M.C + 1) * (1 + (vertexFinset a.pts).card + (vertexFinset b.pts).card) =
      M.C * (1 + (vertexFinset a.pts).card + (vertexFinset b.pts).card) +
      (1 + (vertexFinset a.pts).card + (vertexFinset b.pts).card) := by ring
  omega

private theorem proper_peak_step (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {a0 b0 l r : TNode M} {xElems : List Elem} {dirC locC phiC ownC dirU locU phiU ownU}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvu0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).Valid M)
    (hfits0 : TNode.Fits (.branch true (.branch false fa fb) .leaf) true
      (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU))
    (hl : l.elems ⊆ a0.elems) (hr : r.elems ⊆ b0.elems) :
    let u0 : TNode M := .fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU
    let S := (vertexFinset l.pts).card + (vertexFinset r.pts).card + xElems.length +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)
    ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S) ≤
      ownPeak M (na + nb) u0 ∧
    ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S) ≤
      ownPeak M (na + nb) u0 := by
  intro u0 S
  have hdisCX : Disjoint (TNode.fork a0 b0 dirC locC phiC ownC).elems (TNode.leaf (M := M) xElems).elems :=
    TNode.Valid.disjoint_elems hvu0.2.2.1
  have hdisAB : Disjoint a0.elems b0.elems := TNode.Valid.disjoint_elems hvu0.1.2.2.1
  have hxCard : (TNode.leaf (M := M) xElems).elems.card = xElems.length :=
    List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hvu0.2.1.2)
  have hxPts : (TNode.leaf (M := M) xElems).pts.card = xElems.length := by
    have hnd : (xElems.map Prod.snd).Nodup := hvu0.2.1.1 ▸ upperChain_nodup' _
    rw [TNode.pts_leaf, List.toFinset_card_of_nodup hnd, List.length_map]
  have huElems : u0.elems.card = a0.elems.card + b0.elems.card + xElems.length := by
    change ((TNode.fork a0 b0 dirC locC phiC ownC).elems ∪ (TNode.leaf (M := M) xElems).elems).card = _
    rw [Finset.card_union_of_disjoint hdisCX]
    change (a0.elems ∪ b0.elems).card + (TNode.leaf (M := M) xElems).elems.card = _
    rw [Finset.card_union_of_disjoint hdisAB, hxCard]
  have hdens : 2 * (vertexFinset u0.pts).card ≤
      (vertexFinset a0.pts).card + (vertexFinset b0.pts).card + 3 * xElems.length := by
    have hd := (hfits0.2.2 rfl).2.2.2 rfl
    have hcu : (vertexFinset (a0.pts ∪ b0.pts)).card ≤ (vertexFinset a0.pts).card + (vertexFinset b0.pts).card := by
      simpa only [chain_length] using upperChain_union_len_le (A := a0.pts) (B := b0.pts)
    rw [TNode.pts_fork, hxPts] at hd
    rw [TNode.pts_fork, TNode.pts_fork]
    omega
  have hsubA := card_le_card hl
  have hsubB := card_le_card hr
  have hva' := vertexFinset_card_le_elems l
  have hvb' := vertexFinset_card_le_elems r
  have hshA := TNode.visible_shrink_bound hl
  have hshB := TNode.visible_shrink_bound hr
  have hα : 2 * pkBeta M ≤ pkAlpha M := by unfold pkAlpha; omega
  have hL : 2 * pkAlpha M + 7 * pkC1 M + pkC3 M ≤ pkL M := by unfold pkL; omega
  have hK : 4 * pkC0 M + pkC3 M ≤ pkK M := by unfold pkK; omega
  have hna : 1 ≤ na := generated_weight_pos ga
  have hnb : 1 ≤ nb := generated_weight_pos gb
  have hLside := peak_fork_step_both (K := pkK M) (L := pkL M) (α := pkAlpha M) (β := pkBeta M)
    (c0 := pkC0 M) (c1 := pkC1 M) (c3 := pkC3 M) (na := na) (nb := nb)
    hsubA hsubB hva' hvb' hdens hshA hshB hα hL hK hnb
  have hRside := peak_fork_step_both (K := pkK M) (L := pkL M) (α := pkAlpha M) (β := pkBeta M)
    (c0 := pkC0 M) (c1 := pkC1 M) (c3 := pkC3 M) (na := nb) (nb := na)
    hsubB hsubA hvb' hva'
    (show 2 * (vertexFinset u0.pts).card ≤ (vertexFinset b0.pts).card + (vertexFinset a0.pts).card + 3 * xElems.length by omega)
    hshB hshA hα hL hK hna
  have hScomm : (vertexFinset r.pts).card + (vertexFinset l.pts).card + xElems.length +
      (b0.elems.card - r.elems.card) + (a0.elems.card - l.elems.card) = S := by dsimp [S]; omega
  rw [hScomm] at hRside
  have hcomm1 : pkK M * (nb + na) = pkK M * (na + nb) := by ring
  have hcomm2 : pkL M * (b0.elems.card + a0.elems.card + xElems.length) =
      pkL M * (a0.elems.card + b0.elems.card + xElems.length) := by ring
  rw [hcomm1, hcomm2] at hRside
  constructor <;> (unfold ownPeak; rw [huElems]; dsimp only [S] at hRside ⊢; omega)

private def properOrdCap (M : PhysMerger) (na nb : ℕ) (a0 b0 : TNode M)
    (xLen nF0 u0Peak : ℕ) : TNode M → ℕ → ℕ → ℕ
  | .fork a b _ _ _ _, nB, nF =>
      if a.elems ⊆ a0.elems ∧ b.elems ⊆ b0.elems ∧
         nF ≤ nF0 + (M.C + 5) + (M.C + 4) * ((vertexFinset a.pts).card + (vertexFinset b.pts).card +
           xLen + (a0.elems.card - a.elems.card) + (b0.elems.card - b.elems.card))
      then u0Peak + nB + nF0
      else pkK M * (na + nb) + (pkL M + 7 * pkC1 M + 4 * M.C + 30) * (a.elems.card + b.elems.card + 1) + nB + nF
  | _, _, _ => 0

private theorem shrink_S_mono {M : PhysMerger} {a0 b0 a b l r : TNode M} {xLen : ℕ}
    (hla : l.elems ⊆ a.elems) (ha0 : a.elems ⊆ a0.elems)
    (hrb : r.elems ⊆ b.elems) (hb0 : b.elems ⊆ b0.elems) :
    (vertexFinset a.pts).card + (vertexFinset b.pts).card + xLen +
      (a0.elems.card - a.elems.card) + (b0.elems.card - b.elems.card) ≤
    (vertexFinset l.pts).card + (vertexFinset r.pts).card + xLen +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card) := by
  have h1 := TNode.visible_shrink_bound hla
  have h2 := TNode.visible_shrink_bound hrb
  have h3 := card_le_card hla; have h4 := card_le_card ha0
  have h5 := card_le_card hrb; have h6 := card_le_card hb0
  omega

private theorem ord_card_le_own (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {l r : TNode M} {dir loc phiM ownM}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvc : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfl : TNode.Fits fa true l) (hfr : TNode.Fits fb true r) :
    (TNode.fork l r dir loc phiM ownM).nodes + (TNode.fork l r dir loc phiM ownM).entries +
      (TNode.fork l r dir loc phiM ownM).mergerSpace ≤
      ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) +
        (M.C + 1) * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card) := by
  have hchBd := ord_card_bound ga gb hvc hfl hfr
  have hK : 4 * pkC0 M ≤ pkK M := by unfold pkK; omega
  have hL : 7 * pkC1 M + pkAlpha M ≤ pkL M := by unfold pkL; omega
  have hvis := vertexFinset_card_le_elems l
  have hmulN := Nat.mul_le_mul_right na hK
  have hmulE := Nat.mul_le_mul_right l.elems.card hL
  have hmulV := Nat.mul_le_mul_left (pkAlpha M) hvis
  have h1 : 4 * pkC0 M * na + 7 * pkC1 M * l.elems.card ≤ ownPeak M na l := by
    unfold ownPeak; have : (7 * pkC1 M + pkAlpha M) * l.elems.card = 7 * pkC1 M * l.elems.card + pkAlpha M * l.elems.card := by ring
    omega
  have hm1 : 4 * pkC0 M * (na + nb) = 4 * pkC0 M * na + 4 * pkC0 M * nb := by ring
  have hm2 : 7 * pkC1 M * (l.elems.card + r.elems.card) = 7 * pkC1 M * l.elems.card + 7 * pkC1 M * r.elems.card := by ring
  omega

private theorem lin_le_pkC3_pkBeta (M : PhysMerger) {cA cB S : ℕ}
    (hA : cA ≤ 6 * M.C + 30) (hB : cB ≤ 6 * M.C + 20) :
    cA + cB * S ≤ pkC3 M + pkBeta M * S := by
  unfold pkC3 pkBeta
  have := Nat.mul_le_mul_right S hB
  omega

private theorem proper_ord_cap (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {a0 b0 : TNode M} {xElems : List Elem} {dirC phiC dirU phiU nF0 : ℕ}
    {locC locU : LocatorTable} {ownC ownU : Rows 10}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvu0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).Valid M)
    (hfits0 : TNode.Fits (.branch true (.branch false fa fb) .leaf) true
      (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU)) :
    let u0 : TNode M := .fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU
    let capC := properOrdCap M na nb a0 b0 xElems.length nF0 (ownPeak M (na + nb) u0)
    ∀ (l r : TNode M) (dir loc phiM ownM nB nF),
      (TNode.fork l r dir loc phiM ownM).Valid M →
      TNode.Fits fa true l → TNode.Fits fb true r →
      ForkRawCap M fa fb (fun t nB nF => ownPeak M na t + nB + nF)
        (fun t nB nF => ownPeak M nb t + nB + nF) l r nB nF (capC (.fork l r dir loc phiM ownM) nB nF) := by
  intro u0 capC a b dir loc phiM ownM nB nF _ _ _ l r lh rh ownMCard ex hlAf hrBf hvl hvr hfl hfr hlh hrh hown hex
  have hlA : l.elems ⊆ a.elems := hlAf.elems_subset
  have hrB : r.elems ⊆ b.elems := hrBf.elems_subset
  have hbl := card_live_bound ga hvl hfl
  have hbr := card_live_bound gb hvr hfr
  have hvT : (UpperChain (l.pts ∪ r.pts)).length ≤ (vertexFinset l.pts).card + (vertexFinset r.pts).card := by
    simpa only [chain_length] using upperChain_union_len_le (A := l.pts) (B := r.pts)
  have hown' : ownMCard ≤ M.C + M.C * ((vertexFinset l.pts).card + (vertexFinset r.pts).card) := by
    rw [chain_length, chain_length] at hown
    have h1 : M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card) =
        M.C + M.C * ((vertexFinset l.pts).card + (vertexFinset r.pts).card) := by ring
    omega
  by_cases hcond : a.elems ⊆ a0.elems ∧ b.elems ⊆ b0.elems ∧
      nF ≤ nF0 + (M.C + 5) + (M.C + 4) * ((vertexFinset a.pts).card + (vertexFinset b.pts).card +
        xElems.length + (a0.elems.card - a.elems.card) + (b0.elems.card - b.elems.card))
  · simp only [capC, properOrdCap, hcond, and_self, ↓reduceIte]
    have hl0 : l.elems ⊆ a0.elems := hlA.trans hcond.1
    have hr0 : r.elems ⊆ b0.elems := hrB.trans hcond.2.1
    have hSm := shrink_S_mono (xLen := xElems.length) hlA hcond.1 hrB hcond.2.1
    set S := (vertexFinset l.pts).card + (vertexFinset r.pts).card + xElems.length +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)
    change _ ≤ S at hSm
    have hnF : nF ≤ nF0 + (M.C + 5) + (M.C + 4) * S := by
      have := Nat.mul_le_mul_left (M.C + 4) hSm; omega
    have hP : ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S) ≤
        ownPeak M (na + nb) u0 ∧
        ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S) ≤
        ownPeak M (na + nb) u0 := proper_peak_step M ga gb hvu0 hfits0 hl0 hr0
    have hlvS : (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ S := by omega
    have h1 : 2 + (UpperChain (l.pts ∪ r.pts)).length + ownMCard + ex + nF ≤
        nF0 + (pkC3 M + pkBeta M * S) := by
      have hm1 := Nat.mul_le_mul_left M.C hlvS
      have hmul : (2 * M.C + 6) * S = M.C * S + (M.C + 4) * S + 2 * S := by ring
      have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 7) (cB := 2 * M.C + 6) (S := S) (by omega) (by omega)
      omega
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro l' ownM' lh' hll'f hvl' hfl' hlh' hown'M
      have hll' := hll'f.elems_subset
      have hbl' := card_live_bound ga hvl' hfl'
      have hSm' := shrink_S_mono (xLen := xElems.length) hll' hl0 Subset.rfl hr0
      have hLlen : (newlyVisible l.pts l'.pts).length ≤ (vertexFinset l'.pts).card := by
        simpa only [chain_length] using newlyVisible_len_le (A := l.pts) (B := l'.pts)
      have hRlen : (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length ≤
          (vertexFinset l'.pts).card + (vertexFinset r.pts).card :=
        newlyVisible_len_le.trans (by simpa only [chain_length] using upperChain_union_len_le (A := l'.pts) (B := r.pts))
      rw [chain_length, chain_length] at hown'M
      set S' := (vertexFinset l'.pts).card + (vertexFinset r.pts).card + xElems.length +
        (a0.elems.card - l'.elems.card) + (b0.elems.card - r.elems.card)
      change S ≤ S' at hSm'
      have hP' : ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S') ≤
          ownPeak M (na + nb) u0 ∧
          ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l'.elems.card) + (pkC3 M + pkBeta M * S') ≤
          ownPeak M (na + nb) u0 := proper_peak_step M ga gb hvu0 hfits0 (hll'.trans hl0) hr0
      have hlvS' : (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ S' := by omega
      have hlv'S' : (vertexFinset l'.pts).card + (vertexFinset r.pts).card ≤ S' := by omega
      have hnF' : nF ≤ nF0 + (M.C + 5) + (M.C + 4) * S' := by
        have := Nat.mul_le_mul_left (M.C + 4) hSm'; omega
      have hown'M2 : ownM'.keys.card ≤ M.C + M.C * S' := by
        have hle := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset l'.pts).card + (vertexFinset r.pts).card ≤ 1 + S' by omega)
        have hmul1 : M.C * (1 + S') = M.C + M.C * S' := by ring
        omega
      have hown0S' : ownMCard ≤ M.C + M.C * S' := by have := Nat.mul_le_mul_left M.C hlvS'; omega
      have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 7) (cB := 3 * M.C + 9) (S := S') (by omega) (by omega)
      have hmul : (3 * M.C + 9) * S' = M.C * S' + M.C * S' + (M.C + 4) * S' + 5 * S' := by ring
      refine max_le (by omega) (max_le ?_ (by omega))
      rw [chain_length, chain_length]
      have hmc : M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible l.pts l'.pts).length) ≤
          M.C + M.C * S' + M.C * S' := by
        have hsum : 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible l.pts l'.pts).length ≤ 1 + S' + S' := by omega
        have := Nat.mul_le_mul_left M.C hsum
        have : M.C * (1 + S' + S') = M.C + M.C * S' + M.C * S' := by ring
        omega
      omega
    · intro r' ownM' rh' hrr'f hvr' hfr' hrh' hown'M
      have hrr' := hrr'f.elems_subset
      have hbr' := card_live_bound gb hvr' hfr'
      have hSm' := shrink_S_mono (xLen := xElems.length) Subset.rfl hl0 hrr' hr0
      have hLlen : (newlyVisible r.pts r'.pts).length ≤ (vertexFinset r'.pts).card := by
        simpa only [chain_length] using newlyVisible_len_le (A := r.pts) (B := r'.pts)
      have hRlen : (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length ≤
          (vertexFinset l.pts).card + (vertexFinset r'.pts).card :=
        newlyVisible_len_le.trans (by simpa only [chain_length] using upperChain_union_len_le (A := l.pts) (B := r'.pts))
      rw [chain_length, chain_length] at hown'M
      set S' := (vertexFinset l.pts).card + (vertexFinset r'.pts).card + xElems.length +
        (a0.elems.card - l.elems.card) + (b0.elems.card - r'.elems.card)
      change S ≤ S' at hSm'
      have hP' : ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) + (pkC3 M + pkBeta M * S') ≤
          ownPeak M (na + nb) u0 ∧
          ownPeak M nb r' + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S') ≤
          ownPeak M (na + nb) u0 := proper_peak_step M ga gb hvu0 hfits0 hl0 (hrr'.trans hr0)
      have hlvS' : (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ S' := by omega
      have hlv'S' : (vertexFinset l.pts).card + (vertexFinset r'.pts).card ≤ S' := by omega
      have hnF' : nF ≤ nF0 + (M.C + 5) + (M.C + 4) * S' := by
        have := Nat.mul_le_mul_left (M.C + 4) hSm'; omega
      have hown'M2 : ownM'.keys.card ≤ M.C + M.C * S' := by
        have hle := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset l.pts).card + (vertexFinset r'.pts).card ≤ 1 + S' by omega)
        have hmul1 : M.C * (1 + S') = M.C + M.C * S' := by ring
        omega
      have hown0S' : ownMCard ≤ M.C + M.C * S' := by have := Nat.mul_le_mul_left M.C hlvS'; omega
      have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 7) (cB := 3 * M.C + 9) (S := S') (by omega) (by omega)
      have hmul : (3 * M.C + 9) * S' = M.C * S' + M.C * S' + (M.C + 4) * S' + 5 * S' := by ring
      refine max_le (by omega) (max_le ?_ (by omega))
      rw [chain_length, chain_length]
      have hmc : M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible r.pts r'.pts).length) ≤
          M.C + M.C * S' + M.C * S' := by
        have hsum : 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible r.pts r'.pts).length ≤ 1 + S' + S' := by omega
        have := Nat.mul_le_mul_left M.C hsum
        have : M.C * (1 + S' + S') = M.C + M.C * S' + M.C * S' := by ring
        omega
      omega
  · -- Fallback branch (unused inside `u0`): coarse linear bound without `nlinarith`
    simp only [capC, properOrdCap, hcond, ↓reduceIte]
    have hel := card_le_card hlA; have her := card_le_card hrB
    have hvlE := vertexFinset_card_le_elems l; have hvrE := vertexFinset_card_le_elems r
    set E := a.elems.card + b.elems.card + 1
    have hK : 4 * pkC0 M ≤ pkK M := by unfold pkK; omega
    have hkn1 : pkK M * na + 4 * pkC0 M * nb ≤ pkK M * (na + nb) := by
      have h1 := Nat.mul_le_mul_right nb hK
      have h2 : pkK M * (na + nb) = pkK M * na + pkK M * nb := by ring
      omega
    have hkn2 : pkK M * nb + 4 * pkC0 M * na ≤ pkK M * (na + nb) := by
      have h1 := Nat.mul_le_mul_right na hK
      have h2 : pkK M * (na + nb) = pkK M * na + pkK M * nb := by ring
      omega
    have hpkL : ownPeak M na l ≤ pkK M * na + pkL M * a.elems.card := by
      unfold ownPeak; have := Nat.mul_le_mul_left (pkL M) hel; omega
    have hpkR : ownPeak M nb r ≤ pkK M * nb + pkL M * b.elems.card := by
      unfold ownPeak; have := Nat.mul_le_mul_left (pkL M) her; omega
    have h7L : 7 * pkC1 M * l.elems.card ≤ 7 * pkC1 M * a.elems.card := Nat.mul_le_mul_left _ hel
    have h7R : 7 * pkC1 M * r.elems.card ≤ 7 * pkC1 M * b.elems.card := Nat.mul_le_mul_left _ her
    have hownE : ownMCard ≤ M.C * E := by
      have hle := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ E by omega)
      have hm : M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card) =
          M.C + M.C * ((vertexFinset l.pts).card + (vertexFinset r.pts).card) := by ring
      omega
    have hExp : (pkL M + 7 * pkC1 M + 4 * M.C + 30) * E =
        pkL M * E + 7 * pkC1 M * E + 4 * M.C * E + 30 * E := by ring
    have hpkLE : pkL M * a.elems.card ≤ pkL M * E := Nat.mul_le_mul_left _ (by omega)
    have hpkRE : pkL M * b.elems.card ≤ pkL M * E := Nat.mul_le_mul_left _ (by omega)
    have h7LE : 7 * pkC1 M * a.elems.card ≤ 7 * pkC1 M * E := Nat.mul_le_mul_left _ (by omega)
    have h7RE : 7 * pkC1 M * b.elems.card ≤ 7 * pkC1 M * E := Nat.mul_le_mul_left _ (by omega)
    have h4m : 4 * M.C * E = M.C * E + M.C * E + M.C * E + M.C * E := by ring
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro l' ownM' lh' hll'f hvl' hfl' hlh' hown'M
      have hbl' := card_live_bound ga hvl' hfl'
      have hel' := (card_le_card hll'f.elems_subset).trans hel
      have hvl'E := vertexFinset_card_le_elems l'
      have hpkL' : ownPeak M na l' ≤ pkK M * na + pkL M * a.elems.card := by
        unfold ownPeak; have := Nat.mul_le_mul_left (pkL M) hel'; omega
      have hLlen : (newlyVisible l.pts l'.pts).length ≤ (vertexFinset l'.pts).card := by
        simpa only [chain_length] using newlyVisible_len_le (A := l.pts) (B := l'.pts)
      have hRlen : (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length ≤
          (vertexFinset l'.pts).card + (vertexFinset r.pts).card :=
        newlyVisible_len_le.trans (by simpa only [chain_length] using upperChain_union_len_le (A := l'.pts) (B := r.pts))
      rw [chain_length, chain_length] at hown'M
      have hown'E : ownM'.keys.card ≤ M.C * E := by
        have := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset l'.pts).card + (vertexFinset r.pts).card ≤ E by omega); omega
      refine max_le (by omega) (max_le ?_ (by omega))
      rw [chain_length, chain_length]
      have hmc : M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible l.pts l'.pts).length) ≤
          M.C * E + M.C * E := by
        have h1 := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible l.pts l'.pts).length ≤ E + E by omega)
        have h2 : M.C * (E + E) = M.C * E + M.C * E := by ring
        omega
      omega
    · intro r' ownM' rh' hrr'f hvr' hfr' hrh' hown'M
      have hbr' := card_live_bound gb hvr' hfr'
      have her' := (card_le_card hrr'f.elems_subset).trans her
      have hvr'E := vertexFinset_card_le_elems r'
      have hpkR' : ownPeak M nb r' ≤ pkK M * nb + pkL M * b.elems.card := by
        unfold ownPeak; have := Nat.mul_le_mul_left (pkL M) her'; omega
      have hLlen : (newlyVisible r.pts r'.pts).length ≤ (vertexFinset r'.pts).card := by
        simpa only [chain_length] using newlyVisible_len_le (A := r.pts) (B := r'.pts)
      have hRlen : (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length ≤
          (vertexFinset l.pts).card + (vertexFinset r'.pts).card :=
        newlyVisible_len_le.trans (by simpa only [chain_length] using upperChain_union_len_le (A := l.pts) (B := r'.pts))
      rw [chain_length, chain_length] at hown'M
      have hown'E : ownM'.keys.card ≤ M.C * E := by
        have := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset l.pts).card + (vertexFinset r'.pts).card ≤ E by omega); omega
      refine max_le (by omega) (max_le ?_ (by omega))
      rw [chain_length, chain_length]
      have hmc : M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible r.pts r'.pts).length) ≤
          M.C * E + M.C * E := by
        have h1 := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible r.pts r'.pts).length ≤ E + E by omega)
        have h2 : M.C * (E + E) = M.C * E + M.C * E := by ring
        omega
      omega

private theorem proper_fork_cap (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {a0 b0 : TNode M} {xElems : List Elem} {dirC phiC dirU phiU nB0 nF0 : ℕ}
    {locC locU : LocatorTable} {ownC ownU : Rows 10}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvu0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).Valid M)
    (hfits0 : TNode.Fits (.branch true (.branch false fa fb) .leaf) true
      (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU)) :
    let c0 : TNode M := .fork a0 b0 dirC locC phiC ownC
    let x0 : TNode M := .leaf xElems
    let u0 : TNode M := .fork c0 x0 dirU locU phiU ownU
    let capC := properOrdCap M na nb a0 b0 xElems.length nF0 (ownPeak M (na + nb) u0)
    ForkRawCap M (.branch false fa fb) .leaf capC (fun x nB nF => x.nodes + x.entries + x.mergerSpace + nB + nF)
      c0 x0 nB0 nF0 (ownPeak M (na + nb) u0 + nB0 + nF0) := by
  intro c0 x0 u0 capC c x ch xh ownMCard ex hcSub hxSub hvc hvx hfc hfx hch hxh hown hex
  cases c with
  | leaf _ => exact False.elim hfc
  | fork l r dirC' locC' phiC' ownC' =>
    cases x with
    | fork _ _ _ _ _ _ => exact False.elim hfx
    | leaf xs =>
      have hl0 : l.elems ⊆ a0.elems := hcSub.2.1
      have hr0 : r.elems ⊆ b0.elems := hcSub.2.2
      have hxLenLe : xs.length ≤ xElems.length := by
        have hnd1 : xs.Nodup := List.Nodup.of_map Prod.fst hvx.2
        have hnd0 : xElems.Nodup := List.Nodup.of_map Prod.fst hvu0.2.1.2
        have h1 := card_le_card hxSub
        rw [TNode.elems, TNode.elems, List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd0] at h1
        exact h1
      have hxhVal : xh.keys.card = 1 + xs.length := by
        rw [hxh]; simp only [TNode.nodes, TNode.entries, TNode.mergerSpace, add_zero]
      have hxChain : (UpperChain (TNode.leaf (M := M) xs).pts).length = xs.length := by
        rw [TNode.pts_leaf, ← hvx.1, List.length_map]
      have hvcLen : (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length ≤
          (vertexFinset l.pts).card + (vertexFinset r.pts).card := by
        rw [TNode.pts_fork]; simpa only [chain_length] using upperChain_union_len_le (A := l.pts) (B := r.pts)
      have hvT : (UpperChain ((TNode.fork l r dirC' locC' phiC' ownC').pts ∪ (TNode.leaf (M := M) xs).pts)).length ≤
          (vertexFinset l.pts).card + (vertexFinset r.pts).card + xs.length := by
        have h1 := upperChain_union_len_le (A := (TNode.fork l r dirC' locC' phiC' ownC').pts) (B := (TNode.leaf (M := M) xs).pts)
        omega
      set S := (vertexFinset l.pts).card + (vertexFinset r.pts).card + xElems.length +
        (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)
      have hchToOwn : ch.keys.card ≤ ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) +
          (M.C + 1) + (M.C + 1) * S := by
        have h1 := ord_card_le_own M ga gb hvc hfc.1 hfc.2.1
        have h2 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ 1 + S by omega)
        have hm : (M.C + 1) * (1 + S) = (M.C + 1) + (M.C + 1) * S := by ring
        omega
      have hownS : ownMCard ≤ M.C + M.C * S := by
        have h1 := Nat.mul_le_mul_left M.C (show 1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
            (UpperChain (TNode.leaf (M := M) xs).pts).length ≤ 1 + S by omega)
        have hm : M.C * (1 + S) = M.C + M.C * S := by ring
        omega
      have hP : ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S) ≤
          ownPeak M (na + nb) u0 ∧
          ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S) ≤
          ownPeak M (na + nb) u0 := proper_peak_step M ga gb hvu0 hfits0 hl0 hr0
      have hlin1 := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 2 * M.C + 5) (S := S) (by omega) (by omega)
      have hm1 : (2 * M.C + 5) * S = M.C * S + (M.C + 1) * S + 4 * S := by ring
      refine ⟨by omega, ?_, by simp only [TNode.nodes, TNode.entries, TNode.mergerSpace, add_zero]; omega, ?_, ?_⟩
      · have hcondC : l.elems ⊆ a0.elems ∧ r.elems ⊆ b0.elems ∧
            (1 + (UpperChain ((TNode.fork l r dirC' locC' phiC' ownC').pts ∪ (TNode.leaf (M := M) xs).pts)).length +
              ownMCard + xh.keys.card) + ex + nF0 + 1 ≤
            nF0 + (M.C + 5) + (M.C + 4) * ((vertexFinset l.pts).card + (vertexFinset r.pts).card + xElems.length +
              (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)) := by
          refine ⟨hl0, hr0, ?_⟩
          change _ ≤ nF0 + (M.C + 5) + (M.C + 4) * S
          have : (M.C + 4) * S = M.C * S + 4 * S := by ring
          omega
        dsimp only [capC, properOrdCap]; simp only [eq_true hcondC, ↓reduceIte]; exact le_rfl
      · intro c' ownM' ch' hc'Sub hvc' hfc' hch' hown'M
        cases c' with
        | leaf _ => exact False.elim hfc'
        | fork l' r' dirC'' locC'' phiC'' ownC'' =>
          have hll' := hc'Sub.2.1; have hrr' := hc'Sub.2.2
          have hl'0 := hll'.trans hl0; have hr'0 := hrr'.trans hr0
          have hSm' := shrink_S_mono (xLen := xElems.length) hll' hl0 hrr' hr0
          set S' := (vertexFinset l'.pts).card + (vertexFinset r'.pts).card + xElems.length +
            (a0.elems.card - l'.elems.card) + (b0.elems.card - r'.elems.card)
          change S ≤ S' at hSm'
          have hP' : ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) + (pkC3 M + pkBeta M * S') ≤
              ownPeak M (na + nb) u0 ∧
              ownPeak M nb r' + (4 * pkC0 M * na + 7 * pkC1 M * l'.elems.card) + (pkC3 M + pkBeta M * S') ≤
              ownPeak M (na + nb) u0 := proper_peak_step M ga gb hvu0 hfits0 hl'0 hr'0
          have hch'ToOwn : ch'.keys.card ≤ ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) +
              (M.C + 1) + (M.C + 1) * S' := by
            have h1 := ord_card_le_own M ga gb hvc' hfc'.1 hfc'.2.1
            have h2 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset l'.pts).card + (vertexFinset r'.pts).card ≤ 1 + S' by omega)
            have hm : (M.C + 1) * (1 + S') = (M.C + 1) + (M.C + 1) * S' := by ring
            omega
          have hvc'Len : (UpperChain (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length ≤
              (vertexFinset l'.pts).card + (vertexFinset r'.pts).card := by
            rw [TNode.pts_fork]; simpa only [chain_length] using upperChain_union_len_le (A := l'.pts) (B := r'.pts)
          have hLlen : (newlyVisible (TNode.fork l r dirC' locC' phiC' ownC').pts
              (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length ≤ S' :=
            (newlyVisible_len_le.trans hvc'Len).trans (by omega)
          have hRlen : (newlyVisible ((TNode.fork l r dirC' locC' phiC' ownC').pts ∪ (TNode.leaf (M := M) xs).pts)
              ((TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts ∪ (TNode.leaf (M := M) xs).pts)).length ≤ S' := by
            have h1 := upperChain_union_len_le (A := (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts) (B := (TNode.leaf (M := M) xs).pts)
            exact newlyVisible_len_le.trans (by omega)
          have hown'M2 : ownM'.keys.card ≤ M.C + M.C * S' := by
            have h1 := Nat.mul_le_mul_left M.C (show 1 + (UpperChain (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length +
                (UpperChain (TNode.leaf (M := M) xs).pts).length ≤ 1 + S' by omega)
            have hm : M.C * (1 + S') = M.C + M.C * S' := by ring
            omega
          have hownS' : ownMCard ≤ M.C + M.C * S' := by have := Nat.mul_le_mul_left M.C hSm'; omega
          have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 3 * M.C + 8) (S := S') (by omega) (by omega)
          have hm : (3 * M.C + 8) * S' = M.C * S' + M.C * S' + (M.C + 1) * S' + 7 * S' := by ring
          refine max_le (by omega) (max_le ?_ (by omega))
          have hmc : M.C * (1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
              (UpperChain (TNode.leaf (M := M) xs).pts).length +
              (newlyVisible (TNode.fork l r dirC' locC' phiC' ownC').pts (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length) ≤
              M.C + M.C * S' + M.C * S' := by
            have hsum : 1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
                (UpperChain (TNode.leaf (M := M) xs).pts).length +
                (newlyVisible (TNode.fork l r dirC' locC' phiC' ownC').pts (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length ≤ 1 + S' + S' := by omega
            have := Nat.mul_le_mul_left M.C hsum
            have : M.C * (1 + S' + S') = M.C + M.C * S' + M.C * S' := by ring
            omega
          omega
      · intro x' ownM' xh' hx'Sub hvx' hfx' hxh' hown'M
        cases x' with
        | fork _ _ _ _ _ _ => exact False.elim hfx'
        | leaf xs' =>
          have hxs'Le : xs'.length ≤ xs.length := by
            have hnd1 : xs'.Nodup := List.Nodup.of_map Prod.fst hvx'.2
            have hnd0 : xs.Nodup := List.Nodup.of_map Prod.fst hvx.2
            have h1 := card_le_card hx'Sub
            rw [TNode.elems, TNode.elems, List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd0] at h1
            exact h1
          have hxh'Val : xh'.keys.card = 1 + xs'.length := by
            rw [hxh']; simp only [TNode.nodes, TNode.entries, TNode.mergerSpace, add_zero]
          have hx'Chain : (UpperChain (TNode.leaf (M := M) xs').pts).length = xs'.length := by
            rw [TNode.pts_leaf, ← hvx'.1, List.length_map]
          have hLlen : (newlyVisible (TNode.leaf (M := M) xs).pts (TNode.leaf (M := M) xs').pts).length ≤ S :=
            newlyVisible_len_le.trans (by omega)
          have hRlen : (newlyVisible ((TNode.fork l r dirC' locC' phiC' ownC').pts ∪ (TNode.leaf (M := M) xs).pts)
              ((TNode.fork l r dirC' locC' phiC' ownC').pts ∪ (TNode.leaf (M := M) xs').pts)).length ≤ S := by
            have h1 := upperChain_union_len_le (A := (TNode.fork l r dirC' locC' phiC' ownC').pts) (B := (TNode.leaf (M := M) xs').pts)
            exact newlyVisible_len_le.trans (by omega)
          have hown'M2 : ownM'.keys.card ≤ M.C + M.C * S := by
            have h1 := Nat.mul_le_mul_left M.C (show 1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
                (UpperChain (TNode.leaf (M := M) xs').pts).length ≤ 1 + S by omega)
            have hm : M.C * (1 + S) = M.C + M.C * S := by ring
            omega
          have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 3 * M.C + 8) (S := S) (by omega) (by omega)
          have hm : (3 * M.C + 8) * S = M.C * S + M.C * S + (M.C + 1) * S + 7 * S := by ring
          refine max_le (by omega) (max_le ?_ (by omega))
          have hmc : M.C * (1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
              (UpperChain (TNode.leaf (M := M) xs).pts).length +
              (newlyVisible (TNode.leaf (M := M) xs).pts (TNode.leaf (M := M) xs').pts).length) ≤
              M.C + M.C * S + M.C * S := by
            have hsum : 1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
                (UpperChain (TNode.leaf (M := M) xs).pts).length +
                (newlyVisible (TNode.leaf (M := M) xs).pts (TNode.leaf (M := M) xs').pts).length ≤ 1 + S + S := by omega
            have := Nat.mul_le_mul_left M.C hsum
            have : M.C * (1 + S + S) = M.C + M.C * S + M.C * S := by ring
            omega
          omega

private theorem proper_ext_cap (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {a0 b0 c1 : TNode M} {xElems x1Elems : List Elem} {dirC phiC dirU phiU dir1 phi1 nB0 nF0 retLen : ℕ}
    {locC locU loc1 : LocatorTable} {ownC ownU ownM1 : Rows 10}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvu0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).Valid M)
    (hfits0 : TNode.Fits (.branch true (.branch false fa fb) .leaf) true
      (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU))
    (hc1Sub : SubFork c1 (.fork a0 b0 dirC locC phiC ownC))
    (hx1Sub : (TNode.leaf (M := M) x1Elems).elems ⊆ (TNode.leaf (M := M) xElems).elems)
    (hvu1 : (TNode.fork c1 (.leaf x1Elems) dir1 loc1 phi1 ownM1).Valid M)
    (hfc1 : TNode.Fits (.branch false fa fb) true c1)
    (hretLen : retLen ≤ (UpperChain (c1.pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length) :
    let u0 : TNode M := .fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU
    let capC := properOrdCap M na nb a0 b0 xElems.length nF0 (ownPeak M (na + nb) u0)
    ExtractPeakCap M (.branch false fa fb) capC c1 x1Elems.length
      (UpperChain (c1.pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length
      ownM1.keys.card nB0 (retLen + nF0) (ownPeak M (na + nb) u0 + nB0 + nF0) := by
  intro u0 capC
  cases c1 with
  | leaf _ => exact False.elim hfc1
  | fork a1 b1 dirC1 locC1 phiC1 ownC1 =>
    have ha10 : a1.elems ⊆ a0.elems := hc1Sub.2.1
    have hb10 : b1.elems ⊆ b0.elems := hc1Sub.2.2
    have hx1Le : x1Elems.length ≤ xElems.length := by
      have hnd1 : x1Elems.Nodup := List.Nodup.of_map Prod.fst hvu1.2.1.2
      have hnd0 : xElems.Nodup := List.Nodup.of_map Prod.fst hvu0.2.1.2
      have h1 := card_le_card hx1Sub
      rw [TNode.elems, TNode.elems, List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd0] at h1
      exact h1
    have hx1Chain : (UpperChain (TNode.leaf (M := M) x1Elems).pts).length = x1Elems.length := by
      rw [TNode.pts_leaf, ← hvu1.2.1.1, List.length_map]
    have hvc1Len : (UpperChain (TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts).length ≤
        (vertexFinset a1.pts).card + (vertexFinset b1.pts).card := by
      rw [TNode.pts_fork]; simpa only [chain_length] using upperChain_union_len_le (A := a1.pts) (B := b1.pts)
    have hvU1 : (UpperChain ((TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length ≤
        (vertexFinset a1.pts).card + (vertexFinset b1.pts).card + x1Elems.length := by
      have h1 := upperChain_union_len_le (A := (TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts) (B := (TNode.leaf (M := M) x1Elems).pts)
      omega
    have hownM1 : ownM1.keys.card ≤ M.C * (1 + (vertexFinset a1.pts).card + (vertexFinset b1.pts).card + x1Elems.length) := by
      have h1 : ownM1.keys.card ≤ M.C * (1 + (UpperChain (TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts).length +
          (UpperChain (TNode.leaf (M := M) x1Elems).pts).length) := M.live_space hvu1.2.2.2.2
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    intro c ch hcSub hvc hfc hch
    cases c with
    | leaf _ => exact False.elim hfc
    | fork l r dirC' locC' phiC' ownC' =>
      have hl1 := hcSub.2.1; have hr1 := hcSub.2.2
      have hl0 := hl1.trans ha10; have hr0 := hr1.trans hb10
      have hSm := shrink_S_mono (xLen := xElems.length) hl1 ha10 hr1 hb10
      set S := (vertexFinset l.pts).card + (vertexFinset r.pts).card + xElems.length +
        (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)
      change _ ≤ S at hSm
      have hP : ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S) ≤
          ownPeak M (na + nb) u0 ∧
          ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S) ≤
          ownPeak M (na + nb) u0 := proper_peak_step M ga gb hvu0 hfits0 hl0 hr0
      have hchToOwn : ch.keys.card ≤ ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) +
          (M.C + 1) + (M.C + 1) * S := by
        have h1 := ord_card_le_own M ga gb hvc hfc.1 hfc.2.1
        have h2 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ 1 + S by omega)
        have hm : (M.C + 1) * (1 + S) = (M.C + 1) + (M.C + 1) * S := by ring
        omega
      have hvU1S : (UpperChain ((TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length ≤ S := by omega
      have hownM1S : ownM1.keys.card ≤ M.C + M.C * S := by
        have h1 := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset a1.pts).card + (vertexFinset b1.pts).card + x1Elems.length ≤ 1 + S by omega)
        have hm : M.C * (1 + S) = M.C + M.C * S := by ring
        omega
      have hlin1 := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 2 * M.C + 5) (S := S) (by omega) (by omega)
      have hm1 : (2 * M.C + 5) * S = M.C * S + (M.C + 1) * S + 4 * S := by ring
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have hcondC : l.elems ⊆ a0.elems ∧ r.elems ⊆ b0.elems ∧
            (1 + (UpperChain ((TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length +
              ownM1.keys.card + (1 + x1Elems.length)) + (retLen + nF0) + 1 ≤
            nF0 + (M.C + 5) + (M.C + 4) * ((vertexFinset l.pts).card + (vertexFinset r.pts).card + xElems.length +
              (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)) := by
          refine ⟨hl0, hr0, ?_⟩
          change _ ≤ nF0 + (M.C + 5) + (M.C + 4) * S
          have : (M.C + 4) * S = M.C * S + 4 * S := by ring
          omega
        dsimp only [capC, properOrdCap]; simp only [eq_true hcondC, ↓reduceIte]; exact le_rfl
      · intro c' ch' hc'Sub hvc' hfc' hch'
        cases c' with
        | leaf _ => exact False.elim hfc'
        | fork l' r' dirC'' locC'' phiC'' ownC'' =>
          have hll' := hc'Sub.2.1; have hrr' := hc'Sub.2.2
          have hl'0 := hll'.trans hl0; have hr'0 := hrr'.trans hr0
          have hSm' := shrink_S_mono (xLen := xElems.length) (hll'.trans hl1) ha10 (hrr'.trans hr1) hb10
          set S' := (vertexFinset l'.pts).card + (vertexFinset r'.pts).card + xElems.length +
            (a0.elems.card - l'.elems.card) + (b0.elems.card - r'.elems.card)
          change _ ≤ S' at hSm'
          have hP' : ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) + (pkC3 M + pkBeta M * S') ≤
              ownPeak M (na + nb) u0 ∧
              ownPeak M nb r' + (4 * pkC0 M * na + 7 * pkC1 M * l'.elems.card) + (pkC3 M + pkBeta M * S') ≤
              ownPeak M (na + nb) u0 := proper_peak_step M ga gb hvu0 hfits0 hl'0 hr'0
          have hch'ToOwn : ch'.keys.card ≤ ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) +
              (M.C + 1) + (M.C + 1) * S' := by
            have h1 := ord_card_le_own M ga gb hvc' hfc'.1 hfc'.2.1
            have h2 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset l'.pts).card + (vertexFinset r'.pts).card ≤ 1 + S' by omega)
            have hm : (M.C + 1) * (1 + S') = (M.C + 1) + (M.C + 1) * S' := by ring
            omega
          have hNlen : (newlyVisible (TNode.fork l r dirC' locC' phiC' ownC').pts
              (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length ≤ S' :=
            newlyVisible_len_le.trans (by
              rw [TNode.pts_fork]
              have h1 := upperChain_union_len_le (A := l'.pts) (B := r'.pts)
              rw [chain_length (S := l'.pts), chain_length (S := r'.pts)] at h1; omega)
          have hvU1S' : (UpperChain ((TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length ≤ S' := by omega
          have hownM1S' : ownM1.keys.card ≤ M.C + M.C * S' := by
            have h1 := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset a1.pts).card + (vertexFinset b1.pts).card + x1Elems.length ≤ 1 + S' by omega)
            have hm : M.C * (1 + S') = M.C + M.C * S' := by ring
            omega
          have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 2 * M.C + 6) (S := S') (by omega) (by omega)
          have hm : (2 * M.C + 6) * S' = M.C * S' + (M.C + 1) * S' + 5 * S' := by ring
          omega
      · have hvcLen : (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length ≤ S := by
          rw [TNode.pts_fork]
          have h1 := upperChain_union_len_le (A := l.pts) (B := r.pts)
          rw [chain_length (S := l.pts), chain_length (S := r.pts)] at h1; omega
        have hmc : M.C * (1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
            (UpperChain ((TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length) ≤
            M.C + M.C * S + M.C * S := by
          have := Nat.mul_le_mul_left M.C (show 1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
              (UpperChain ((TNode.fork a1 b1 dirC1 locC1 phiC1 ownC1).pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length ≤ 1 + S + S by omega)
          have : M.C * (1 + S + S) = M.C + M.C * S + M.C * S := by ring
          omega
        have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 3 * M.C + 5) (S := S) (by omega) (by omega)
        have hm : (3 * M.C + 5) * S = M.C * S + M.C * S + (M.C + 1) * S + 4 * S := by ring
        omega

/-- Master inductive deletion theorem for ANY `Generated f n` tree (arbitrary depth):
proves `DelAtSpec M f n` with `ownPeak M n t + nB + nF` peak space and exact `treePhi` accounting! -/
theorem delAt_generated (M : PhysMerger) {f : Form} {n : ℕ} (g : Generated f n) :
    DelAtSpec M f n := by
  induction g with
  | singleton => exact delAt_leaf M
  | @join fa na fb nb ga gb ihA ihB =>
    intro live u0 rootNd b above topU0 leafU0 headU0 th0 baseRows frame p s
      hvu0 hfits0 hclean0 hlinj0 hU0 hsbU0 hpMem hbEq habB
      hdisTB hdisTF hdisBF hheap hmode hnode hbase hloc hnil hdone
    cases u0 with
    | leaf _ => exact False.elim hfits0
    | fork c0 x0 dirU locU phiU ownU =>
      cases c0 with
      | leaf _ => exact False.elim hfits0.1
      | fork a0 b0 dirC locC phiC ownC =>
        cases x0 with
        | fork _ _ _ _ _ _ => exact False.elim hfits0.2.1
        | leaf xElems =>
          let capC := properOrdCap M na nb a0 b0 xElems.length frame.keys.card
            (ownPeak M (na + nb) (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU))
          have hCapFn := proper_ord_cap M (nF0 := frame.keys.card) ga gb hvu0 hfits0
          have hForkCap := proper_fork_cap M (nB0 := baseRows.keys.card) (nF0 := frame.keys.card) ga gb hvu0 hfits0
          have hChildC : ChildCapSpec M (.branch false fa fb) live capC :=
            ordinaryFork_delAt M (ihA live) (ihB live) hCapFn
          obtain ⟨s1, c1, x1, loc1, phi1, own1, th1, retRows, baseRows1, topU1, leafU1, headU1,
              retAddrs, w1, hrun1, hphi1, hheap1, hdisT1R, hdisT1B1, hdisT1F, hdisRB1, hdisRF, hdisB1F,
              hretKeys, hretNd, hretPkt1, hvu1, hsubC1, hsubX1, hfitsC1, hfitsX1, hclean1, hlinj1, hrem1,
              hRlive1, hU1, hsbU1, hdelta1, htopKeep1, hmode1, hstk1, hnode1, hret1, hnil1, hdone1⟩ :=
            fork_enter_and_clean M (isProper := true) hChildC (delAt_leaf_exact M live)
              hvu0 hfits0.1 hfits0.2.1 hclean0 hlinj0 hU0 hsbU0 hpMem hbEq habB
              hdisTB hdisTF hdisBF hheap hmode hnode hbase hloc hnil hdone hForkCap
          cases x1 with
          | fork _ _ _ _ _ _ => exact False.elim hfitsX1
          | leaf x1Elems =>
            let u1 : TNode M := .fork c1 (.leaf x1Elems) dirU loc1 phi1 own1
            have hfitsU1 : TNode.Fits (.branch true (.branch false fa fb) .leaf) false u1 :=
              TNode.Fits.after_children hfits0 hfitsC1 hfitsX1 (image_subset_image hsubC1.1) (image_subset_image hsubX1)
            have hretLen : retRows.keys.card ≤ (UpperChain (c1.pts ∪ (TNode.leaf (M := M) x1Elems).pts)).length := by
              rw [hretKeys, List.toFinset_card_of_nodup hretNd, ← packet10_length hretPkt1]
              simpa [u1, TNode.pts_fork] using newlyVisible_len_le (A := (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts) (B := u1.pts)
            have hCapExt0 := proper_ext_cap M (nB0 := baseRows1.keys.card) (nF0 := frame.keys.card)
              ga gb hvu0 hfits0 hsubC1 hsubX1 hvu1 hfitsC1 hretLen
            have hCapExt : ExtractPeakCap M (.branch false fa fb) capC c1 x1Elems.length
                (UpperChain u1.pts).length own1.keys.card baseRows1.keys.card (retRows ∪ frame).keys.card
                (ownPeak M (na + nb) (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU) +
                  baseRows.keys.card + frame.keys.card) := by
              rw [rows_union_card hdisRF, TNode.pts_fork, ← hdelta1.keys_eq]; exact hCapExt0
            have hdisT1RF : th1.Disjoint (retRows ∪ frame) := rows_disjoint_union_right.mpr ⟨hdisT1R, hdisT1F⟩
            have hdisB1RF : baseRows1.Disjoint (retRows ∪ frame) := rows_disjoint_union_right.mpr ⟨hdisRB1.symm, hdisB1F⟩
            have hheap1' : s1.heap = th1 ∪ baseRows1 ∪ (retRows ∪ frame) := by
              rw [hheap1]; apply Finmap.ext_lookup; intro k
              by_cases h1 : k ∈ th1
              · simp [Finmap.lookup_union_left, h1]
              by_cases h2 : k ∈ retRows
              · have hnb : k ∉ baseRows1 := fun m => hdisRB1 k h2 m
                simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, hnb]
              by_cases h3 : k ∈ baseRows1
              · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, h3]
              · simp [Finmap.lookup_union_right, h1, h2, h3]
            have hmode1' : s1.reg (rMode M) = .scalar 3 := by simpa using hmode1
            obtain ⟨t_st, u', th', baseRows', topU', leafU', headU', wCheck,
                hrunChk, hphiChk, hheap2, hdisT'B', hdisT'RF, hdisB'RF,
                hvu', hfitsU', hcleanU', hu'Sub, hu'Keep, hu'Chain, hu'Hnd,
                hU', hsbU', hdelta2, htopKeep2, hmode2, hstk2, _, hret2, hnil2, hdone2⟩ :=
              properFork_check_runs M hChildC hvu1 hfitsU1 hclean1 hlinj1 hU1 hsbU1 hCapExt
                hdisT1B1 hdisT1RF hdisB1RF hheap1' hmode1' hnode1 hnil1 hdone1
            have hdisT'R : th'.Disjoint retRows := fun k ha hb => hdisT'RF k ha (Finmap.mem_union.mpr (.inl hb))
            have hdisT'F : th'.Disjoint frame := fun k ha hb => hdisT'RF k ha (Finmap.mem_union.mpr (.inr hb))
            have hdisRB' : retRows.Disjoint baseRows' := fun k ha hb => hdisB'RF k hb (Finmap.mem_union.mpr (.inl ha))
            have hdisB'F : baseRows'.Disjoint frame := fun k ha hb => hdisB'RF k ha (Finmap.mem_union.mpr (.inr hb))
            have hheap2' : t_st.heap = th' ∪ retRows ∪ baseRows' ∪ frame := by
              rw [hheap2]; apply Finmap.ext_lookup; intro k
              by_cases h1 : k ∈ th'
              · simp [Finmap.lookup_union_left, h1]
              by_cases h2 : k ∈ retRows
              · have hnb : k ∉ baseRows' := fun m => hdisRB' k h2 m
                simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, hnb]
              by_cases h3 : k ∈ baseRows'
              · simp [Finmap.lookup_union_right, Finmap.lookup_union_left, h1, h2, h3]
              · simp [Finmap.lookup_union_right, h1, h2, h3]
            have hREq : newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u'.pts =
                newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u1.pts := by
              unfold newlyVisible; rw [hu'Chain]
            have hremFinal : TNode.TRemoval live (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU) u' p :=
              ⟨hu'Sub.trans hrem1.subset,
               fun m => hrem1.absent (image_subset_image hu'Sub m),
               fun e he hne hlv => by
                 rcases hlv with hl | htop
                 · exact hu'Keep e (hrem1.preserve e he hne (.inl hl)) hl
                 · have he1 : e ∈ u1.elems := hrem1.preserve e he hne (.inr htop)
                   obtain ⟨A0, B0, hsp0⟩ := List.append_of_mem hpMem
                   have heCh0 : e.2 ∈ UpperChain (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts :=
                     mem_upperChain.mpr (mem_vertexFinset.mp htop)
                   have heCh1 : e.2 ∈ UpperChain u1.pts := by
                     have hsp1 := hrem1.splice hsp0
                     rw [hsp0] at heCh0; rw [hsp1]
                     simp only [List.mem_append, List.mem_cons] at heCh0 ⊢
                     rcases heCh0 with hA | rfl | hB
                     · exact .inl (.inl hA)
                     · exact (hne rfl).elim
                     · exact .inr hB
                   have heV1 : e.2 ∈ vertexFinset u1.pts := mem_vertexFinset.mpr (mem_upperChain.mp heCh1)
                   have hh1 : u1.handleOf e.2 = e.1 := (hvu1.handleOf_eq heV1 he1).symm
                   have hm' := TNode.handleOf_mem (t := u') (upperVertices_subset _ (mem_upperChain.mp (hu'Chain ▸ heCh1)))
                   rwa [hu'Hnd e.2 heV1, hh1] at hm'⟩
            have hretPkt' : Packet10 (nodeDir u') retRows (t_st.reg (rRet M))
                (newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u'.pts) retAddrs := by
              rw [hREq, hret2]
              refine packet10_congr_dir hretPkt1 fun q hq => ?_
              have hqV : q ∈ vertexFinset u1.pts := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
              exact hu'Hnd q hqV
            have hRlive' : ∀ q ∈ newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u'.pts,
                u'.liveAt live q = true := by
              rw [hREq]; intro q hq
              have hqV : q ∈ vertexFinset u1.pts := mem_vertexFinset.mpr (mem_upperChain.mp (List.mem_filter.mp hq).1)
              have h1 := hRlive1 q hq
              simpa [TNode.liveAt, hu'Hnd q hqV] using h1
            have htopFull : ∀ q ∈ vertexFinset (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts,
                q ≠ p → topU' ((TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).handleOf q) =
                  topU0 ((TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).handleOf q) := by
              intro q hq hne
              obtain ⟨_, hEq1⟩ := TRemoval.handleOf_eq hvu0 hrem1 hq hne
              obtain ⟨A0, B0, hsp0⟩ := List.append_of_mem hpMem
              have hqCh0 : q ∈ UpperChain (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts :=
                mem_upperChain.mpr (mem_vertexFinset.mp hq)
              have hqCh1 : q ∈ UpperChain u1.pts := by
                have hsp1 := hrem1.splice hsp0
                rw [hsp0] at hqCh0; rw [hsp1]
                simp only [List.mem_append, List.mem_cons] at hqCh0 ⊢
                rcases hqCh0 with hA | rfl | hB
                · exact .inl (.inl hA)
                · exact (hne rfl).elim
                · exact .inr hB
              have hqV1 : q ∈ vertexFinset u1.pts := mem_vertexFinset.mpr (mem_upperChain.mp hqCh1)
              have hEq2 := hu'Hnd q hqV1
              calc topU' ((TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).handleOf q)
                  = topU' (u'.handleOf q) := by rw [hEq2, hEq1]
                _ = topU1 (u1.handleOf q) := htopKeep2 q hqV1
                _ = topU1 ((TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).handleOf q) := by rw [hEq1]
                _ = topU0 ((TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).handleOf q) := htopKeep1 q hq hne
            have huw40 : 40 ≤ unitWeight M := by unfold unitWeight; omega
            have hphiFinal : (w1 + wCheck) + treePhi M live u' +
                unitWeight M * ((newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u'.pts).length +
                  remUnits (.branch true (.branch false fa fb) .leaf)) ≤
                treePhi M live (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU) := by
              rw [hREq]; simp only [remUnits]
              have hmul : unitWeight M * ((newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u1.pts).length + 17) + unitWeight M ≤
                  unitWeight M * (13 * (newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u1.pts).length + 19) := by
                have : unitWeight M * ((newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u1.pts).length + 17) + unitWeight M =
                    unitWeight M * ((newlyVisible (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf xElems) dirU locU phiU ownU).pts u1.pts).length + 18) := by ring
                rw [this]; exact Nat.mul_le_mul_left _ (by omega)
              dsimp only [u1] at hmul ⊢
              omega
            refine ⟨t_st, u', th', retRows, baseRows', topU', leafU', headU', retAddrs, w1 + wCheck,
              (hrun1.trans hrunChk).mono le_rfl (by simp), hphiFinal, hheap2',
              hdisT'R, hdisT'B', hdisT'F, hdisRB', hdisRF, hdisB'F,
              hretKeys, hretNd, hretPkt', hvu', hfitsU', hcleanU', hremFinal,
              hremFinal.subset, hRlive', hU', hsbU',
              hdelta1.trans hrem1.addrs_subset hdelta2, htopFull,
              hmode2, hstk2.trans hstk1, hret2.trans hret1, hnil2, hdone2⟩

end DCH.Unified.JoinDelete
end
