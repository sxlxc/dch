module

public import DCH.Unified.JoinDelete.DeleteTop
import Mathlib.Tactic

/-! The binary join operation for the physical Join–Delete representation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- Join has enough room for the two merger constructions and the linear
pointer-machine bookkeeping used to splice the blocks. -/
def joinConst (M : PhysMerger) : ℕ := 500 * unitWeight M + 300 * M.C + 5000

theorem jdConst_le_joinConst (M : PhysMerger) : jdConst M ≤ joinConst M := by
  unfold jdConst joinConst
  omega

theorem test_filter_len {α : Type} (f g : α → Bool) (L : List α)
    (h : ∀ x ∈ L, f x = g x) : (L.filter f).length = (L.filter g).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : f x = true
    · have hx' : g x = true := by
        rw [← h x (List.mem_cons_self)]
        exact hx
      simp [hx, hx', ih (fun y hy => h y (by simp [hy]))]
    · have hx' : g x ≠ true := by
        intro hh
        apply hx
        rw [h x (List.mem_cons_self)]
        exact hh
      simp [hx, hx', ih (fun y hy => h y (by simp [hy]))]

theorem test_liveElems {M : PhysMerger} (l1 l2 : ℕ → Bool) (t : TNode M)
    (h : ∀ e ∈ t.elems, l1 e.1 = l2 e.1) : t.liveElems l1 = t.liveElems l2 := by
  ext e
  simp only [TNode.liveElems, Finset.mem_filter]
  constructor
  · rintro ⟨he, hl⟩
    exact ⟨he, (h e he) ▸ hl⟩
  · rintro ⟨he, hl⟩
    exact ⟨he, (h e he).symm ▸ hl⟩

theorem test_totalCredit {M : PhysMerger} (l1 l2 : ℕ → Bool) (t : TNode M)
    (h : ∀ b ∈ t.addrs, l1 b = l2 b) : t.totalCredit l1 = t.totalCredit l2 := by
  induction t with
  | leaf xs =>
    have haddr : ∀ e ∈ xs, l1 e.1 = l2 e.1 := by
      intro e he
      apply h e.1
      exact Finset.mem_image.mpr ⟨e, by simp [TNode.elems, he], rfl⟩
    have hle := test_filter_len (fun e : Elem => l1 e.1) (fun e => l2 e.1) xs haddr
    have hde := test_filter_len (fun e : Elem => !l1 e.1) (fun e => !l2 e.1) xs
      (fun e he => by simp [haddr e he])
    have hpts : ∀ q ∈ UpperChain (List.map Prod.snd xs).toFinset,
        TNode.liveAt l1 (TNode.leaf (M := M) xs) q = TNode.liveAt l2 (TNode.leaf (M := M) xs) q := by
      intro q hq
      have hptsEq : (TNode.leaf (M := M) xs).pts = (List.map Prod.snd xs).toFinset := by
        rw [TNode.pts_leaf]
      have hqv : q ∈ vertexFinset (TNode.leaf (M := M) xs).pts := by
        rw [hptsEq]
        exact mem_vertexFinset.mpr (mem_upperChain.mp hq)
      have hm := TNode.handleOf_mem (t := TNode.leaf (M := M) xs)
        (upperVertices_subset _ (mem_vertexFinset.mp hqv))
      have ha : l1 (TNode.handleOf (TNode.leaf (M := M) xs) q) = l2 (TNode.handleOf (TNode.leaf (M := M) xs) q) :=
        h (TNode.handleOf (TNode.leaf (M := M) xs) q) (Finset.mem_image.mpr ⟨(TNode.handleOf (TNode.leaf (M := M) xs) q, q), hm, rfl⟩)
      simp [TNode.liveAt, ha]
    have hlc : liveCount (TNode.liveAt l1 (TNode.leaf (M := M) xs))
        (UpperChain (List.map Prod.snd xs).toFinset) = liveCount (TNode.liveAt l2 (TNode.leaf (M := M) xs))
        (UpperChain (List.map Prod.snd xs).toFinset) := by
      unfold liveCount
      congr 1
      apply test_filter_len
      intro q hq
      exact hpts q hq
    have hdc : deadCount (TNode.liveAt l1 (TNode.leaf (M := M) xs))
        (UpperChain (List.map Prod.snd xs).toFinset) = deadCount (TNode.liveAt l2 (TNode.leaf (M := M) xs))
        (UpperChain (List.map Prod.snd xs).toFinset) := by
      unfold deadCount
      congr 1
      apply test_filter_len
      intro q hq
      simp [hpts q hq]
    have hcard : ({e ∈ xs.toFinset | l1 e.1 = true}).card =
        ({e ∈ xs.toFinset | l2 e.1 = true}).card := by
      apply congrArg Finset.card
      ext e
      by_cases he : e ∈ xs.toFinset
      · have he' : e ∈ xs := List.mem_toFinset.mp he
        simp [he, haddr e he']
      · simp [he]
    simp only [TNode.totalCredit, TNode.credit, TNode.internalCredit,
      TNode.levelCredit, TNode.liveElems, TNode.elems, TNode.pts, TNode.leafCredit]
    have hptsEq : (List.map Prod.snd xs).toFinset = Finset.image Prod.snd xs.toFinset := by
      ext q
      simp
    rw [hcard, ← hptsEq, hlc, hdc, hle, hde]
  | fork l r dir loc phi own ihl ihr =>
    have hL : ∀ b ∈ l.addrs, l1 b = l2 b := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      apply h e.1
      exact Finset.mem_image.mpr ⟨e, Finset.mem_union_left _ he, rfl⟩
    have hR : ∀ b ∈ r.addrs, l1 b = l2 b := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      apply h e.1
      exact Finset.mem_image.mpr ⟨e, Finset.mem_union_right _ he, rfl⟩
    have hcl := ihl hL
    have hcr := ihr hR
    have hpts : ∀ q ∈ UpperChain (TNode.fork l r dir loc phi own).pts,
        TNode.liveAt l1 (TNode.fork l r dir loc phi own) q =
          TNode.liveAt l2 (TNode.fork l r dir loc phi own) q := by
      intro q hq
      have hqv : q ∈ vertexFinset (TNode.fork l r dir loc phi own).pts :=
        mem_vertexFinset.mpr (mem_upperChain.mp hq)
      have hm := TNode.handleOf_mem (t := TNode.fork l r dir loc phi own)
        (upperVertices_subset _ (mem_vertexFinset.mp hqv))
      have ha := h (TNode.handleOf (TNode.fork l r dir loc phi own) q)
        (Finset.mem_image.mpr ⟨(TNode.handleOf (TNode.fork l r dir loc phi own) q, q), hm, rfl⟩)
      simp [TNode.liveAt, ha]
    have hlc : liveCount (TNode.liveAt l1 (TNode.fork l r dir loc phi own))
        (UpperChain (TNode.fork l r dir loc phi own).pts) = liveCount (TNode.liveAt l2 (TNode.fork l r dir loc phi own))
        (UpperChain (TNode.fork l r dir loc phi own).pts) := by
      unfold liveCount
      congr 1
      apply test_filter_len
      intro q hq
      exact hpts q hq
    have hdc : deadCount (TNode.liveAt l1 (TNode.fork l r dir loc phi own))
        (UpperChain (TNode.fork l r dir loc phi own).pts) = deadCount (TNode.liveAt l2 (TNode.fork l r dir loc phi own))
        (UpperChain (TNode.fork l r dir loc phi own).pts) := by
      unfold deadCount
      congr 1
      apply test_filter_len
      intro q hq
      simp [hpts q hq]
    have hel : (TNode.fork l r dir loc phi own).liveElems l1 =
        (TNode.fork l r dir loc phi own).liveElems l2 := by
      apply test_liveElems
      intro e he
      exact h e.1 (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    have hlevel : TNode.levelCredit l1 (TNode.fork l r dir loc phi own) =
        TNode.levelCredit l2 (TNode.fork l r dir loc phi own) := by
      unfold TNode.levelCredit
      rw [hel, hlc, hdc]
    change
      ((TNode.credit l1 l + TNode.credit l1 r + TNode.levelCredit l1 (TNode.fork l r dir loc phi own)) +
        3 * (TNode.internalCredit l1 l + TNode.internalCredit l1 r + TNode.levelCredit l1 (TNode.fork l r dir loc phi own))) =
      ((TNode.credit l2 l + TNode.credit l2 r + TNode.levelCredit l2 (TNode.fork l r dir loc phi own)) +
        3 * (TNode.internalCredit l2 l + TNode.internalCredit l2 r + TNode.levelCredit l2 (TNode.fork l r dir loc phi own)))
    have hcl' : TNode.credit l1 l + 3 * TNode.internalCredit l1 l =
        TNode.credit l2 l + 3 * TNode.internalCredit l2 l := by
      simpa only [TNode.totalCredit] using hcl
    have hcr' : TNode.credit l1 r + 3 * TNode.internalCredit l1 r =
        TNode.credit l2 r + 3 * TNode.internalCredit l2 r := by
      simpa only [TNode.totalCredit] using hcr
    nlinarith


theorem test_livePts {M : PhysMerger} (l1 l2 : ℕ → Bool) (t : TNode M)
    (h : ∀ e ∈ t.elems, l1 e.1 = l2 e.1) : t.livePts l1 = t.livePts l2 := by
  unfold TNode.livePts
  rw [test_liveElems l1 l2 t h]

theorem test_treeClean {M : PhysMerger} (l1 l2 : ℕ → Bool) (t : TNode M)
    (h : ∀ b ∈ t.addrs, l1 b = l2 b) (hc : TreeClean l1 t) : TreeClean l2 t := by
  induction t with
  | leaf xs => trivial
  | fork l r dir loc phi own ihl ihr =>
    obtain ⟨hcl, hcr, hd1, hd2⟩ := hc
    have hL : ∀ b ∈ l.addrs, l1 b = l2 b := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      apply h e.1
      exact Finset.mem_image.mpr ⟨e, Finset.mem_union_left _ he, rfl⟩
    have hR : ∀ b ∈ r.addrs, l1 b = l2 b := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      apply h e.1
      exact Finset.mem_image.mpr ⟨e, Finset.mem_union_right _ he, rfl⟩
    have hLe : ∀ e ∈ l.elems, l1 e.1 = l2 e.1 := by
      intro e he
      exact hL e.1 (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    have hRe : ∀ e ∈ r.elems, l1 e.1 = l2 e.1 := by
      intro e he
      exact hR e.1 (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    have hpL := test_livePts l1 l2 l hLe
    have hpR := test_livePts l1 l2 r hRe
    refine ⟨ihl hL hcl, ihr hR hcr, ?_, ?_⟩
    · simpa [hpR] using hd1
    · simpa [hpL] using hd2

/-! ### Top-Level Join Register Aliases & Small Algebraic Helpers -/

abbrev tS0 (M : PhysMerger) : Fin (TopRegs M) := sReg M 0
abbrev tS1 (M : PhysMerger) : Fin (TopRegs M) := sReg M 1
abbrev tS2 (M : PhysMerger) : Fin (TopRegs M) := sReg M 2

abbrev tA3 (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA3 M)
abbrev tA5 (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA5 M)
abbrev tA6 (M : PhysMerger) : Fin (TopRegs M) := liftReg M (rA6 M)

private theorem treeRep_root_head_lookup {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ} {th : Rows 10}
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∃ row, th.lookup rNode = some row ∧ row 2 = optPtr headOpt := by
  cases hr with
  | leaf xs _ _ _ _ _ _ _ _ _ =>
    exact ⟨leafNodeRow xs.length headOpt, Finmap.lookup_insert _, by simp [leafNodeRow, mkRow]⟩
  | fork isProper _ _ l r dir _ _ _ _ lNode rNode_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt lNode rNode_ dir,
      Finmap.lookup_insert _, by simp [forkNodeRow, mkRow]⟩

private theorem packet10_to_clearCells {d : Directory} {h : Rows 10} {w : Word}
    {ps : List Point} {as_ : List ℕ}
    (hp : Packet10 d h w ps as_) (hnd : as_.Nodup) :
    let cells := as_.zip (ps.map d.base)
    (cells.map Prod.fst).Nodup ∧
    cells.map Prod.snd = ps.map d.base ∧
    w = optPtr (cells.head?.map Prod.fst) ∧
    (∀ i (hi : i < cells.length), ∃ row, h.lookup cells[i].1 = some row ∧
      row 0 = .ptr cells[i].2 ∧ row 1 = optPtr (cells[i + 1]?.map Prod.fst)) := by
  have hlen : as_.length = ps.length := (packet10_length hp).symm
  have hfst : (as_.zip (ps.map d.base)).map Prod.fst = as_ := by
    rw [List.map_fst_zip (by simp [hlen])]
  have hsnd : (as_.zip (ps.map d.base)).map Prod.snd = ps.map d.base := by
    rw [List.map_snd_zip (by simp [hlen])]
  have hhd : w = optPtr ((as_.zip (ps.map d.base)).head?.map Prod.fst) := by
    rw [packet10_head_eq hp]
    cases as_ with
    | nil => rfl
    | cons a rest =>
      cases ps with
      | nil => simp at hlen
      | cons q qs => rfl
  refine ⟨hfst.symm ▸ hnd, hsnd, hhd, ?_⟩
  have aux : ∀ {ps : List Point} {as_ : List ℕ} {w : Word},
      Packet10 d h w ps as_ →
      ∀ i (hi : i < (as_.zip (ps.map d.base)).length),
        ∃ row, h.lookup (as_.zip (ps.map d.base))[i].1 = some row ∧
          row 0 = .ptr (as_.zip (ps.map d.base))[i].2 ∧
          row 1 = optPtr ((as_.zip (ps.map d.base))[i + 1]?.map Prod.fst) := by
    intro ps
    induction ps with
    | nil => intro as_ w hp i hi; cases as_ <;> simp at hi
    | cons q qs ih =>
      intro as_ w hp i hi
      cases as_ with
      | nil => exact hp.elim
      | cons a rest =>
        obtain ⟨rfl, row, lk, r0, tail⟩ := hp
        cases i with
        | zero =>
          refine ⟨row, lk, r0, ?_⟩
          have ht := packet10_head_eq tail
          have hlen' : rest.length = qs.length := (packet10_length tail).symm
          cases rest with
          | nil =>
            cases qs with
            | nil => simpa [optPtr] using ht
            | cons _ _ => simp at hlen'
          | cons b bs =>
            cases qs with
            | nil => simp at hlen'
            | cons q' qs' => simpa [optPtr] using ht
        | succ j =>
          exact ih tail j (Nat.lt_of_succ_lt_succ hi)
  exact aux hp

private theorem upperChain_union_len_le {A B : Finset Point} :
    (UpperChain (A ∪ B)).length ≤ (UpperChain A).length + (UpperChain B).length := by
  rw [chain_length, chain_length, chain_length]
  have hsub : vertexFinset (A ∪ B) ⊆ vertexFinset A ∪ vertexFinset B := by
    intro q hq
    rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hq)) with ha | hb
    · exact mem_union_left _ (visible_in_child subset_union_left ha hq)
    · exact mem_union_right _ (visible_in_child subset_union_right hb hq)
  exact (card_le_card hsub).trans (card_union_le _ _)

private theorem nodup_fst_eq {bs : List Elem} (hnd : (bs.map Prod.fst).Nodup)
    {e1 e2 : Elem} (h1 : e1 ∈ bs) (h2 : e2 ∈ bs) (hfst : e1.1 = e2.1) : e1 = e2 := by
  induction bs with
  | nil => simp at h1
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact (hnd.1 (hfst ▸ List.mem_map_of_mem h2')).elim
    · exact (hnd.1 (hfst.symm ▸ List.mem_map_of_mem h1')).elim
    · exact ih hnd.2 h1' h2'

private theorem block_tree_elems_le_weight {M : PhysMerger} {d : Directory}
    {r : ℕ} {h : Point → ℕ} {H S : Finset Point} {w phi : ℕ} {own : Rows 10}
    (st : BlockState M d r h H S w phi own) : st.tree.elems.card ≤ w := by
  have hsub : st.tree.elems ⊆ st.bs.toFinset := fun e he => List.mem_toFinset.mpr (st.hTreeSubBs e he)
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le st.bs)).trans st.hBsLen.le

private theorem block_rc_len_le_weight {M : PhysMerger} {d : Directory}
    {r : ℕ} {h : Point → ℕ} {H S : Finset Point} {w phi : ℕ} {own : Rows 10}
    (st : BlockState M d r h H S w phi own) : st.rcCells.length ≤ w := by
  have hChain : UpperChain st.tree.pts = UpperChain S := by
    rw [st.hRootLive.chain_eq_livePts, st.hLivePts]
  have h1 : st.rcCells.length = (UpperChain st.tree.pts).length := by
    have := congrArg List.length st.hRcMatch
    rw [List.length_map, ← hChain] at this; exact this
  rw [h1, chain_length]
  exact (card_le_card (fun _ hq => upperVertices_subset _ (mem_vertexFinset.mp hq))).trans
    (Finset.card_image_le.trans (block_tree_elems_le_weight st))

private theorem spine_updField_last_nil {h : Rows 10} {w : Word} {as_ : List ℕ}
    (hnd : as_.Nodup) (hsp : Spine 1 h w as_) :
    let h' := updField h as_.getLast? 1 .nil
    h'.keys = h.keys ∧ Spine 1 h' w as_ := by
  induction as_ generalizing w with
  | nil => exact ⟨rfl, hsp⟩
  | cons a rest ih =>
    obtain ⟨rfl, row, lk, tail⟩ := hsp
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases rest with
    | nil =>
      have hlast : [a].getLast? = some a := rfl
      dsimp only [updField]
      rw [hlast]; dsimp only; rw [lk]
      refine ⟨by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))],
        rfl, Function.update row 1 .nil, Finmap.lookup_insert _, by simp [Spine]⟩
    | cons b bs =>
      have hlast : (a :: b :: bs).getLast? = (b :: bs).getLast? := by simp
      have ⟨hk', hsp'⟩ := ih hnd' tail
      refine ⟨by dsimp only [updField]; rw [hlast]; exact hk', rfl, row, ?_, by dsimp only [updField]; rw [hlast]; exact hsp'⟩
      dsimp only [updField]
      rw [hlast]
      cases hgl : (b :: bs).getLast? with
      | none => exact lk
      | some c =>
        dsimp only
        have hcMem : c ∈ b :: bs := List.mem_of_getLast? hgl
        have hne : a ≠ c := fun eq => hnot (eq ▸ hcMem)
        cases hlkc : h.lookup c with
        | none => exact lk
        | some rc => exact (Finmap.lookup_insert_of_ne _ hne).trans lk

private theorem baseRow_upd9 (p : Point) (extB : Option ℕ) (live rootVis : Bool)
    (rc lp lc lt nb nb' : Option ℕ) :
    Function.update (baseRow p extB live rootVis rc lp lc lt nb) 9 (optPtr nb') =
    baseRow p extB live rootVis rc lp lc lt nb' := by
  funext k; fin_cases k <;> simp [baseRow, mkRow]

private theorem baseRow_upd45_nil (p : Point) (extB : Option ℕ) (live rootVis : Bool)
    (rc lp lc lt nb : Option ℕ) :
    Function.update (Function.update (baseRow p extB live rootVis rc lp lc lt nb) 4 .nil) 5 .nil =
    baseRow p extB live false none lp lc lt nb := by
  funext k; fin_cases k <;> simp [baseRow, mkRow, optPtr]

private theorem baseRow_upd8 (p : Point) (extB : Option ℕ) (live rootVis : Bool)
    (rc lp lc lt lt' nb : Option ℕ) :
    Function.update (baseRow p extB live rootVis rc lp lc lt nb) 8 (optPtr lt') =
    baseRow p extB live rootVis rc lp lc lt' nb := by
  funext k; fin_cases k <;> simp [baseRow, mkRow]

private theorem headerRow_upd23 (a b : ℕ) :
    Function.update (Function.update (fun _ : Fin 10 => Word.nil) 2 (.ptr a)) 3 (.ptr b) =
    mkRow .nil .nil (.ptr a) (.ptr b) .nil .nil .nil .nil .nil .nil := by
  funext k; fin_cases k <;> simp [mkRow]

private theorem forkNodeRow_init (isProper : Bool) (lNode rNode dir : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar (if isProper then 2 else 1)))
      1 (.scalar 0)) 2 .nil) 3 (.ptr lNode)) 4 (.ptr rNode)) 5 (.ptr dir) =
    forkNodeRow isProper 0 none lNode rNode dir := by
  funext k; fin_cases k <;> simp [forkNodeRow, mkRow, optPtr]

private theorem leafNodeRow_empty_init :
    Function.update (Function.update (Function.update (fun _ : Fin 10 => Word.nil)
      0 (.scalar 0)) 1 (.scalar 0)) 2 .nil =
    leafNodeRow 0 none := by
  funext k; fin_cases k <;> simp [leafNodeRow, mkRow, optPtr]

private theorem trace_end_card_le {M' : PointerMachine} {a b : M'.State} {k p : ℕ}
    (tr : Trace M' a b k p) : b.heap.keys.card ≤ p := by
  induction tr with
  | refl _ => exact le_rfl
  | step _ _ ih => exact ih.trans (le_max_right ..)
  | weaken _ _ hp ih => exact ih.trans hp

/-! ### Phase 1: `joinPrepCode` (Unpack Headers, Link BaseLists, Free Old RCs, Clear RootVis) -/

def joinPrepA (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    rClear (sNil M),
    rClear (tNil M),
    rRead (topPub M 0) 0 (tA0 M),
    rRead (topPub M 0) 1 (tS0 M),
    rRead (topPub M 0) 2 (tA2 M),
    rRead (topPub M 0) 3 (tA3 M),
    rRead (topPub M 1) 0 (tA1 M),
    rRead (topPub M 1) 1 (tS1 M),
    rRead (topPub M 1) 2 (tA4 M),
    rRead (topPub M 1) 3 (tA5 M),
    rWrite (tA3 M) 9 (tA4 M),
    rFree (topPub M 0),
    rFree (topPub M 1),
    rAlloc (tS2 M),
    rWrite (tS2 M) 2 (tA2 M),
    rWrite (tS2 M) 3 (tA5 M)
  ]

def joinPrepB (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    freeSpine 1 (tA0 M) (tA6 M) (sNil M),
    freeSpine 1 (tA1 M) (tA6 M) (sNil M),
    rRead (tS0 M) 2 (tA0 M),
    (clearRootVisCode M).bank 4,
    rRead (tS1 M) 2 (tA0 M),
    (clearRootVisCode M).bank 4
  ]

def joinPrepCode (M : PhysMerger) : Routine (TopRegs M) 10 :=
  Routine.seq (sNil M) (joinPrepA M) (joinPrepB M)

private theorem joinPrepA_runs (M : PhysMerger) {d : Directory}
    {r1 r2 : ℕ} {h1 h2 : Point → ℕ} {H1 S1 H2 S2 : Finset Point}
    {w1 w2 phi1 phi2 : ℕ} {own1 own2 frame : Rows 10}
    (st1 : BlockState M d r1 h1 H1 S1 w1 phi1 own1)
    (st2 : BlockState M d r2 h2 H2 S2 w2 phi2 own2)
    (hdis12 : own1.Disjoint own2) (hdis1F : own1.Disjoint frame) (hdis2F : own2.Disjoint frame)
    {s : Store (TopRegs M) 10}
    (hheap : s.heap = own1 ∪ own2 ∪ frame)
    (hr0 : s.reg (topPub M 0) = .ptr r1) (hr1 : s.reg (topPub M 1) = .ptr r2) :
    let lastE1 := st1.bs.getLast st1.hBsNe
    let tailRow1 := baseRow lastE1.2
      (if st1.live st1.blTail then some (d.base lastE1.2) else none) (st1.live st1.blTail)
      (decide (∃ q ∈ UpperChain S1, st1.tree.handleOf q = st1.blTail))
      ((st1.rcCells.find? (fun cp => st1.tree.handleOf cp.2 == st1.blTail)).map Prod.fst)
      ((st1.leafMap st1.blTail).map Prod.fst) ((st1.leafMap st1.blTail).map Prod.snd)
      (st1.topIn st1.blTail) (some st2.blHead)
    let b1Link := st1.baseRows.insert st1.blTail tailRow1
    let baseRows0 := b1Link ∪ st2.baseRows
    ∃ (t : Store (TopRegs M) 10) (newRoot : ℕ),
      let rootRow0 := mkRow .nil .nil (.ptr st1.blHead) (.ptr st2.blTail) .nil .nil .nil .nil .nil .nil
      let rootH : Rows 10 := (∅ : Rows 10).insert newRoot rootRow0
      (joinPrepA M).Runs s t 31 s.size ∧
      t.size ≤ s.size ∧
      t.heap = st1.rcRows ∪ (st2.rcRows ∪ (st1.treeHeap ∪ st2.treeHeap ∪ baseRows0 ∪ (rootH ∪ frame))) ∧
      rootH.Disjoint st1.rcRows ∧ rootH.Disjoint st2.rcRows ∧
      rootH.Disjoint baseRows0 ∧ rootH.Disjoint st1.treeHeap ∧
      rootH.Disjoint st2.treeHeap ∧ rootH.Disjoint frame ∧
      t.reg (tA0 M) = optPtr st1.rcHead ∧
      t.reg (tA1 M) = optPtr st2.rcHead ∧
      t.reg (tS0 M) = .ptr st1.treeRoot ∧
      t.reg (tS1 M) = .ptr st2.treeRoot ∧
      t.reg (tS2 M) = .ptr newRoot ∧
      t.reg (sNil M) = .nil ∧
      t.reg (tNil M) = .nil := by
  intro lastE1 tailRow1 b1Link baseRows0
  have hr1In1 : r1 ∈ own1 := by rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inl rfl)
  have hr2In2 : r2 ∈ own2 := by rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inl rfl)
  have hr1NeR2 : r1 ≠ r2 := fun eq => hdis12 r1 hr1In1 (eq ▸ hr2In2)
  have hrc1In1 : ∀ k, k ∈ st1.rcRows → k ∈ own1 := fun k hk => by
    rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk)))))
  have hb1In1 : ∀ k, k ∈ st1.baseRows → k ∈ own1 := fun k hk => by
    rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk)))))
  have ht1In1 : ∀ k, k ∈ st1.treeHeap → k ∈ own1 := fun k hk => by
    rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hk)))
  have hrc2In2 : ∀ k, k ∈ st2.rcRows → k ∈ own2 := fun k hk => by
    rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk)))))
  have hb2In2 : ∀ k, k ∈ st2.baseRows → k ∈ own2 := fun k hk => by
    rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk)))))
  have ht2In2 : ∀ k, k ∈ st2.treeHeap → k ∈ own2 := fun k hk => by
    rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hk)))
  have hdisT1B2 : st1.treeHeap.Disjoint st2.baseRows := fun k a b => hdis12 k (ht1In1 k a) (hb2In2 k b)
  have hdisB1T2 : st1.baseRows.Disjoint st2.treeHeap := fun k a b => hdis12 k (hb1In1 k a) (ht2In2 k b)
  have hdisB1R2 : st1.baseRows.Disjoint st2.rcRows := fun k a b => hdis12 k (hb1In1 k a) (hrc2In2 k b)
  set hdr1 := headerRow st1.rcHead st1.treeRoot st1.blHead st1.blTail
  set hdr2 := headerRow st2.rcHead st2.treeRoot st2.blHead st2.blTail
  have hlkR1 : s.heap.lookup r1 = some hdr1 := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hr1In1)), Finmap.lookup_union_left hr1In1]
    conv_lhs => rw [st1.hOwnedEq]; exact Finmap.lookup_insert _
  have hlkR2 : s.heap.lookup r2 = some hdr2 := by
    have hn1 : r2 ∉ own1 := fun m => hdis12 r2 m hr2In2
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr2In2)), Finmap.lookup_union_right hn1]
    conv_lhs => rw [st2.hOwnedEq]; exact Finmap.lookup_insert _
  have hlastMem1 : lastE1 ∈ st1.bs := List.getLast_mem st1.hBsNe
  have hlast1Fst : lastE1.1 = st1.blTail := st1.hBlTail
  set tailRow0 := baseRow lastE1.2
    (if st1.live st1.blTail then some (d.base lastE1.2) else none) (st1.live st1.blTail)
    (decide (∃ q ∈ UpperChain S1, st1.tree.handleOf q = st1.blTail))
    ((st1.rcCells.find? (fun cp => st1.tree.handleOf cp.2 == st1.blTail)).map Prod.fst)
    ((st1.leafMap st1.blTail).map Prod.fst) ((st1.leafMap st1.blTail).map Prod.snd)
    (st1.topIn st1.blTail) (nextInList st1.bs st1.blTail)
  have hlast1LkB : st1.baseRows.lookup st1.blTail = some tailRow0 := by
    have h := st1.hBaseTable.2.2 lastE1 hlastMem1
    rwa [hlast1Fst] at h
  have htailInB1 : st1.blTail ∈ st1.baseRows := Finmap.mem_of_lookup_eq_some hlast1LkB
  have htailNeR1 : st1.blTail ≠ r1 := fun eq => by
    have hmem : st1.blTail ∈ st1.rcRows ∪ st1.baseRows ∪ st1.treeHeap :=
      Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr htailInB1)))
    exact st1.hRootNotIn (by convert hmem using 1; exact eq.symm)
  have hlkTail : s.heap.lookup st1.blTail = some tailRow0 := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (hb1In1 _ htailInB1))),
      Finmap.lookup_union_left (hb1In1 _ htailInB1)]
    conv_lhs => arg 2; rw [st1.hOwnedEq]
    rw [Finmap.lookup_insert_of_ne _ htailNeR1,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr htailInB1)),
      Finmap.lookup_union_right (fun m => st1.hDisBR _ htailInB1 m)]
    exact hlast1LkB
  have htailRow1Eq : Function.update tailRow0 9 (.ptr st2.blHead) = tailRow1 := by
    simpa [tailRow0, tailRow1, optPtr] using baseRow_upd9 lastE1.2
      (if st1.live st1.blTail then some (d.base lastE1.2) else none) (st1.live st1.blTail)
      (decide (∃ q ∈ UpperChain S1, st1.tree.handleOf q = st1.blTail))
      ((st1.rcCells.find? (fun cp => st1.tree.handleOf cp.2 == st1.blTail)).map Prod.fst)
      ((st1.leafMap st1.blTail).map Prod.fst) ((st1.leafMap st1.blTail).map Prod.snd)
      (st1.topIn st1.blTail) (nextInList st1.bs st1.blTail) (some st2.blHead)
  have hb1LinkKeys : b1Link.keys = st1.baseRows.keys := by
    rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr htailInB1)]
  have hdisT1B1L : st1.treeHeap.Disjoint b1Link := fun k a b =>
    st1.hDisTB k a (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr b))
  have hdisB1LT2 : b1Link.Disjoint st2.treeHeap := fun k a b =>
    hdisB1T2 k (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr a)) b
  -- Steps 1–10
  have q1 := rClear_runs s (sNil M); let s1 := s.put (sNil M) .nil
  have q2 := rClear_runs s1 (tNil M); let s2 := s1.put (tNil M) .nil
  have q3 := rRead_runs s2 (topPub M 0) 0 (tA0 M) (by simp [s2, s1, Store.put, hr0]) hlkR1
  let s3 := s2.put (tA0 M) (optPtr st1.rcHead)
  have hq3 : s2.put (tA0 M) (hdr1 0) = s3 := by simp [s3, hdr1, headerRow, mkRow]
  rw [hq3] at q3
  have q4 := rRead_runs s3 (topPub M 0) 1 (tS0 M) (by simp [s3, s2, s1, Store.put, hr0]) hlkR1
  let s4 := s3.put (tS0 M) (.ptr st1.treeRoot)
  have hq4 : s3.put (tS0 M) (hdr1 1) = s4 := by simp [s4, hdr1, headerRow, mkRow]
  rw [hq4] at q4
  have q5 := rRead_runs s4 (topPub M 0) 2 (tA2 M) (by simp [s4, s3, s2, s1, Store.put, hr0]) hlkR1
  let s5 := s4.put (tA2 M) (.ptr st1.blHead)
  have hq5 : s4.put (tA2 M) (hdr1 2) = s5 := by simp [s5, hdr1, headerRow, mkRow]
  rw [hq5] at q5
  have q6 := rRead_runs s5 (topPub M 0) 3 (tA3 M) (by simp [s5, s4, s3, s2, s1, Store.put, hr0]) hlkR1
  let s6 := s5.put (tA3 M) (.ptr st1.blTail)
  have hq6 : s5.put (tA3 M) (hdr1 3) = s6 := by simp [s6, hdr1, headerRow, mkRow]
  rw [hq6] at q6
  have q7 := rRead_runs s6 (topPub M 1) 0 (tA1 M) (by simp [s6, s5, s4, s3, s2, s1, Store.put, hr1]) hlkR2
  let s7 := s6.put (tA1 M) (optPtr st2.rcHead)
  have hq7 : s6.put (tA1 M) (hdr2 0) = s7 := by simp [s7, hdr2, headerRow, mkRow]
  rw [hq7] at q7
  have q8 := rRead_runs s7 (topPub M 1) 1 (tS1 M) (by simp [s7, s6, s5, s4, s3, s2, s1, Store.put, hr1]) hlkR2
  let s8 := s7.put (tS1 M) (.ptr st2.treeRoot)
  have hq8 : s7.put (tS1 M) (hdr2 1) = s8 := by simp [s8, hdr2, headerRow, mkRow]
  rw [hq8] at q8
  have q9 := rRead_runs s8 (topPub M 1) 2 (tA4 M) (by simp [s8, s7, s6, s5, s4, s3, s2, s1, Store.put, hr1]) hlkR2
  let s9 := s8.put (tA4 M) (.ptr st2.blHead)
  have hq9 : s8.put (tA4 M) (hdr2 2) = s9 := by simp [s9, hdr2, headerRow, mkRow]
  rw [hq9] at q9
  have q10 := rRead_runs s9 (topPub M 1) 3 (tA5 M) (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put, hr1]) hlkR2
  let s10 := s9.put (tA5 M) (.ptr st2.blTail)
  have hq10 : s9.put (tA5 M) (hdr2 3) = s10 := by simp [s10, hdr2, headerRow, mkRow]
  rw [hq10] at q10
  -- Steps 11–13
  have q11 := rWrite_runs s10 (tA3 M) 9 (tA4 M) (by simp [s10, s9, s8, s7, s6, Store.put]) hlkTail
  let s11 : Store (TopRegs M) 10 := ⟨s10.reg, s.heap.insert st1.blTail tailRow1⟩
  have hq11 : (⟨s10.reg, s10.heap.insert st1.blTail (Function.update tailRow0 9 (s10.reg (tA4 M)))⟩ : Store (TopRegs M) 10) = s11 := by
    have hA4 : s10.reg (tA4 M) = .ptr st2.blHead := by simp [s10, s9, Store.put]
    have hs10H : s10.heap = s.heap := rfl
    rw [hA4, htailRow1Eq, hs10H]
  rw [hq11] at q11
  have hs11Sz : s11.size = s.size := by
    change (s.heap.insert st1.blTail tailRow1).keys.card = s.heap.keys.card
    rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkTail))]
  have hr1In11 : r1 ∈ s11.heap := Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some hlkR1))
  have q12 := rFree_runs s11 (topPub M 0) (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put, hr0]) hr1In11
  let s12 : Store (TopRegs M) 10 := ⟨s10.reg, s11.heap.erase r1⟩
  have hr2In12 : r2 ∈ s12.heap :=
    Finmap.mem_erase.mpr ⟨hr1NeR2.symm, Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some hlkR2))⟩
  have q13 := rFree_runs s12 (topPub M 1) (by simp [s12, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put, hr1]) hr2In12
  let s13 : Store (TopRegs M) 10 := ⟨s10.reg, s12.heap.erase r2⟩
  have hs13Heap : s13.heap = st1.rcRows ∪ st2.rcRows ∪ baseRows0 ∪ st1.treeHeap ∪ st2.treeHeap ∪ frame := by
    change ((s.heap.insert st1.blTail tailRow1).erase r1).erase r2 = _
    rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases hk2 : k = r2
    · rw [hk2, Finmap.lookup_erase]
      have hn : r2 ∉ st1.rcRows ∪ st2.rcRows ∪ baseRows0 ∪ st1.treeHeap ∪ st2.treeHeap ∪ frame := fun m => by
        simp only [baseRows0, Finmap.mem_union] at m
        rcases m with (((((h | h) | (h | h)) | h) | h) | h)
        · exact hdis12 r2 (hrc1In1 r2 h) hr2In2
        · exact st2.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h))))
        · exact hdis12 r2 (hb1In1 r2 (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr h))) hr2In2
        · exact st2.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h))))
        · exact hdis12 r2 (ht1In1 r2 h) hr2In2
        · exact st2.hRootNotIn (Finmap.mem_union.mpr (.inr h))
        · exact hdis2F r2 hr2In2 h
      exact (Finmap.lookup_eq_none.mpr hn).symm
    rw [Finmap.lookup_erase_ne hk2]
    by_cases hk1 : k = r1
    · rw [hk1, Finmap.lookup_erase]
      have hn : r1 ∉ st1.rcRows ∪ st2.rcRows ∪ baseRows0 ∪ st1.treeHeap ∪ st2.treeHeap ∪ frame := fun m => by
        simp only [baseRows0, Finmap.mem_union] at m
        rcases m with (((((h | h) | (h | h)) | h) | h) | h)
        · exact st1.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h))))
        · exact hdis12 r1 hr1In1 (hrc2In2 r1 h)
        · exact st1.hRootNotIn (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr h))))))
        · exact hdis12 r1 hr1In1 (hb2In2 r1 h)
        · exact st1.hRootNotIn (Finmap.mem_union.mpr (.inr h))
        · exact hdis12 r1 hr1In1 (ht2In2 r1 h)
        · exact hdis1F r1 hr1In1 h
      exact (Finmap.lookup_eq_none.mpr hn).symm
    rw [Finmap.lookup_erase_ne hk1]
    by_cases hkt : k = st1.blTail
    · subst hkt
      have hnR1 : st1.blTail ∉ st1.rcRows := fun m => st1.hDisBR _ htailInB1 m
      have hnR2 : st1.blTail ∉ st2.rcRows := fun m => hdisB1R2 _ htailInB1 m
      have hInBL : st1.blTail ∈ b1Link := Finmap.mem_insert.mpr (.inl rfl)
      simp [baseRows0, Finmap.lookup_union_left, Finmap.lookup_union_right, hnR1, hnR2, hInBL, b1Link]
    rw [Finmap.lookup_insert_of_ne _ hkt]
    by_cases hR1 : k ∈ st1.rcRows
    · have h1 := hrc1In1 k hR1
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
      conv_lhs => rw [st1.hOwnedEq]
      simp [Finmap.lookup_insert_of_ne _ hk1, Finmap.lookup_union_left, hR1]
    by_cases hR2 : k ∈ st2.rcRows
    · have h2 := hrc2In2 k hR2
      have hn1 : k ∉ own1 := fun m => hdis12 k m h2
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right hn1]
      conv_lhs => rw [st2.hOwnedEq]
      simp [Finmap.lookup_insert_of_ne _ hk2, Finmap.lookup_union_left, Finmap.lookup_union_right, hR1, hR2]
    by_cases hB1 : k ∈ st1.baseRows
    · have h1 := hb1In1 k hB1
      have hBL : k ∈ b1Link := Finmap.mem_insert.mpr (.inr hB1)
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
      conv_lhs => rw [st1.hOwnedEq]
      simp [baseRows0, Finmap.lookup_insert_of_ne _ hk1, Finmap.lookup_union_left, Finmap.lookup_union_right,
        hR1, hR2, hB1, hBL, b1Link, Finmap.lookup_insert_of_ne _ hkt]
    have hnBL : k ∉ b1Link := fun m => (Finmap.mem_insert.mp m).elim hkt hB1
    by_cases hB2 : k ∈ st2.baseRows
    · have h2 := hb2In2 k hB2
      have hn1 : k ∉ own1 := fun m => hdis12 k m h2
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right hn1]
      conv_lhs => rw [st2.hOwnedEq]
      simp [baseRows0, Finmap.lookup_insert_of_ne _ hk2, Finmap.lookup_union_left, Finmap.lookup_union_right,
        hR1, hR2, hnBL, hB2]
    by_cases hT1 : k ∈ st1.treeHeap
    · have h1 := ht1In1 k hT1
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
      conv_lhs => rw [st1.hOwnedEq]
      simp [baseRows0, Finmap.lookup_insert_of_ne _ hk1, Finmap.lookup_union_left, Finmap.lookup_union_right,
        hR1, hR2, hB1, hnBL, hB2, hT1]
    by_cases hT2 : k ∈ st2.treeHeap
    · have h2 := ht2In2 k hT2
      have hn1 : k ∉ own1 := fun m => hdis12 k m h2
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right hn1]
      conv_lhs => rw [st2.hOwnedEq]
      simp [baseRows0, Finmap.lookup_insert_of_ne _ hk2, Finmap.lookup_union_left, Finmap.lookup_union_right,
        hR1, hR2, hnBL, hB2, hT1, hT2]
    have hn1 : k ∉ own1 := by
      rw [st1.hOwnedEq]; intro m
      rcases Finmap.mem_insert.mp m with eq | m1
      · exact hk1 eq
      · rcases Finmap.mem_union.mp m1 with m2 | hT
        · rcases Finmap.mem_union.mp m2 with hR | hB
          · exact hR1 hR
          · exact hB1 hB
        · exact hT1 hT
    have hn2 : k ∉ own2 := by
      rw [st2.hOwnedEq]; intro m
      rcases Finmap.mem_insert.mp m with eq | m1
      · exact hk2 eq
      · rcases Finmap.mem_union.mp m1 with m2 | hT
        · rcases Finmap.mem_union.mp m2 with hR | hB
          · exact hR2 hR
          · exact hB2 hB
        · exact hT2 hT
    simp [baseRows0, Finmap.lookup_union_right, hn1, hn2, hR1, hR2, hnBL, hB2, hT1, hT2]
  have hs12Sz : s12.size + 1 = s.size := by
    have h1 : s12.size + 1 = s11.size := keys_erase_card_of_mem (Finmap.mem_keys.mpr hr1In11)
    omega
  have hs13Sz : s13.size + 2 = s.size := by
    have h1 : s13.size + 1 = s12.size := keys_erase_card_of_mem (Finmap.mem_keys.mpr hr2In12)
    omega
  -- Steps 14–16
  have q14 := rAlloc_runs s13 (tS2 M)
  let newRoot := s13.heap.keys.sup Nat.succ
  have hnewFresh : newRoot ∉ s13.heap := fun m => fresh_notMem s13.heap (Finmap.mem_keys.mpr m)
  let s14 : Store (TopRegs M) 10 :=
    ⟨Function.update s13.reg (tS2 M) (.ptr newRoot), s13.heap.insert newRoot (fun _ => .nil)⟩
  have hs14Sz : s14.size = s13.size + 1 := by
    change (s13.heap.insert newRoot _).keys.card = s13.heap.keys.card + 1
    rw [keys_insert_card_of_notMem _ (fun m => hnewFresh (Finmap.mem_keys.mp m))]
  have q15 := rWrite_runs s14 (tS2 M) 2 (tA2 M) (by simp [s14]) (Finmap.lookup_insert _)
  let rRow1 := Function.update (fun _ : Fin 10 => Word.nil) 2 (.ptr st1.blHead)
  let s15 : Store (TopRegs M) 10 := ⟨s14.reg, s13.heap.insert newRoot rRow1⟩
  have hq15 : (⟨s14.reg, s14.heap.insert newRoot (Function.update (fun _ => .nil) 2 (s14.reg (tA2 M)))⟩ : Store (TopRegs M) 10) = s15 := by
    have hA2 : s14.reg (tA2 M) = .ptr st1.blHead := by simp [s14, s13, s10, s9, s8, s7, s6, s5, Store.put]
    rw [hA2]; simp [s15, rRow1, s14]
  rw [hq15] at q15
  have hs15Sz : s15.size = s13.size + 1 := by
    change (s13.heap.insert newRoot _).keys.card = s13.heap.keys.card + 1
    rw [keys_insert_card_of_notMem _ (fun m => hnewFresh (Finmap.mem_keys.mp m))]
  have q16 := rWrite_runs s15 (tS2 M) 3 (tA5 M) (by simp [s15, s14]) (Finmap.lookup_insert _)
  let rootRow0 := mkRow .nil .nil (.ptr st1.blHead) (.ptr st2.blTail) .nil .nil .nil .nil .nil .nil
  let rootH : Rows 10 := (∅ : Rows 10).insert newRoot rootRow0
  let s16 : Store (TopRegs M) 10 := ⟨s14.reg, s13.heap.insert newRoot rootRow0⟩
  have hq16 : (⟨s15.reg, s15.heap.insert newRoot (Function.update rRow1 3 (s15.reg (tA5 M)))⟩ : Store (TopRegs M) 10) = s16 := by
    have hA5 : s15.reg (tA5 M) = .ptr st2.blTail := by simp [s15, s14, s13, s10, Store.put]
    have hEq : Function.update rRow1 3 (.ptr st2.blTail) = rootRow0 := headerRow_upd23 st1.blHead st2.blTail
    rw [hA5, hEq]; simp [s16, s15]
  rw [hq16] at q16
  have hs16Sz : s16.size ≤ s.size := by
    have h1 : s16.size = s13.size + 1 := by
      change (s13.heap.insert newRoot _).keys.card = s13.heap.keys.card + 1
      rw [keys_insert_card_of_notMem _ (fun m => hnewFresh (Finmap.mem_keys.mp m))]
    omega
  have hdisRootAll : rootH.Disjoint s13.heap := fun k h1 h2 => by
    have hk : k = newRoot := by
      rcases Finmap.mem_insert.mp h1 with rfl | h0
      · rfl
      · exact (Finmap.notMem_empty h0).elim
    exact hnewFresh (hk ▸ h2)
  have hdisRootR1 : rootH.Disjoint st1.rcRows := fun k a b =>
    hdisRootAll k a (by rw [hs13Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl b))))))))))
  have hdisRootR2 : rootH.Disjoint st2.rcRows := fun k a b =>
    hdisRootAll k a (by rw [hs13Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))))))
  have hdisRootB12 : rootH.Disjoint baseRows0 := fun k a b =>
    hdisRootAll k a (by rw [hs13Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))))
  have hdisRootT1 : rootH.Disjoint st1.treeHeap := fun k a b =>
    hdisRootAll k a (by rw [hs13Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))
  have hdisRootT2 : rootH.Disjoint st2.treeHeap := fun k a b =>
    hdisRootAll k a (by rw [hs13Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))
  have hdisRootF : rootH.Disjoint frame := fun k a b =>
    hdisRootAll k a (by rw [hs13Heap]; exact Finmap.mem_union.mpr (.inr b))
  have hs16Heap : s16.heap = st1.rcRows ∪ (st2.rcRows ∪ (st1.treeHeap ∪ st2.treeHeap ∪ baseRows0 ∪ (rootH ∪ frame))) := by
    change s13.heap.insert newRoot rootRow0 = _
    rw [hs13Heap]; apply Finmap.ext_lookup; intro k
    by_cases hk : k = newRoot
    · subst hk
      have hn13 : newRoot ∉ st1.rcRows ∪ st2.rcRows ∪ baseRows0 ∪ st1.treeHeap ∪ st2.treeHeap ∪ frame :=
        hs13Heap ▸ hnewFresh
      simp only [Finmap.mem_union, not_or] at hn13
      have hInR : newRoot ∈ rootH := Finmap.mem_insert.mpr (.inl rfl)
      simp [rootH, Finmap.lookup_union_left, Finmap.lookup_union_right,
        hn13.1.1.1.1.1, hn13.1.1.1.1.2, hn13.1.1.1.2, hn13.1.1.2, hn13.1.2, hInR]
    rw [Finmap.lookup_insert_of_ne _ hk]
    have hnRoot : k ∉ rootH := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
    by_cases hR1 : k ∈ st1.rcRows
    · simp [Finmap.lookup_union_left, hR1]
    by_cases hR2 : k ∈ st2.rcRows
    · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hR1, hR2]
    by_cases hT1 : k ∈ st1.treeHeap
    · have hnB : k ∉ baseRows0 := fun m => (Finmap.mem_union.mp m).elim (hdisT1B1L k hT1) (hdisT1B2 k hT1)
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hR1, hR2, hT1, hnB]
    by_cases hT2 : k ∈ st2.treeHeap
    · have hnB : k ∉ baseRows0 := fun m => (Finmap.mem_union.mp m).elim (fun m' => hdisB1LT2 k m' hT2) (st2.hDisTB k hT2)
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hR1, hR2, hT1, hT2, hnB]
    by_cases hB : k ∈ baseRows0
    · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hR1, hR2, hT1, hT2, hB]
    · simp [Finmap.lookup_union_right, hR1, hR2, hT1, hT2, hB, hnRoot]
  have hs1S : s1.size ≤ s.size := le_rfl
  have hs11S : s11.size ≤ s.size := by omega
  have hs12S : s12.size ≤ s.size := by omega
  have hs13S : s13.size + 1 ≤ s.size := by omega
  have hs14S : s14.size ≤ s.size := by omega
  have hs15S : s15.size ≤ s.size := by omega
  have hRun :=
    seqList_cons_le (sNil M) (q1.mono le_rfl le_rfl) (seqList_cons_le (sNil M) (q2.mono le_rfl hs1S)
    (seqList_cons_le (sNil M) (q3.mono le_rfl hs1S) (seqList_cons_le (sNil M) (q4.mono le_rfl hs1S)
    (seqList_cons_le (sNil M) (q5.mono le_rfl hs1S) (seqList_cons_le (sNil M) (q6.mono le_rfl hs1S)
    (seqList_cons_le (sNil M) (q7.mono le_rfl hs1S) (seqList_cons_le (sNil M) (q8.mono le_rfl hs1S)
    (seqList_cons_le (sNil M) (q9.mono le_rfl hs1S) (seqList_cons_le (sNil M) (q10.mono le_rfl hs1S)
    (seqList_cons_le (sNil M) (q11.mono le_rfl hs1S) (seqList_cons_le (sNil M) (q12.mono le_rfl hs11S)
    (seqList_cons_le (sNil M) (q13.mono le_rfl hs12S) (seqList_cons_le (sNil M) (q14.mono le_rfl hs13S)
    (seqList_pair_le (sNil M) (q15.mono le_rfl hs14S) (q16.mono le_rfl hs15S)))))))))))))))
  exact ⟨s16, newRoot, hRun, hs16Sz, hs16Heap,
    hdisRootR1, hdisRootR2, hdisRootB12, hdisRootT1, hdisRootT2, hdisRootF,
    by simp [s16, s14, s13, s10, s9, s8, s7, s6, s5, s4, s3, Store.put],
    by simp [s16, s14, s13, s10, s9, s8, s7, Store.put],
    by simp [s16, s14, s13, s10, s9, s8, s7, s6, s5, s4, Store.put],
    by simp [s16, s14, s13, s10, s9, s8, Store.put],
    by simp [s16, s14],
    by simp [s16, s14, s13, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.put],
    by simp [s16, s14, s13, s10, s9, s8, s7, s6, s5, s4, s3, s2, Store.put]⟩

private theorem joinPrep_runs (M : PhysMerger) {d : Directory}
    {r1 r2 : ℕ} {h1 h2 : Point → ℕ} {H1 S1 H2 S2 : Finset Point}
    {w1 w2 phi1 phi2 : ℕ} {own1 own2 frame : Rows 10}
    (st1 : BlockState M d r1 h1 H1 S1 w1 phi1 own1)
    (st2 : BlockState M d r2 h2 H2 S2 w2 phi2 own2)
    (hdis12 : own1.Disjoint own2) (hdis1F : own1.Disjoint frame) (hdis2F : own2.Disjoint frame)
    {s : Store (TopRegs M) 10}
    (hheap : s.heap = own1 ∪ own2 ∪ frame)
    (hr0 : s.reg (topPub M 0) = .ptr r1) (hr1 : s.reg (topPub M 1) = .ptr r2) :
    let live := fun x => if x ∈ st1.baseRows then st1.live x else st2.live x
    let leaf12 := fun x => if x ∈ st1.tree.addrs then st1.leafMap x else st2.leafMap x
    let top12 := fun x => if x ∈ st1.tree.addrs then st1.topIn x else st2.topIn x
    ∃ (t : Store (TopRegs M) 10) (newRoot : ℕ) (baseRows12 : Rows 10) (wPrep : ℕ),
      (joinPrepCode M).Runs s t wPrep s.size ∧
      wPrep ≤ 20 * (w1 + w2) + 80 ∧
      let rootRow0 := mkRow .nil .nil (.ptr st1.blHead) (.ptr st2.blTail) .nil .nil .nil .nil .nil .nil
      let rootH : Rows 10 := (∅ : Rows 10).insert newRoot rootRow0
      t.heap = st1.treeHeap ∪ st2.treeHeap ∪ baseRows12 ∪ (rootH ∪ frame) ∧
      st1.treeHeap.Disjoint st2.treeHeap ∧
      st1.treeHeap.Disjoint baseRows12 ∧ st2.treeHeap.Disjoint baseRows12 ∧
      st1.treeHeap.Disjoint (rootH ∪ frame) ∧ st2.treeHeap.Disjoint (rootH ∪ frame) ∧
      baseRows12.Disjoint (rootH ∪ frame) ∧ rootH.Disjoint frame ∧
      baseRows12.keys = st1.baseRows.keys ∪ st2.baseRows.keys ∧
      BaseTable d live (fun _ => false) (fun _ => none) leaf12 top12 (st1.bs ++ st2.bs) baseRows12 ∧
      t.reg (tS0 M) = .ptr st1.treeRoot ∧
      t.reg (tS1 M) = .ptr st2.treeRoot ∧
      t.reg (tS2 M) = .ptr newRoot ∧
      t.reg (sNil M) = .nil ∧
      t.reg (tNil M) = .nil := by
  intro live leaf12 top12
  have hrc1In1 : ∀ k, k ∈ st1.rcRows → k ∈ own1 := fun k hk => by
    rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk)))))
  have hb1In1 : ∀ k, k ∈ st1.baseRows → k ∈ own1 := fun k hk => by
    rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk)))))
  have ht1In1 : ∀ k, k ∈ st1.treeHeap → k ∈ own1 := fun k hk => by
    rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hk)))
  have hrc2In2 : ∀ k, k ∈ st2.rcRows → k ∈ own2 := fun k hk => by
    rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk)))))
  have hb2In2 : ∀ k, k ∈ st2.baseRows → k ∈ own2 := fun k hk => by
    rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hk)))))
  have ht2In2 : ∀ k, k ∈ st2.treeHeap → k ∈ own2 := fun k hk => by
    rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hk)))
  have hdisT1T2 : st1.treeHeap.Disjoint st2.treeHeap := fun k a b => hdis12 k (ht1In1 k a) (ht2In2 k b)
  have hdisT1B2 : st1.treeHeap.Disjoint st2.baseRows := fun k a b => hdis12 k (ht1In1 k a) (hb2In2 k b)
  have hdisT1R2 : st1.treeHeap.Disjoint st2.rcRows := fun k a b => hdis12 k (ht1In1 k a) (hrc2In2 k b)
  have hdisB1T2 : st1.baseRows.Disjoint st2.treeHeap := fun k a b => hdis12 k (hb1In1 k a) (ht2In2 k b)
  have hdisB1B2 : st1.baseRows.Disjoint st2.baseRows := fun k a b => hdis12 k (hb1In1 k a) (hb2In2 k b)
  have hdisB1R2 : st1.baseRows.Disjoint st2.rcRows := fun k a b => hdis12 k (hb1In1 k a) (hrc2In2 k b)
  have hdisR1T2 : st1.rcRows.Disjoint st2.treeHeap := fun k a b => hdis12 k (hrc1In1 k a) (ht2In2 k b)
  have hdisR1B2 : st1.rcRows.Disjoint st2.baseRows := fun k a b => hdis12 k (hrc1In1 k a) (hb2In2 k b)
  have hdisR1R2 : st1.rcRows.Disjoint st2.rcRows := fun k a b => hdis12 k (hrc1In1 k a) (hrc2In2 k b)
  have hdisT1F : st1.treeHeap.Disjoint frame := fun k a b => hdis1F k (ht1In1 k a) b
  have hdisT2F : st2.treeHeap.Disjoint frame := fun k a b => hdis2F k (ht2In2 k a) b
  have hdisB1F : st1.baseRows.Disjoint frame := fun k a b => hdis1F k (hb1In1 k a) b
  have hdisB2F : st2.baseRows.Disjoint frame := fun k a b => hdis2F k (hb2In2 k a) b
  have hdisR1F : st1.rcRows.Disjoint frame := fun k a b => hdis1F k (hrc1In1 k a) b
  have hdisR2F : st2.rcRows.Disjoint frame := fun k a b => hdis2F k (hrc2In2 k a) b
  -- Run Part A (unpack headers, link `bl1Tail`, free `r1, r2`, alloc `newRoot`)
  obtain ⟨s16, newRoot, qA, hs16Sz, hs16Heap,
      hdisRootR1, hdisRootR2, hdisRootB12, hdisRootT1, hdisRootT2, hdisRootF,
      hs16A0, hs16A1, hs16S0, hs16S1, hs16S2, hs16SNil, hs16TNil⟩ :=
    joinPrepA_runs M st1 st2 hdis12 hdis1F hdis2F hheap hr0 hr1
  set lastE1 := st1.bs.getLast st1.hBsNe
  have hlastMem1 : lastE1 ∈ st1.bs := List.getLast_mem st1.hBsNe
  have hlast1Fst : lastE1.1 = st1.blTail := st1.hBlTail
  have htailInB1 : st1.blTail ∈ st1.baseRows :=
    Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (hlast1Fst ▸ List.mem_map_of_mem hlastMem1))
  let tailRow1 := baseRow lastE1.2
    (if st1.live st1.blTail then some (d.base lastE1.2) else none) (st1.live st1.blTail)
    (decide (∃ q ∈ UpperChain S1, st1.tree.handleOf q = st1.blTail))
    ((st1.rcCells.find? (fun cp => st1.tree.handleOf cp.2 == st1.blTail)).map Prod.fst)
    ((st1.leafMap st1.blTail).map Prod.fst) ((st1.leafMap st1.blTail).map Prod.snd)
    (st1.topIn st1.blTail) (some st2.blHead)
  let b1Link := st1.baseRows.insert st1.blTail tailRow1
  have hb1LinkKeys : b1Link.keys = st1.baseRows.keys := by
    rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr htailInB1)]
  let baseRows0 := b1Link ∪ st2.baseRows
  let rootRow0 := mkRow .nil .nil (.ptr st1.blHead) (.ptr st2.blTail) .nil .nil .nil .nil .nil .nil
  let rootH : Rows 10 := (∅ : Rows 10).insert newRoot rootRow0
  let postRCFrame := st1.treeHeap ∪ st2.treeHeap ∪ baseRows0 ∪ (rootH ∪ frame)
  have hdisT1B1L : st1.treeHeap.Disjoint b1Link := fun k a b =>
    st1.hDisTB k a (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr b))
  have hdisB1LT2 : b1Link.Disjoint st2.treeHeap := fun k a b =>
    hdisB1T2 k (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr a)) b
  have hdisB1LR1 : b1Link.Disjoint st1.rcRows := fun k a b =>
    st1.hDisBR k (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr a)) b
  have hdisB1LR2 : b1Link.Disjoint st2.rcRows := fun k a b =>
    hdisB1R2 k (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr a)) b
  have hdisB1LF : b1Link.Disjoint frame := fun k a b =>
    hdisB1F k (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr a)) b
  -- Part B Step 1: free `st1.rcRows` via `freeSpine 1`
  have hdisR1Rest : st1.rcRows.Disjoint (st2.rcRows ∪ postRCFrame) := by
    refine rows_disjoint_union_right.mpr ⟨hdisR1R2,
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
        ⟨st1.hDisTR.symm, hdisR1T2⟩, rows_disjoint_union_right.mpr ⟨hdisB1LR1.symm, hdisR1B2⟩⟩,
      rows_disjoint_union_right.mpr ⟨hdisRootR1.symm, hdisR1F⟩⟩⟩
  have hrc1Keys := st1.hRcDll.keys_eq
  have hrc1Sp : Spine 1 st1.rcRows (s16.reg (tA0 M)) (st1.rcCells.map Prod.fst) := by
    rw [hs16A0]; exact st1.hRcDll.to_spine (fun _ _ _ => by simp [rootCellRow, mkRow])
  have hs16Heap' : s16.heap = st1.rcRows ∪ (st2.rcRows ∪ postRCFrame) := hs16Heap
  obtain ⟨s17, q17, hs17Heap, _, hs17Nil, hs17Pres⟩ :=
    freeSpine_runs 1 (tA0 M) (tA6 M) (sNil M)
      (by intro h; have := congrArg Fin.val h; simp [tA0, tA6, liftReg, cReg] at this)
      (by simp) (by simp) hs16Heap' hdisR1Rest hrc1Keys.1 hrc1Keys.2 hrc1Sp
  have hs17Sz : s17.size ≤ s.size := by
    have h1 : s17.size ≤ s16.size := by
      simp only [Store.size, hs17Heap, hs16Heap']
      rw [rows_union_card hdisR1Rest]; omega
    omega
  -- Part B Step 2: free `st2.rcRows` via `freeSpine 1`
  have hdisR2Rest : st2.rcRows.Disjoint postRCFrame :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr
      ⟨hdisT1R2.symm, st2.hDisTR.symm⟩, rows_disjoint_union_right.mpr ⟨hdisB1LR2.symm, st2.hDisBR.symm⟩⟩,
      rows_disjoint_union_right.mpr ⟨hdisRootR2.symm, hdisR2F⟩⟩
  have hrc2Keys := st2.hRcDll.keys_eq
  have hrc2Sp : Spine 1 st2.rcRows (s17.reg (tA1 M)) (st2.rcCells.map Prod.fst) := by
    have hA1 : s17.reg (tA1 M) = optPtr st2.rcHead := by
      rw [hs17Pres (tA1 M) (by intro h; have := congrArg Fin.val h; simp [tA1, tA0, liftReg, cReg] at this)
        (by intro h; have := congrArg Fin.val h; simp [tA1, tA6, liftReg, cReg] at this) (by simp), hs16A1]
    rw [hA1]; exact st2.hRcDll.to_spine (fun _ _ _ => by simp [rootCellRow, mkRow])
  obtain ⟨s18, q18, hs18Heap, _, hs18Nil, hs18Pres⟩ :=
    freeSpine_runs 1 (tA1 M) (tA6 M) (sNil M)
      (by intro h; have := congrArg Fin.val h; simp [tA1, tA6, liftReg, cReg] at this)
      (by simp) (by simp) hs17Heap hdisR2Rest hrc2Keys.1 hrc2Keys.2 hrc2Sp
  have hs18Sz : s18.size ≤ s.size := by
    have h1 : s18.size ≤ s17.size := by
      simp only [Store.size, hs18Heap, hs17Heap]
      rw [rows_union_card hdisR2Rest]; omega
    omega
  have hs18S0 : s18.reg (tS0 M) = .ptr st1.treeRoot := by
    rw [hs18Pres (tS0 M) (by simp) (by simp) (by simp), hs17Pres (tS0 M) (by simp) (by simp) (by simp), hs16S0]
  have hs18S1 : s18.reg (tS1 M) = .ptr st2.treeRoot := by
    rw [hs18Pres (tS1 M) (by simp) (by simp) (by simp), hs17Pres (tS1 M) (by simp) (by simp) (by simp), hs16S1]
  have hs18S2 : s18.reg (tS2 M) = .ptr newRoot := by
    rw [hs18Pres (tS2 M) (by simp) (by simp) (by simp), hs17Pres (tS2 M) (by simp) (by simp) (by simp), hs16S2]
  have hs18TNil : s18.reg (tNil M) = .nil := by
    rw [hs18Pres (tNil M) (by intro h; have := congrArg Fin.val h; simp [tNil, tA1, liftReg, cReg] at this)
      (by intro h; have := congrArg Fin.val h; simp [tNil, tA6, liftReg, cReg] at this) (by simp),
      hs17Pres (tNil M) (by intro h; have := congrArg Fin.val h; simp [tNil, tA0, liftReg, cReg] at this)
      (by intro h; have := congrArg Fin.val h; simp [tNil, tA6, liftReg, cReg] at this) (by simp), hs16TNil]
  -- Disjointness facts for `postRCFrame`
  have hdisT1B0 : st1.treeHeap.Disjoint baseRows0 := rows_disjoint_union_right.mpr ⟨hdisT1B1L, hdisT1B2⟩
  have hdisT2B0 : st2.treeHeap.Disjoint baseRows0 := rows_disjoint_union_right.mpr ⟨hdisB1LT2.symm, st2.hDisTB⟩
  have hdisT1RF : st1.treeHeap.Disjoint (rootH ∪ frame) := rows_disjoint_union_right.mpr ⟨hdisRootT1.symm, hdisT1F⟩
  have hdisT2RF : st2.treeHeap.Disjoint (rootH ∪ frame) := rows_disjoint_union_right.mpr ⟨hdisRootT2.symm, hdisT2F⟩
  have hdisB0RF : baseRows0.Disjoint (rootH ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨hdisRootB12.symm, rows_disjoint_union_left.mpr ⟨hdisB1LF, hdisB2F⟩⟩
  -- Part B Steps 3–4: `clearRootVisCode` on `t1`
  obtain ⟨t1Row, ht1Lk, ht12⟩ := treeRep_root_head_lookup st1.hTreeRep
  have ht1LkS18 : s18.heap.lookup st1.treeRoot = some t1Row := by
    rw [hs18Heap]
    have hIn : st1.treeRoot ∈ st1.treeHeap := Finmap.mem_of_lookup_eq_some ht1Lk
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hIn)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hIn)), Finmap.lookup_union_left hIn]; exact ht1Lk
  have q19 := rRead_runs s18 (tS0 M) 2 (tA0 M) hs18S0 ht1LkS18
  let s19 := s18.put (tA0 M) (optPtr st1.headOpt)
  have hq19 : s18.put (tA0 M) (t1Row 2) = s19 := by simp [s19, ht12]
  rw [hq19] at q19
  obtain ⟨as1, hnd1, hsub1, hpkt1⟩ := st1.hTreeRep.packet10 st1.hValid (intDir := nodeDir st1.tree) (fun _ _ => rfl)
  let cFr1 := st1.treeHeap ∪ st2.treeHeap ∪ (rootH ∪ frame)
  have hdisB0C1 : baseRows0.Disjoint cFr1 :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisT1B0.symm, hdisT2B0.symm⟩, hdisB0RF⟩
  have hpkt1C1 : Packet10 (nodeDir st1.tree) cFr1 (optPtr st1.headOpt) (UpperChain st1.tree.pts) as1 :=
    packet10_mono hpkt1 fun a ha => by
      have ha1 : a ∈ st1.treeHeap := Finmap.mem_keys.mp (hsub1 a ha)
      dsimp only [cFr1]
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl ha1)), Finmap.lookup_union_left ha1]
  obtain ⟨hndC1, hsndC1, hhdC1, hspC1⟩ := packet10_to_clearCells hpkt1C1 hnd1
  have hinBC1 : ∀ cb ∈ as1.zip ((UpperChain st1.tree.pts).map (nodeDir st1.tree).base), cb.2 ∈ baseRows0 := by
    intro cb hcb
    have hm : cb.2 ∈ (UpperChain st1.tree.pts).map (nodeDir st1.tree).base := hsndC1 ▸ List.mem_map_of_mem hcb
    obtain ⟨q, hqU, hqEq⟩ := List.mem_map.mp hm
    rw [← hqEq]
    have he : (st1.tree.handleOf q, q) ∈ st1.bs :=
      st1.hTreeSubBs _ (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU)))
    have hIn1 : st1.tree.handleOf q ∈ st1.baseRows :=
      Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he))
    exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr hIn1)))
  have hs19Heap : s19.base.heap = baseRows0 ∪ cFr1 := by
    have h19H : s19.base.heap = postRCFrame := hs18Heap
    rw [h19H]; dsimp only [postRCFrame, cFr1]; apply Finmap.ext_lookup; intro k
    by_cases hB : k ∈ baseRows0
    · have hn1 : k ∉ st1.treeHeap := fun m => hdisT1B0 k m hB
      have hn2 : k ∉ st2.treeHeap := fun m => hdisT2B0 k m hB
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, hn1, hn2]
    · by_cases h1 : k ∈ st1.treeHeap
      · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, h1]
      · by_cases h2 : k ∈ st2.treeHeap
        · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, h1, h2]
        · simp [Finmap.lookup_union_right, hB, h1, h2]
  obtain ⟨tb20, baseRows1, q20b, hheap20, hb1Keys, hb1Out, hb1In, hpres20⟩ :=
    clearRootVis_runs M hndC1 hspC1 hinBC1 hdisB0C1 hs19Heap
      (by simp [s19, Store.put, tA0, hhdC1])
      (by simp [s19, Store.put, hs18TNil])
  have q20 := bank4_runs q20b
  let s20 := tb20.extend s19.extra
  have hs19Sz : s19.size = s18.size := rfl
  have hs20Sz : s20.size ≤ s.size := by
    have h1 : s20.size = s19.size := by
      have h20H : s20.heap = baseRows1 ∪ cFr1 := hheap20
      have h19H : s19.heap = baseRows0 ∪ cFr1 := hs19Heap
      simp only [Store.size, h20H, h19H]
      rw [rows_union_card (fun k a b => hdisB0C1 k (Finmap.mem_keys.mp (hb1Keys ▸ Finmap.mem_keys.mpr a)) b),
        rows_union_card hdisB0C1, hb1Keys]
    omega
  -- Part B Steps 5–6: `clearRootVisCode` on `t2`
  have hdisB1C1 : baseRows1.Disjoint cFr1 := fun k a b =>
    hdisB0C1 k (Finmap.mem_keys.mp (hb1Keys ▸ Finmap.mem_keys.mpr a)) b
  obtain ⟨t2Row, ht2Lk, ht22⟩ := treeRep_root_head_lookup st2.hTreeRep
  have ht2LkS20 : s20.heap.lookup st2.treeRoot = some t2Row := by
    change tb20.heap.lookup st2.treeRoot = some t2Row
    rw [hheap20]
    have hIn : st2.treeRoot ∈ st2.treeHeap := Finmap.mem_of_lookup_eq_some ht2Lk
    have hInC : st2.treeRoot ∈ cFr1 := Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hIn)))
    have hnB : st2.treeRoot ∉ baseRows1 := fun m => hdisB1C1 _ m hInC
    have hnT1 : st2.treeRoot ∉ st1.treeHeap := fun m => hdisT1T2 _ m hIn
    rw [Finmap.lookup_union_right hnB]; dsimp only [cFr1]
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hIn)),
      Finmap.lookup_union_right hnT1]; exact ht2Lk
  have hs20S1 : s20.reg (tS1 M) = .ptr st2.treeRoot := by simp [s20, tS1, s19, Store.put, hs18S1]
  have q21 := rRead_runs s20 (tS1 M) 2 (tA0 M) hs20S1 ht2LkS20
  let s21 := s20.put (tA0 M) (optPtr st2.headOpt)
  have hq21 : s20.put (tA0 M) (t2Row 2) = s21 := by simp [s21, ht22]
  rw [hq21] at q21
  obtain ⟨as2, hnd2, hsub2, hpkt2⟩ := st2.hTreeRep.packet10 st2.hValid (intDir := nodeDir st2.tree) (fun _ _ => rfl)
  have hpkt2C1 : Packet10 (nodeDir st2.tree) cFr1 (optPtr st2.headOpt) (UpperChain st2.tree.pts) as2 :=
    packet10_mono hpkt2 fun a ha => by
      have ha2 : a ∈ st2.treeHeap := Finmap.mem_keys.mp (hsub2 a ha)
      have hn1 : a ∉ st1.treeHeap := fun m => hdisT1T2 a m ha2
      dsimp only [cFr1]
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr ha2)), Finmap.lookup_union_right hn1]
  obtain ⟨hndC2, hsndC2, hhdC2, hspC2⟩ := packet10_to_clearCells hpkt2C1 hnd2
  have hinBC2 : ∀ cb ∈ as2.zip ((UpperChain st2.tree.pts).map (nodeDir st2.tree).base), cb.2 ∈ baseRows1 := by
    intro cb hcb
    have hm : cb.2 ∈ (UpperChain st2.tree.pts).map (nodeDir st2.tree).base := hsndC2 ▸ List.mem_map_of_mem hcb
    obtain ⟨q, hqU, hqEq⟩ := List.mem_map.mp hm
    rw [← hqEq]
    have he : (st2.tree.handleOf q, q) ∈ st2.bs :=
      st2.hTreeSubBs _ (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU)))
    have hIn2 : st2.tree.handleOf q ∈ st2.baseRows :=
      Finmap.mem_keys.mp (st2.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he))
    exact Finmap.mem_keys.mp (hb1Keys ▸ Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inr hIn2)))
  have hs21Heap : s21.base.heap = baseRows1 ∪ cFr1 := hheap20
  obtain ⟨tb22, baseRows12, q22b, hheap22, hb12Keys, hb12Out, hb12In, hpres22⟩ :=
    clearRootVis_runs M hndC2 hspC2 hinBC2 hdisB1C1 hs21Heap
      (by simp [s21, Store.put, tA0, hhdC2])
      (by
        have h1 : s21.base.reg (rNil M) = tb20.reg (rNil M) := by simp [s21, s20, Store.put, tA0]
        have h2 : tb20.reg (rNil M) = s19.base.reg (rNil M) := hpres20 8
        rw [h1, h2]; simp [s19, Store.put, hs18TNil])
  have q22 := bank4_runs q22b
  let s22 := tb22.extend s21.extra
  -- Prove `BaseTable` on `baseRows12`!
  have hb12KeysEq : baseRows12.keys = st1.baseRows.keys ∪ st2.baseRows.keys := by
    rw [hb12Keys, hb1Keys]; simp [baseRows0, Finmap.keys_union, hb1LinkKeys]
  have hdisB12C1 : baseRows12.Disjoint cFr1 := fun k a b =>
    hdisB0C1 k (Finmap.mem_keys.mp ((hb12Keys.trans hb1Keys) ▸ Finmap.mem_keys.mpr a)) b
  have hdisT1B12 : st1.treeHeap.Disjoint baseRows12 := fun k a b =>
    hdisB12C1 k b (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl a))))
  have hdisT2B12 : st2.treeHeap.Disjoint baseRows12 := fun k a b =>
    hdisB12C1 k b (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr a))))
  have hdisB12RF : baseRows12.Disjoint (rootH ∪ frame) := fun k a b =>
    hdisB12C1 k a (Finmap.mem_union.mpr (.inr b))
  have hs22Heap : s22.heap = st1.treeHeap ∪ st2.treeHeap ∪ baseRows12 ∪ (rootH ∪ frame) := by
    change tb22.heap = _
    rw [hheap22]; dsimp only [cFr1]; apply Finmap.ext_lookup; intro k
    by_cases hB : k ∈ baseRows12
    · have hn1 : k ∉ st1.treeHeap := fun m => hdisT1B12 k m hB
      have hn2 : k ∉ st2.treeHeap := fun m => hdisT2B12 k m hB
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, hn1, hn2]
    · by_cases h1 : k ∈ st1.treeHeap
      · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, h1]
      · by_cases h2 : k ∈ st2.treeHeap
        · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, h1, h2]
        · simp [Finmap.lookup_union_right, hB, h1, h2]
  have hBaseTable12 : BaseTable d live (fun _ => false) (fun _ => none) leaf12 top12 (st1.bs ++ st2.bs) baseRows12 := by
    have hndApp : ((st1.bs ++ st2.bs).map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨st1.hBaseTable.1, st2.hBaseTable.1, fun x hx1 y hy2 eq => ?_⟩
      subst eq
      have m1 : x ∈ st1.baseRows := Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr hx1)
      have m2 : x ∈ st2.baseRows := Finmap.mem_keys.mp (st2.hBaseTable.2.1 ▸ List.mem_toFinset.mpr hy2)
      exact hdisB1B2 x m1 m2
    have hkeysApp : baseRows12.keys = ((st1.bs ++ st2.bs).map Prod.fst).toFinset := by
      rw [hb12KeysEq, st1.hBaseTable.2.1, st2.hBaseTable.2.1, List.map_append, List.toFinset_append]
    refine ⟨hndApp, hkeysApp, fun e he => ?_⟩
    have hChain1 : UpperChain st1.tree.pts = UpperChain S1 := by rw [st1.hRootLive.chain_eq_livePts, st1.hLivePts]
    have hChain2 : UpperChain st2.tree.pts = UpperChain S2 := by rw [st2.hRootLive.chain_eq_livePts, st2.hLivePts]
    have hBs2Ne : st2.bs = st2.bs.head st2.hBsNe :: st2.bs.tail := (List.cons_head_tail st2.hBsNe).symm
    rcases List.mem_append.mp he with he1 | he2
    · have heInB1 : e.1 ∈ st1.baseRows := Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he1))
      have hliveE : live e.1 = st1.live e.1 := by simp [live, heInB1]
      have hnextE : nextInList (st1.bs ++ st2.bs) e.1 =
          if e.1 = st1.blTail then some st2.blHead else nextInList st1.bs e.1 := by
        rw [hBs2Ne, nextInList_append_left st1.hBsNe st1.hBaseTable.1 (List.mem_map_of_mem he1),
          st1.hBlTail, st2.hBlHead]
      have hnotT2 : e.1 ∉ st2.tree.addrs := fun m => by
        obtain ⟨e2, he2', hfst⟩ := mem_image.mp m
        have hIn2 : e.1 ∈ st2.baseRows :=
          Finmap.mem_keys.mp (st2.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (hfst ▸ List.mem_map_of_mem (st2.hTreeSubBs e2 he2')))
        exact hdisB1B2 e.1 heInB1 hIn2
      have hleafE : leaf12 e.1 = st1.leafMap e.1 := by
        dsimp only [leaf12]; split_ifs with h1
        · rfl
        · rw [treeRep_leafMap_none_of_notMem st1.hTreeRep h1, treeRep_leafMap_none_of_notMem st2.hTreeRep hnotT2]
      have htopE : top12 e.1 = st1.topIn e.1 := by
        dsimp only [top12]; split_ifs with h1
        · rfl
        · rw [treeRep_topIn_none_of_notMem st1.hTreeRep h1, treeRep_topIn_none_of_notMem st2.hTreeRep hnotT2]
      have hlk0 : baseRows0.lookup e.1 = some (baseRow e.2 (if st1.live e.1 then some (d.base e.2) else none)
          (st1.live e.1) (decide (∃ q ∈ UpperChain S1, st1.tree.handleOf q = e.1))
          ((st1.rcCells.find? (fun cp => st1.tree.handleOf cp.2 == e.1)).map Prod.fst)
          ((st1.leafMap e.1).map Prod.fst) ((st1.leafMap e.1).map Prod.snd) (st1.topIn e.1)
          (nextInList (st1.bs ++ st2.bs) e.1)) := by
        have hInBL : e.1 ∈ b1Link := Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr heInB1)
        rw [Finmap.lookup_union_left hInBL, hnextE]
        by_cases htl : e.1 = st1.blTail
        · have heLast : e = lastE1 := nodup_fst_eq st1.hBaseTable.1 he1 hlastMem1 (htl.trans hlast1Fst.symm)
          subst heLast; rw [hlast1Fst]; simp [b1Link, tailRow1]
        · simp only [htl, ↓reduceIte, b1Link, Finmap.lookup_insert_of_ne _ htl, st1.hBaseTable.2.2 e he1]
      have hnotC2 : e.1 ∉ (as2.zip ((UpperChain st2.tree.pts).map (nodeDir st2.tree).base)).map Prod.snd := by
        rw [hsndC2]; intro hm
        obtain ⟨q, hqU, hqh⟩ := List.mem_map.mp hm
        have he2' := st2.hTreeSubBs _ (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU)))
        have hIn2 : e.1 ∈ st2.baseRows :=
          Finmap.mem_keys.mp (st2.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (hqh ▸ List.mem_map_of_mem he2'))
        exact hdisB1B2 e.1 heInB1 hIn2
      rw [hb12Out e.1 hnotC2, hliveE, hleafE, htopE]
      by_cases hInC1 : e.1 ∈ (as1.zip ((UpperChain st1.tree.pts).map (nodeDir st1.tree).base)).map Prod.snd
      · rw [hb1In e.1 _ hlk0 hInC1, baseRow_upd45_nil]
      · rw [hb1Out e.1 hInC1, hlk0]
        have hnotVis : ¬∃ q ∈ UpperChain S1, st1.tree.handleOf q = e.1 := by
          rintro ⟨q, hqU, hqh⟩
          exact hInC1 (hsndC1.symm ▸ List.mem_map.mpr ⟨q, hChain1.symm ▸ hqU, hqh⟩)
        have hfindN : st1.rcCells.find? (fun cp => st1.tree.handleOf cp.2 == e.1) = none := by
          rw [List.find?_eq_none]
          intro cp hcp hbeq
          exact hnotVis ⟨cp.2, st1.hRcMatch ▸ List.mem_map_of_mem hcp, beq_iff_eq.mp hbeq⟩
        simp only [decide_eq_false hnotVis, hfindN, Option.map_none]
    · have heInB2 : e.1 ∈ st2.baseRows := Finmap.mem_keys.mp (st2.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he2))
      have hnotB1 : e.1 ∉ st1.baseRows := fun m => hdisB1B2 e.1 m heInB2
      have hliveE : live e.1 = st2.live e.1 := by simp [live, hnotB1]
      have hnotBs1 : e.1 ∉ st1.bs.map Prod.fst := fun m =>
        hnotB1 (Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr m))
      have hnextE : nextInList (st1.bs ++ st2.bs) e.1 = nextInList st2.bs e.1 :=
        nextInList_append_right hnotBs1
      have hnotT1 : e.1 ∉ st1.tree.addrs := fun m => by
        obtain ⟨e1, he1', hfst⟩ := mem_image.mp m
        exact hnotB1 (Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (hfst ▸ List.mem_map_of_mem (st1.hTreeSubBs e1 he1'))))
      have hleafE : leaf12 e.1 = st2.leafMap e.1 := by simp [leaf12, hnotT1]
      have htopE : top12 e.1 = st2.topIn e.1 := by simp [top12, hnotT1]
      have hlk0 : baseRows0.lookup e.1 = st2.baseRows.lookup e.1 :=
        Finmap.lookup_union_right (fun m => hnotB1 (Finmap.mem_keys.mp (hb1LinkKeys ▸ Finmap.mem_keys.mpr m)))
      rw [st2.hBaseTable.2.2 e he2] at hlk0
      have hnotC1 : e.1 ∉ (as1.zip ((UpperChain st1.tree.pts).map (nodeDir st1.tree).base)).map Prod.snd := by
        rw [hsndC1]; intro hm
        obtain ⟨q, hqU, hqh⟩ := List.mem_map.mp hm
        have he1' := st1.hTreeSubBs _ (TNode.handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU)))
        exact hnotB1 (Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (hqh ▸ List.mem_map_of_mem he1')))
      have hlk1 : baseRows1.lookup e.1 = baseRows0.lookup e.1 := hb1Out e.1 hnotC1
      rw [hlk0] at hlk1
      rw [hliveE, hleafE, htopE, hnextE]
      by_cases hInC2 : e.1 ∈ (as2.zip ((UpperChain st2.tree.pts).map (nodeDir st2.tree).base)).map Prod.snd
      · rw [hb12In e.1 _ hlk1 hInC2, baseRow_upd45_nil]
      · rw [hb12Out e.1 hInC2, hlk1]
        have hnotVis : ¬∃ q ∈ UpperChain S2, st2.tree.handleOf q = e.1 := by
          rintro ⟨q, hqU, hqh⟩
          exact hInC2 (hsndC2.symm ▸ List.mem_map.mpr ⟨q, hChain2.symm ▸ hqU, hqh⟩)
        have hfindN : st2.rcCells.find? (fun cp => st2.tree.handleOf cp.2 == e.1) = none := by
          rw [List.find?_eq_none]
          intro cp hcp hbeq
          exact hnotVis ⟨cp.2, st2.hRcMatch ▸ List.mem_map_of_mem hcp, beq_iff_eq.mp hbeq⟩
        simp only [decide_eq_false hnotVis, hfindN, Option.map_none]
  -- Compose Part A + Part B with peak `s.size`!
  have hs19S : s19.size ≤ s.size := hs18Sz
  have hs21S : s21.size ≤ s.size := hs20Sz
  have qB :=
    seqList_cons_le (sNil M) (q17.mono le_rfl hs16Sz)
    (seqList_cons_le (sNil M) (q18.mono le_rfl hs17Sz)
    (seqList_cons_le (sNil M) (q19.mono le_rfl hs18Sz)
    (seqList_cons_le (sNil M) (q20.mono le_rfl hs19S)
    (seqList_pair_le (sNil M) (q21.mono le_rfl hs20Sz) (q22.mono le_rfl hs21S)))))
  have hRun := (Routine.seq_runs (sNil M) qA qB).mono le_rfl (max_le le_rfl le_rfl)
  have hrc1Le : st1.rcCells.length ≤ w1 := block_rc_len_le_weight st1
  have hrc2Le : st2.rcCells.length ≤ w2 := block_rc_len_le_weight st2
  have hu1Le : (as1.zip ((UpperChain st1.tree.pts).map (nodeDir st1.tree).base)).length ≤ w1 := by
    have hl1 : as1.length = (UpperChain st1.tree.pts).length := (packet10_length hpkt1).symm
    rw [List.length_zip, List.length_map, hl1, min_self, chain_length]
    exact (card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))).trans
      (Finset.card_image_le.trans (block_tree_elems_le_weight st1))
  have hu2Le : (as2.zip ((UpperChain st2.tree.pts).map (nodeDir st2.tree).base)).length ≤ w2 := by
    have hl2 : as2.length = (UpperChain st2.tree.pts).length := (packet10_length hpkt2).symm
    rw [List.length_zip, List.length_map, hl2, min_self, chain_length]
    exact (card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))).trans
      (Finset.card_image_le.trans (block_tree_elems_le_weight st2))
  have hlen1 : (st1.rcCells.map Prod.fst).length = st1.rcCells.length := List.length_map ..
  have hlen2 : (st2.rcCells.map Prod.fst).length = st2.rcCells.length := List.length_map ..
  refine ⟨s22, newRoot, baseRows12, _, hRun, by omega, hs22Heap,
    hdisT1T2, hdisT1B12, hdisT2B12, hdisT1RF, hdisT2RF, hdisB12RF, hdisRootF,
    hb12KeysEq, hBaseTable12,
    by simp [s22, tS0, s21, s20, s19, Store.put, hs18S0],
    by simp [s22, tS1, s21, s20, s19, Store.put, hs18S1],
    by simp [s22, tS2, s21, s20, s19, Store.put, hs18S2],
    by simp [s22, sNil, s21, s20, s19, Store.put, hs18Nil],
    by
      have h1 : s22.reg (tNil M) = tb22.reg (rNil M) := by simp [s22, tNil]
      have h2 : tb22.reg (rNil M) = s21.base.reg (rNil M) := hpres22 8
      have h3 : s21.base.reg (rNil M) = tb20.reg (rNil M) := by simp [s21, s20, Store.put, tA0]
      have h4 : tb20.reg (rNil M) = s19.base.reg (rNil M) := hpres20 8
      rw [h1, h2, h3, h4]; simp [s19, Store.put, hs18TNil]⟩

/-! ### Phase 2: `joinMakeForkCode` & `joinAllocEmptyLeafCode` -/

private theorem list_find?_congr {α : Type} {f g : α → Bool} {L : List α}
    (h : ∀ x ∈ L, f x = g x) : L.find? f = L.find? g := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?]
    rw [h a List.mem_cons_self]
    cases g a
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · rfl

private theorem dll_congr {α : Type} {f g : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prev head : Option ℕ} {xs : List (ℕ × α)}
    (heq : ∀ x ∈ xs, ∀ n p, f x.2 n p = g x.2 n p)
    (hd : DLL f h prev head xs) : DLL g h prev head xs := by
  induction xs generalizing prev head h with
  | nil => exact hd
  | cons x rest ih =>
    obtain ⟨rfl, restH, hnot, hrowEq, hrest⟩ := hd
    exact ⟨rfl, restH, hnot, by rw [← heq x List.mem_cons_self]; exact hrowEq,
      ih (fun y hy => heq y (List.mem_cons_of_mem _ hy)) hrest⟩

def joinMakeForkA (isProper : Bool) (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    rRead (tS0 M) 2 (topPub M 0),
    rRead (tS1 M) 2 (topPub M 1),
    (M.create.bank 24).bank 4,
    rAlloc (tA0 M),
    rConst (if isProper then 2 else 1) (tA1 M),
    rWrite (tA0 M) 0 (tA1 M),
    rConst 0 (tA1 M),
    rWrite (tA0 M) 1 (tA1 M),
    rWrite (tA0 M) 2 (sNil M),
    rWrite (tA0 M) 3 (tS0 M),
    rWrite (tA0 M) 4 (tS1 M),
    rWrite (tA0 M) 5 (topPub M 9),
    rCopy (topPub M 0) (tA1 M),
    rCopy (tA0 M) (tS0 M),
    rClear (tA2 M),
    rClear (tA3 M),
    rClear (tA4 M)
  ]

def joinMakeForkB (M : PhysMerger) : Routine (TopRegs M) 10 :=
  Routine.seq (sNil M) ((spliceReportCode M).bank 4) (freeSpine 1 (tA4 M) (tA5 M) (sNil M))

/-- Build a new fork node (ordinary if `isProper = false`, proper if `isProper = true`)
from child root pointers in `tS0` (`lNode`) and `tS1` (`rNode`). Stores the new
`forkNode` pointer into `tS0` and preserves `tS2`, `sNil`, `tNil`. -/
def joinMakeForkCode (isProper : Bool) (M : PhysMerger) : Routine (TopRegs M) 10 :=
  Routine.seq (sNil M) (joinMakeForkA isProper M) (joinMakeForkB M)

/-- Allocate an empty extractor leaf `TNode.leaf []` into `tS1`, preserving `tS0`, `tS2`, `sNil`, `tNil`. -/
def joinAllocEmptyLeafCode (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    rAlloc (tS1 M),
    rConst 0 (tA0 M),
    rWrite (tS1 M) 0 (tA0 M),
    rWrite (tS1 M) 1 (tA0 M),
    rWrite (tS1 M) 2 (sNil M)
  ]

private theorem joinAllocEmptyLeaf_runs (M : PhysMerger) {frame : Rows 10}
    {s : Store (TopRegs M) 10} (hheap : s.heap = frame)
    (hsNil : s.reg (sNil M) = .nil) :
    ∃ (t : Store (TopRegs M) 10) (xNode : ℕ) (xh : Rows 10),
      (joinAllocEmptyLeafCode M).Runs s t 9 (s.size + 1) ∧
      t.heap = xh ∪ frame ∧ xh.Disjoint frame ∧
      TreeRep M .leaf (.leaf []) xNode (fun _ => none) (fun _ => none) (fun _ => none) none xh ∧
      t.reg (tS1 M) = .ptr xNode ∧
      t.reg (tS0 M) = s.reg (tS0 M) ∧
      t.reg (tS2 M) = s.reg (tS2 M) ∧
      t.reg (sNil M) = .nil ∧
      t.reg (tNil M) = s.reg (tNil M) := by
  have p1 := rAlloc_runs s (tS1 M)
  let xNode := s.heap.keys.sup Nat.succ
  have hfresh : xNode ∉ s.heap := fun m => fresh_notMem s.heap (Finmap.mem_keys.mpr m)
  let s1 : Store (TopRegs M) 10 :=
    ⟨Function.update s.reg (tS1 M) (.ptr xNode), s.heap.insert xNode (fun _ => .nil)⟩
  have hs1Sz : s1.size = s.size + 1 := by
    change (s.heap.insert xNode _).keys.card = s.heap.keys.card + 1
    rw [keys_insert_card_of_notMem _ (fun m => hfresh (Finmap.mem_keys.mp m))]
  have p2 := rConst_runs s1 0 (tA0 M); let s2 := s1.put (tA0 M) (.scalar 0)
  have p3 := rWrite_runs s2 (tS1 M) 0 (tA0 M) (by simp [s2, s1, Store.put]) (Finmap.lookup_insert _)
  let r1 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar 0)
  let s3 : Store (TopRegs M) 10 := ⟨s2.reg, s.heap.insert xNode r1⟩
  have hp3 : (⟨s2.reg, s2.heap.insert xNode (Function.update (fun _ => .nil) 0 (s2.reg (tA0 M)))⟩ : Store (TopRegs M) 10) = s3 := by
    simp [s3, r1, s2, s1, Store.put]
  rw [hp3] at p3
  have p4 := rWrite_runs s3 (tS1 M) 1 (tA0 M) (by simp [s3, s2, s1, Store.put]) (Finmap.lookup_insert _)
  let r2 := Function.update r1 1 (.scalar 0)
  let s4 : Store (TopRegs M) 10 := ⟨s2.reg, s.heap.insert xNode r2⟩
  have hp4 : (⟨s3.reg, s3.heap.insert xNode (Function.update r1 1 (s3.reg (tA0 M)))⟩ : Store (TopRegs M) 10) = s4 := by
    simp [s4, r2, s3, s2, Store.put]
  rw [hp4] at p4
  have p5 := rWrite_runs s4 (tS1 M) 2 (sNil M) (by simp [s4, s2, s1, Store.put]) (Finmap.lookup_insert _)
  let s5 : Store (TopRegs M) 10 := ⟨s2.reg, s.heap.insert xNode (leafNodeRow 0 none)⟩
  have hp5 : (⟨s4.reg, s4.heap.insert xNode (Function.update r2 2 (s4.reg (sNil M)))⟩ : Store (TopRegs M) 10) = s5 := by
    have hn : s4.reg (sNil M) = .nil := by simp [s4, s2, s1, Store.put, hsNil]
    have hEq : Function.update r2 2 .nil = leafNodeRow 0 none := leafNodeRow_empty_init
    rw [hn, hEq]; simp [s5, s4]
  rw [hp5] at p5
  let xh : Rows 10 := (∅ : Rows 10).insert xNode (leafNodeRow 0 none)
  have hdisXF : xh.Disjoint frame := fun k a b => by
    rcases Finmap.mem_insert.mp a with rfl | h0
    · exact hfresh (hheap.symm ▸ b)
    · exact (Finmap.notMem_empty h0).elim
  have htHeap : s5.heap = xh ∪ frame := by
    change s.heap.insert xNode (leafNodeRow 0 none) = _
    rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases hk : k = xNode
    · subst hk; simp [xh]
    · simp [xh, Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_right,
        show k ∉ xh from fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty]
  have htrX : TreeRep M .leaf (.leaf []) xNode (fun _ => none) (fun _ => none) (fun _ => none) none xh := by
    have h := TreeRep.leaf (M := M) (xs := []) (cells := []) (leafNode := xNode)
      (above := fun _ => none) (headOpt := none) (cellRows := ∅) rfl ⟨rfl, rfl⟩
      Finmap.notMem_empty (fun _ h => (h rfl).elim)
    simpa [List.find?, Option.map_none, xh] using h
  have hs2Sz : s2.size = s.size + 1 := hs1Sz
  have hs3Sz : s3.size = s.size + 1 := by
    change (s.heap.insert xNode r1).keys.card = s.heap.keys.card + 1
    rw [keys_insert_card_of_notMem _ (fun m => hfresh (Finmap.mem_keys.mp m))]
  have hs4Sz : s4.size = s.size + 1 := by
    change (s.heap.insert xNode r2).keys.card = s.heap.keys.card + 1
    rw [keys_insert_card_of_notMem _ (fun m => hfresh (Finmap.mem_keys.mp m))]
  have hRun :=
    seqList_cons_le (sNil M) (p1.mono le_rfl le_rfl)
    (seqList_cons_le (sNil M) (p2.mono le_rfl (by omega))
    (seqList_cons_le (sNil M) (p3.mono le_rfl (by omega))
    (seqList_pair_le (sNil M) (p4.mono le_rfl (by omega)) (p5.mono le_rfl (by omega)))))
  exact ⟨s5, xNode, xh, hRun.mono (by omega) le_rfl, htHeap, hdisXF, htrX,
    by simp [s5, s2, s1, Store.put],
    by simp [s5, s2, s1, Store.put],
    by simp [s5, s2, s1, Store.put],
    by simp [s5, s2, s1, Store.put, hsNil],
    by simp [s5, s2, s1, Store.put]⟩

private theorem joinMakeForkA_runs (M : PhysMerger) (isProper : Bool) {live : ℕ → Bool}
    {fl fr : Form} {l r : TNode M} {lNode rNode : ℕ}
    {topL topR : ℕ → Option ℕ} {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR : Option ℕ}
    {lh rh baseRows frame : Rows 10}
    (hvL : l.Valid M) (hvR : r.Valid M)
    (hdisA : Disjoint l.addrs r.addrs) (hdisV : Disjoint (vertexFinset l.pts) (vertexFinset r.pts))
    (hL : TreeRep M fl l lNode (fun _ => none) topL leafL headL lh)
    (hR : TreeRep M fr r rNode (fun _ => none) topR leafR headR rh)
    (hsbL : SubBase live l (fun _ => none) topL leafL baseRows)
    (hsbR : SubBase live r (fun _ => none) topR leafR baseRows)
    (hdisLR : lh.Disjoint rh) (hdisLB : lh.Disjoint baseRows) (_hdisLF : lh.Disjoint frame)
    (hdisRB : rh.Disjoint baseRows) (_hdisRF : rh.Disjoint frame) (_hdisBF : baseRows.Disjoint frame)
    {s : Store (TopRegs M) 10}
    (hheap : s.heap = lh ∪ rh ∪ baseRows ∪ frame)
    (hS0 : s.reg (tS0 M) = .ptr lNode) (hS1 : s.reg (tS1 M) = .ptr rNode)
    (hsNil : s.reg (sNil M) = .nil) (htNil : s.reg (tNil M) = .nil) :
    let vL := (UpperChain l.pts).length
    let vR := (UpperChain r.pts).length
    let P_cap := s.size + (M.C + 2) * (1 + vL + vR) + 5
    ∃ (t : Store (TopRegs M) 10) (forkNode dir phiM wA : ℕ) (loc : LocatorTable)
      (ownM rawRows : Rows 10) (rawAddrs : List ℕ),
      let forkRow0 := forkNodeRow isProper 0 none lNode rNode dir
      (joinMakeForkA isProper M).Runs s t wA P_cap ∧
      wA + phiM ≤ M.C * (1 + vL + vR) + 40 ∧
      t.base.size + (UpperChain (l.pts ∪ r.pts)).length ≤ P_cap ∧
      t.base.heap = (∅ : Rows 10).insert forkNode forkRow0 ∪ (lh ∪ rh) ∪ baseRows ∪ rawRows ∪ (ownM ∪ frame) ∧
      M.Rep (TNode.forkDir l r) dir (inputsAt false l.pts r.pts) loc phiM ownM ∧
      ReportPacket10 (TNode.forkDir l r) rawRows loc (optPtr rawAddrs.head?) (UpperChain (l.pts ∪ r.pts)) rawAddrs ∧
      rawRows.keys = rawAddrs.toFinset ∧ rawAddrs.Nodup ∧
      ((∅ : Rows 10).insert forkNode forkRow0).Disjoint lh ∧
      ((∅ : Rows 10).insert forkNode forkRow0).Disjoint rh ∧
      ((∅ : Rows 10).insert forkNode forkRow0).Disjoint baseRows ∧
      ((∅ : Rows 10).insert forkNode forkRow0).Disjoint rawRows ∧
      ((∅ : Rows 10).insert forkNode forkRow0).Disjoint (ownM ∪ frame) ∧
      ownM.Disjoint lh ∧ ownM.Disjoint rh ∧ ownM.Disjoint baseRows ∧ ownM.Disjoint frame ∧
      rawRows.Disjoint lh ∧ rawRows.Disjoint rh ∧ rawRows.Disjoint baseRows ∧ rawRows.Disjoint frame ∧
      ownM.Disjoint rawRows ∧
      t.base.reg (rA0 M) = .ptr forkNode ∧
      t.base.reg (rA1 M) = optPtr rawAddrs.head? ∧
      t.base.reg (rA2 M) = .nil ∧
      t.base.reg (rA3 M) = .nil ∧
      t.base.reg (rA4 M) = .nil ∧
      t.base.reg (rNil M) = .nil ∧
      t.reg (tS0 M) = .ptr forkNode ∧
      t.reg (tS2 M) = s.reg (tS2 M) ∧
      t.reg (sNil M) = .nil := by
  intro vL vR P_cap
  have hP0 : s.size ≤ P_cap := by omega
  obtain ⟨lRow, hlLk, hl2⟩ := treeRep_root_head_lookup hL
  obtain ⟨rRow, hrLk, hr2⟩ := treeRep_root_head_lookup hR
  have hlLkS : s.heap.lookup lNode = some lRow := by
    have hIn : lNode ∈ lh := Finmap.mem_of_lookup_eq_some hlLk
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hIn)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hIn)), Finmap.lookup_union_left hIn]; exact hlLk
  have hrLkS : s.heap.lookup rNode = some rRow := by
    have hIn : rNode ∈ rh := Finmap.mem_of_lookup_eq_some hrLk
    have hnL : rNode ∉ lh := fun m => hdisLR rNode m hIn
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hIn)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hIn)), Finmap.lookup_union_right hnL]; exact hrLk
  have q1 := (rRead_runs s (tS0 M) 2 (topPub M 0) hS0 hlLkS).mono le_rfl hP0
  let s1 := s.put (topPub M 0) (optPtr headL)
  have hq1 : s.put (topPub M 0) (lRow 2) = s1 := by simp [s1, hl2]
  rw [hq1] at q1
  have q2 := (rRead_runs s1 (tS1 M) 2 (topPub M 1) (by simp [s1, Store.put, hS1]) hrLkS).mono le_rfl hP0
  let s2 := s1.put (topPub M 1) (optPtr headR)
  have hq2 : s1.put (topPub M 1) (rRow 2) = s2 := by simp [s2, hr2]
  rw [hq2] at q2
  let fd := TNode.forkDir l r
  let I := inputsAt false l.pts r.pts
  have hLeg : I.Legal := by simp [I, inputsAt, Inputs.Legal]
  have hfdL : ∀ q ∈ vertexFinset l.pts, fd.base q = l.handleOf q := fun q hq => by
    simp only [fd, TNode.forkDir, eq_true hq, ↓reduceIte]
  have hfdR : ∀ q ∈ vertexFinset r.pts, fd.base q = r.handleOf q := fun q hq => by
    have hnl : q ∉ vertexFinset l.pts := fun m => Finset.disjoint_left.mp hdisV m hq
    simp only [fd, TNode.forkDir, eq_false hnl, ↓reduceIte]
  have hdirI : DirStored10 fd s2.base.heap I.points := by
    refine ⟨fun q hq => ?_, fun q1 h1 q2 h2 eq => ?_⟩
    · simp only [I, Inputs.points, inputsAt, Bool.false_eq_true, ↓reduceIte, upperChain_toFinset, Finset.mem_union] at hq
      rcases hq with hqL | hqR
      · have he : (l.handleOf q, q) ∈ l.elems := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqL))
        obtain ⟨row, lk, r0, r1, _⟩ := hsbL (l.handleOf q, q) he
        have hInB : l.handleOf q ∈ baseRows := Finmap.mem_of_lookup_eq_some lk
        have hnLR : l.handleOf q ∉ lh ∪ rh := fun m => (Finmap.mem_union.mp m).elim (fun a => hdisLB _ a hInB) (fun a => hdisRB _ a hInB)
        refine ⟨row, ?_, r0, r1⟩
        change s.heap.lookup (fd.base q) = some row
        rw [hfdL q hqL, hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hInB)),
          Finmap.lookup_union_right hnLR]; exact lk
      · have he : (r.handleOf q, q) ∈ r.elems := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqR))
        obtain ⟨row, lk, r0, r1, _⟩ := hsbR (r.handleOf q, q) he
        have hInB : r.handleOf q ∈ baseRows := Finmap.mem_of_lookup_eq_some lk
        have hnLR : r.handleOf q ∉ lh ∪ rh := fun m => (Finmap.mem_union.mp m).elim (fun a => hdisLB _ a hInB) (fun a => hdisRB _ a hInB)
        refine ⟨row, ?_, r0, r1⟩
        change s.heap.lookup (fd.base q) = some row
        rw [hfdR q hqR, hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hInB)),
          Finmap.lookup_union_right hnLR]; exact lk
    · simp only [Finset.mem_coe, I, Inputs.points, inputsAt, Bool.false_eq_true, ↓reduceIte,
        upperChain_toFinset, Finset.mem_union] at h1 h2
      rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
      · rw [hfdL q1 h1L, hfdL q2 h2L] at eq
        exact congrArg Prod.snd (hvL.addr_unique (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h1L)))
          (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h2L))) eq)
      · rw [hfdL q1 h1L, hfdR q2 h2R] at eq
        have m1 : l.handleOf q1 ∈ l.addrs := mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h1L)))
        have m2 : r.handleOf q2 ∈ r.addrs := mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h2R)))
        exact (Finset.disjoint_left.mp hdisA m1 (eq ▸ m2)).elim
      · rw [hfdR q1 h1R, hfdL q2 h2L] at eq
        have m1 : r.handleOf q1 ∈ r.addrs := mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h1R)))
        have m2 : l.handleOf q2 ∈ l.addrs := mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h2L)))
        exact (Finset.disjoint_left.mp hdisA m2 (eq.symm ▸ m1)).elim
      · rw [hfdR q1 h1R, hfdR q2 h2R] at eq
        exact congrArg Prod.snd (hvR.addr_unique (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h1R)))
          (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h2R))) eq)
  obtain ⟨aAddrs, hndA, hsubA, hpktA0⟩ := hL.packet10 hvL hfdL
  obtain ⟨bAddrs, hndB, hsubB, hpktB0⟩ := hR.packet10 hvR hfdR
  have hpktA : Packet10 fd s2.base.heap (s2.base.reg (pubReg M 0)) I.left aAddrs := by
    have h0 : s2.base.reg (pubReg M 0) = optPtr headL := by simp [s2, s1, Store.put, topPub]
    rw [h0]; refine packet10_mono hpktA0 fun a ha => ?_
    have haL : a ∈ lh := Finmap.mem_keys.mp (hsubA a ha)
    change s.heap.lookup a = _
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl haL)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl haL)), Finmap.lookup_union_left haL]
  have hpktB : Packet10 fd s2.base.heap (s2.base.reg (pubReg M 1)) I.right bAddrs := by
    have h1 : s2.base.reg (pubReg M 1) = optPtr headR := by simp [s2, Store.put, topPub]
    rw [h1]; refine packet10_mono hpktB0 fun a ha => ?_
    have haR : a ∈ rh := Finmap.mem_keys.mp (hsubB a ha)
    have hnL : a ∉ lh := fun m => hdisLR a m haR
    change s.heap.lookup a = _
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr haR)))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haR)), Finmap.lookup_union_right hnL]
  obtain ⟨tb3, ownM, rawRows, dir, loc, phiM, wCreate, rawAddrs,
      q3b, hheap3, hdisMO, hdisRO, hdisMR, hrawKeys, hrawNd, hdir3, hrepM, hrawPkt, hwCreate, hcPres3⟩ :=
    bank_create_runs M (frame := s2.base.heap) hLeg rfl hdirI hpktA hpktB hndA hndB
  have hIL : I.left.length = vL := rfl
  have hIR : I.right.length = vR := rfl
  have hCreCap : M.C * (1 + I.left.length + I.right.length) + s2.base.heap.keys.card ≤ P_cap := by
    have hmul : (M.C + 2) * (1 + vL + vR) = M.C * (1 + vL + vR) + 2 * (1 + vL + vR) := by ring
    change M.C * (1 + vL + vR) + s.size ≤ P_cap; omega
  have q3 := (bank4_runs q3b).mono le_rfl hCreCap
  let s3 := tb3.extend s2.extra
  have hs3Heap : s3.heap = ownM ∪ rawRows ∪ (lh ∪ rh ∪ baseRows ∪ frame) := by
    change tb3.heap = _; rwa [← hheap]
  have hIvis : I.visible = UpperChain (l.pts ∪ r.pts) := inputsAt_visible false l.pts r.pts
  have hrawLenLe : rawAddrs.length ≤ vL + vR := by
    have h1 := packet10_length (reportPacket10_to_packet10 hrawPkt)
    rw [hIvis] at h1
    have h2 := upperChain_union_len_le (A := l.pts) (B := r.pts)
    omega
  have hs3Sz : s3.size ≤ s.size + (M.C + 1) * (1 + vL + vR) := by
    have hownC : ownM.keys.card ≤ M.C * (1 + vL + vR) := by simpa [I, inputsAt, vL, vR] using M.live_space hrepM
    have hrawC : rawRows.keys.card = rawAddrs.length := by rw [hrawKeys, List.toFinset_card_of_nodup hrawNd]
    have d1 : (ownM ∪ rawRows).Disjoint s2.base.heap := rows_disjoint_union_left.mpr ⟨hdisMO, hdisRO⟩
    change tb3.heap.keys.card ≤ _
    rw [hheap3, rows_union_card d1, rows_union_card hdisMR, hrawC]
    have hm : (M.C + 1) * (1 + vL + vR) = M.C * (1 + vL + vR) + (1 + vL + vR) := by ring
    change ownM.keys.card + rawAddrs.length + s.size ≤ _; omega
  have hs3S0 : s3.reg (tS0 M) = .ptr lNode := by simp [s3, tS0, s2, s1, Store.put, hS0]
  have hs3S1 : s3.reg (tS1 M) = .ptr rNode := by simp [s3, tS1, s2, s1, Store.put, hS1]
  have hs3S2 : s3.reg (tS2 M) = s.reg (tS2 M) := by simp [s3, tS2, s2, s1, Store.put]
  have hs3SNil : s3.reg (sNil M) = .nil := by simp [s3, sNil, s2, s1, Store.put, hsNil]
  have hs3TNil : s3.reg (tNil M) = .nil := by
    have h1 : s3.reg (tNil M) = tb3.reg (rNil M) := by simp [s3, tNil]
    rw [h1, hcPres3 8]; simp [s2, s1, Store.put, htNil]
  have hMulP : (M.C + 2) * (1 + vL + vR) = (M.C + 1) * (1 + vL + vR) + (1 + vL + vR) := by ring
  have q4 := (rAlloc_runs s3 (tA0 M)).mono le_rfl (by omega : s3.size + 1 ≤ P_cap)
  let forkNode := s3.heap.keys.sup Nat.succ
  have hforkFresh : forkNode ∉ s3.heap := fun m => fresh_notMem s3.heap (Finmap.mem_keys.mpr m)
  have hSzIns : ∀ row : Fin 10 → Word, (s3.heap.insert forkNode row).keys.card ≤ P_cap := fun row => by
    rw [keys_insert_card_of_notMem _ (fun m => hforkFresh (Finmap.mem_keys.mp m))]
    change s3.size + 1 ≤ P_cap; omega
  let s4 : Store (TopRegs M) 10 :=
    ⟨Function.update s3.reg (tA0 M) (.ptr forkNode), s3.heap.insert forkNode (fun _ => .nil)⟩
  have hs4Sz : s4.size = s3.size + 1 := by
    change (s3.heap.insert forkNode _).keys.card = s3.heap.keys.card + 1
    rw [keys_insert_card_of_notMem _ (fun m => hforkFresh (Finmap.mem_keys.mp m))]
  have hs4P : s4.size ≤ P_cap := by omega
  have q5 := (rConst_runs s4 (if isProper then 2 else 1) (tA1 M)).mono le_rfl hs4P
  let s5 := s4.put (tA1 M) (.scalar (if isProper then 2 else 1))
  have q6 := (rWrite_runs s5 (tA0 M) 0 (tA1 M) (by simp [s5, s4, Store.put, tA0, tA1]) (Finmap.lookup_insert _)).mono le_rfl hs4P
  let fR0 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar (if isProper then 2 else 1))
  let s6 : Store (TopRegs M) 10 := ⟨s5.reg, s3.heap.insert forkNode fR0⟩
  have hq6 : (⟨s5.reg, s5.heap.insert forkNode (Function.update (fun _ => .nil) 0 (s5.reg (tA1 M)))⟩ : Store (TopRegs M) 10) = s6 := by
    simp [s6, fR0, s5, s4, Store.put]
  rw [hq6] at q6
  have q7 := (rConst_runs s6 0 (tA1 M)).mono le_rfl (hSzIns fR0); let s7 := s6.put (tA1 M) (.scalar 0)
  have q8 := (rWrite_runs s7 (tA0 M) 1 (tA1 M) (by simp [s7, s6, s5, s4, Store.put, tA0, tA1]) (Finmap.lookup_insert _)).mono le_rfl (hSzIns fR0)
  let fR1 := Function.update fR0 1 (.scalar 0)
  let s8 : Store (TopRegs M) 10 := ⟨s7.reg, s3.heap.insert forkNode fR1⟩
  have hq8 : (⟨s7.reg, s7.heap.insert forkNode (Function.update fR0 1 (s7.reg (tA1 M)))⟩ : Store (TopRegs M) 10) = s8 := by
    simp [s8, fR1, s7, s6, Store.put]
  rw [hq8] at q8
  have q9 := (rWrite_runs s8 (tA0 M) 2 (sNil M) (by simp [s8, s7, s6, s5, s4, Store.put, tA0, tA1]) (Finmap.lookup_insert _)).mono le_rfl (hSzIns fR1)
  let fR2 := Function.update fR1 2 .nil
  let s9 : Store (TopRegs M) 10 := ⟨s7.reg, s3.heap.insert forkNode fR2⟩
  have hq9 : (⟨s8.reg, s8.heap.insert forkNode (Function.update fR1 2 (s8.reg (sNil M)))⟩ : Store (TopRegs M) 10) = s9 := by
    have hn : s8.reg (sNil M) = .nil := by simp [s8, s7, s6, s5, s4, Store.put, hs3SNil]
    rw [hn]; simp [s9, fR2, s8]
  rw [hq9] at q9
  have q10 := (rWrite_runs s9 (tA0 M) 3 (tS0 M) (by simp [s9, s7, s6, s5, s4, Store.put, tA0, tA1]) (Finmap.lookup_insert _)).mono le_rfl (hSzIns fR2)
  let fR3 := Function.update fR2 3 (.ptr lNode)
  let s10 : Store (TopRegs M) 10 := ⟨s7.reg, s3.heap.insert forkNode fR3⟩
  have hq10 : (⟨s9.reg, s9.heap.insert forkNode (Function.update fR2 3 (s9.reg (tS0 M)))⟩ : Store (TopRegs M) 10) = s10 := by
    have h0 : s9.reg (tS0 M) = .ptr lNode := by simp [s9, s7, s6, s5, s4, Store.put, hs3S0]
    rw [h0]; simp [s10, fR3, s9]
  rw [hq10] at q10
  have q11 := (rWrite_runs s10 (tA0 M) 4 (tS1 M) (by simp [s10, s7, s6, s5, s4, Store.put, tA0, tA1]) (Finmap.lookup_insert _)).mono le_rfl (hSzIns fR3)
  let fR4 := Function.update fR3 4 (.ptr rNode)
  let s11 : Store (TopRegs M) 10 := ⟨s7.reg, s3.heap.insert forkNode fR4⟩
  have hq11 : (⟨s10.reg, s10.heap.insert forkNode (Function.update fR3 4 (s10.reg (tS1 M)))⟩ : Store (TopRegs M) 10) = s11 := by
    have h1 : s10.reg (tS1 M) = .ptr rNode := by simp [s10, s7, s6, s5, s4, Store.put, hs3S1]
    rw [h1]; simp [s11, fR4, s10]
  rw [hq11] at q11
  have q12 := (rWrite_runs s11 (tA0 M) 5 (topPub M 9) (by simp [s11, s7, s6, s5, s4, Store.put, tA0, tA1]) (Finmap.lookup_insert _)).mono le_rfl (hSzIns fR4)
  let forkRow0 := forkNodeRow isProper 0 none lNode rNode dir
  let s12 : Store (TopRegs M) 10 := ⟨s7.reg, s3.heap.insert forkNode forkRow0⟩
  have hq12 : (⟨s11.reg, s11.heap.insert forkNode (Function.update fR4 5 (s11.reg (topPub M 9)))⟩ : Store (TopRegs M) 10) = s12 := by
    have hd : s11.reg (topPub M 9) = .ptr dir := by
      have h1 : s11.reg (topPub M 9) = s3.reg (topPub M 9) := by simp [s11, s7, s6, s5, s4, Store.put]
      rw [h1]; change tb3.reg (pubReg M 9) = _; exact hdir3
    have hEq : Function.update fR4 5 (.ptr dir) = forkRow0 := forkNodeRow_init isProper lNode rNode dir
    rw [hd, hEq]; simp [s12, s11]
  rw [hq12] at q12
  have hrawHead : tb3.reg (pubReg M 0) = optPtr rawAddrs.head? :=
    packet10_head_eq (reportPacket10_to_packet10 hrawPkt)
  have q13 := (rCopy_runs s12 (topPub M 0) (tA1 M)).mono le_rfl (hSzIns forkRow0)
  let s13 := s12.put (tA1 M) (optPtr rawAddrs.head?)
  have hq13 : s12.put (tA1 M) (s12.reg (topPub M 0)) = s13 := by
    have h0 : s12.reg (topPub M 0) = optPtr rawAddrs.head? := by
      have h1 : s12.reg (topPub M 0) = s3.reg (topPub M 0) := by simp [s12, s7, s6, s5, s4, Store.put]
      rw [h1]; exact hrawHead
    simp [s13, h0]
  rw [hq13] at q13
  have q14 := (rCopy_runs s13 (tA0 M) (tS0 M)).mono le_rfl (hSzIns forkRow0)
  let s14 := s13.put (tS0 M) (.ptr forkNode)
  have hq14 : s13.put (tS0 M) (s13.reg (tA0 M)) = s14 := by
    have h0 : s13.reg (tA0 M) = .ptr forkNode := by simp [s13, s12, s7, s6, s5, s4, Store.put, tA0, tA1]
    simp [s14, h0]
  rw [hq14] at q14
  have q15 := (rClear_runs s14 (tA2 M)).mono le_rfl (hSzIns forkRow0); let s15 := s14.put (tA2 M) .nil
  have q16 := (rClear_runs s15 (tA3 M)).mono le_rfl (hSzIns forkRow0); let s16 := s15.put (tA3 M) .nil
  have q17 := (rClear_runs s16 (tA4 M)).mono le_rfl (hSzIns forkRow0); let s17 := s16.put (tA4 M) .nil
  have hdisML : ownM.Disjoint lh := fun k a b => hdisMO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl b))))))
  have hdisMRh : ownM.Disjoint rh := fun k a b => hdisMO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))
  have hdisMB' : ownM.Disjoint baseRows := fun k a b => hdisMO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))
  have hdisMF : ownM.Disjoint frame := fun k a b => hdisMO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inr b))
  have hdisRL : rawRows.Disjoint lh := fun k a b => hdisRO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl b))))))
  have hdisRRh : rawRows.Disjoint rh := fun k a b => hdisRO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))
  have hdisRB_ : rawRows.Disjoint baseRows := fun k a b => hdisRO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))
  have hdisRF_ : rawRows.Disjoint frame := fun k a b => hdisRO k a (by change k ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inr b))
  have hdisF_all : ((∅ : Rows 10).insert forkNode forkRow0).Disjoint s3.heap := fun k a b => by
    rcases Finmap.mem_insert.mp a with rfl | h0
    · exact hforkFresh b
    · exact (Finmap.notMem_empty h0).elim
  have hdisFL : ((∅ : Rows 10).insert forkNode forkRow0).Disjoint lh := fun k a b =>
    hdisF_all k a (by rw [hs3Heap]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl b))))))))
  have hdisFR : ((∅ : Rows 10).insert forkNode forkRow0).Disjoint rh := fun k a b =>
    hdisF_all k a (by rw [hs3Heap]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))))
  have hdisFB : ((∅ : Rows 10).insert forkNode forkRow0).Disjoint baseRows := fun k a b =>
    hdisF_all k a (by rw [hs3Heap]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))
  have hdisFRaw : ((∅ : Rows 10).insert forkNode forkRow0).Disjoint rawRows := fun k a b =>
    hdisF_all k a (by rw [hs3Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))
  have hdisFMF : ((∅ : Rows 10).insert forkNode forkRow0).Disjoint (ownM ∪ frame) := fun k a b =>
    hdisF_all k a (by
      rw [hs3Heap]
      rcases Finmap.mem_union.mp b with bm | bf
      · exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl bm)))
      · exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr bf))))
  have hrawPktRestr : ReportPacket10 fd rawRows loc (optPtr rawAddrs.head?) (UpperChain (l.pts ∪ r.pts)) rawAddrs := by
    rw [← hIvis, ← hrawHead]
    refine reportPacket10_restrict hrawPkt fun a ha => ?_
    have haR : a ∈ rawRows := Finmap.mem_keys.mp (hrawKeys ▸ List.mem_toFinset.mpr ha)
    have hnM : a ∉ ownM := fun m => hdisMR a m haR
    rw [hheap3, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haR)), Finmap.lookup_union_right hnM]
  have hs17Heap : s17.base.heap = (∅ : Rows 10).insert forkNode forkRow0 ∪ (lh ∪ rh) ∪ baseRows ∪ rawRows ∪ (ownM ∪ frame) := by
    change s3.heap.insert forkNode forkRow0 = _
    rw [hs3Heap]; apply Finmap.ext_lookup; intro k
    by_cases hk : k = forkNode
    · subst hk; simp
    rw [Finmap.lookup_insert_of_ne _ hk]
    have hnF : k ∉ (∅ : Rows 10).insert forkNode forkRow0 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
    by_cases hL_ : k ∈ lh
    · have hnM : k ∉ ownM := fun m => hdisML k m hL_
      have hnRaw : k ∉ rawRows := fun m => hdisRL k m hL_
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hnF, hL_, hnM, hnRaw]
    by_cases hR_ : k ∈ rh
    · have hnM : k ∉ ownM := fun m => hdisMRh k m hR_
      have hnRaw : k ∉ rawRows := fun m => hdisRRh k m hR_
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hnF, hL_, hR_, hnM, hnRaw]
    by_cases hB : k ∈ baseRows
    · have hnM : k ∉ ownM := fun m => hdisMB' k m hB
      have hnRaw : k ∉ rawRows := fun m => hdisRB_ k m hB
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hnF, hL_, hR_, hB, hnM, hnRaw]
    by_cases hRaw : k ∈ rawRows
    · have hnM : k ∉ ownM := fun m => hdisMR k m hRaw
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hnF, hL_, hR_, hB, hRaw, hnM]
    by_cases hM : k ∈ ownM
    · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hnF, hL_, hR_, hB, hRaw, hM]
    · simp [Finmap.lookup_union_right, hnF, hL_, hR_, hB, hRaw, hM]
  have hs17Cap : s17.base.size + (UpperChain (l.pts ∪ r.pts)).length ≤ P_cap := by
    have h1 : s17.base.size = s4.size := by
      change (s3.heap.insert forkNode forkRow0).keys.card = (s3.heap.insert forkNode (fun _ => .nil)).keys.card
      rw [keys_insert_card_of_notMem _ (fun m => hforkFresh (Finmap.mem_keys.mp m)),
        keys_insert_card_of_notMem _ (fun m => hforkFresh (Finmap.mem_keys.mp m))]
    have h2 : (UpperChain (l.pts ∪ r.pts)).length ≤ vL + vR := upperChain_union_len_le
    omega
  have hRunA :=
    seqList_cons_le (sNil M) q1 (seqList_cons_le (sNil M) q2 (seqList_cons_le (sNil M) q3
    (seqList_cons_le (sNil M) q4 (seqList_cons_le (sNil M) q5 (seqList_cons_le (sNil M) q6
    (seqList_cons_le (sNil M) q7 (seqList_cons_le (sNil M) q8 (seqList_cons_le (sNil M) q9
    (seqList_cons_le (sNil M) q10 (seqList_cons_le (sNil M) q11 (seqList_cons_le (sNil M) q12
    (seqList_cons_le (sNil M) q13 (seqList_cons_le (sNil M) q14 (seqList_cons_le (sNil M) q15
    (seqList_pair_le (sNil M) q16 q17)))))))))))))))
  rw [hIL, hIR] at hwCreate
  refine ⟨s17, forkNode, dir, phiM, _, loc, ownM, rawRows, rawAddrs,
    hRunA, by omega, hs17Cap, hs17Heap, hrepM, hrawPktRestr, hrawKeys, hrawNd,
    hdisFL, hdisFR, hdisFB, hdisFRaw, hdisFMF,
    hdisML, hdisMRh, hdisMB', hdisMF, hdisRL, hdisRRh, hdisRB_, hdisRF_, hdisMR,
    by simp [s17, s16, s15, s14, s13, s12, s7, s6, s5, s4, Store.put, tA0, tA1, tA2, tA3, tA4],
    by simp [s17, s16, s15, s14, s13, Store.put, tA1, tA2, tA3, tA4],
    by simp [s17, s16, s15, Store.put, tA2, tA3, tA4],
    by simp [s17, s16, Store.put, tA3, tA4],
    by simp [s17, Store.put, tA4],
    by simp [s17, s16, s15, s14, s13, s12, s7, s6, s5, s4, Store.put, tA0, tA1, tA2, tA3, tA4, hs3TNil],
    by simp [s17, s16, s15, s14, Store.put],
    by simp [s17, s16, s15, s14, s13, s12, s7, s6, s5, s4, Store.put, hs3S2],
    by simp [s17, s16, s15, s14, s13, s12, s7, s6, s5, s4, Store.put, hs3SNil]⟩

private theorem joinMakeFork_runs (M : PhysMerger) (isProper : Bool) {live : ℕ → Bool}
    {fl fr : Form} {l r : TNode M} {lNode rNode : ℕ}
    {topL topR : ℕ → Option ℕ} {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR : Option ℕ}
    {lh rh baseRows frame : Rows 10}
    (hvL : l.Valid M) (hvR : r.Valid M)
    (hdisA : Disjoint l.addrs r.addrs) (hdisV : Disjoint (vertexFinset l.pts) (vertexFinset r.pts))
    (hL : TreeRep M fl l lNode (fun _ => none) topL leafL headL lh)
    (hR : TreeRep M fr r rNode (fun _ => none) topR leafR headR rh)
    (hsbL : SubBase live l (fun _ => none) topL leafL baseRows)
    (hsbR : SubBase live r (fun _ => none) topR leafR baseRows)
    (hdisLR : lh.Disjoint rh) (hdisLB : lh.Disjoint baseRows) (hdisLF : lh.Disjoint frame)
    (hdisRB : rh.Disjoint baseRows) (hdisRF : rh.Disjoint frame) (hdisBF : baseRows.Disjoint frame)
    {s : Store (TopRegs M) 10}
    (hheap : s.heap = lh ∪ rh ∪ baseRows ∪ frame)
    (hS0 : s.reg (tS0 M) = .ptr lNode) (hS1 : s.reg (tS1 M) = .ptr rNode)
    (hsNil : s.reg (sNil M) = .nil) (htNil : s.reg (tNil M) = .nil) :
    let vL := (UpperChain l.pts).length
    let vR := (UpperChain r.pts).length
    ∃ (t : Store (TopRegs M) 10) (forkNode dir phiM wFork : ℕ) (loc : LocatorTable)
      (ownM thF baseRows' : Rows 10) (topF : ℕ → Option ℕ) (headF : Option ℕ),
      let leafF := fun b => if b ∈ l.addrs then leafL b else leafR b
      let fNode := TNode.fork l r dir loc phiM ownM
      (joinMakeForkCode isProper M).Runs s t wFork (s.size + (M.C + 2) * (1 + vL + vR) + 5) ∧
      wFork + phiM ≤ M.C * (1 + vL + vR) + 75 * (UpperChain (l.pts ∪ r.pts)).length + 100 ∧
      t.heap = thF ∪ baseRows' ∪ frame ∧
      thF.Disjoint baseRows' ∧ thF.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      fNode.Valid M ∧
      TreeRep M (.branch isProper fl fr) fNode forkNode (fun _ => none) topF leafF headF thF ∧
      SubBase live fNode (fun _ => none) topF leafF baseRows' ∧
      baseRows'.keys = baseRows.keys ∧
      (∀ b row row', baseRows.lookup b = some row → baseRows'.lookup b = some row' →
        row' 0 = row 0 ∧ row' 1 = row 1 ∧ row' 2 = row 2 ∧ row' 3 = row 3 ∧
        row' 4 = row 4 ∧ row' 5 = row 5 ∧ row' 6 = row 6 ∧ row' 7 = row 7 ∧ row' 9 = row 9 ∧
        (b ∉ (UpperChain (l.pts ∪ r.pts)).map (TNode.forkDir l r).base → row' 8 = row 8)) ∧
      (∀ b, b ∉ l.addrs → b ∉ r.addrs → topF b = none) ∧
      t.reg (tS0 M) = .ptr forkNode ∧
      t.reg (tS2 M) = s.reg (tS2 M) ∧
      t.reg (sNil M) = .nil ∧
      t.reg (tNil M) = .nil := by
  intro vL vR
  set P_cap := s.size + (M.C + 2) * (1 + vL + vR) + 5
  obtain ⟨s17, forkNode, dir, phiM, wA, loc, ownM, rawRows, rawAddrs,
      hRunA, hwA, hs17Cap, hs17Heap, hrepM, hrawPktRestr, hrawKeys, hrawNd,
      hdisFL, hdisFR, hdisFB, hdisFRaw, hdisFMF,
      hdisML, hdisMRh, hdisMB', hdisMF, hdisRL, hdisRRh, hdisRB_, hdisRF_, hdisMR,
      hs17A0, hs17A1, hs17A2, hs17A3, hs17A4, hs17TNil, hs17S0, hs17S2, hs17SNil⟩ :=
    joinMakeForkA_runs M isProper hvL hvR hdisA hdisV hL hR hsbL hsbR
      hdisLR hdisLB hdisLF hdisRB hdisRF hdisBF hheap hS0 hS1 hsNil htNil
  let fd := TNode.forkDir l r
  let forkRow0 := forkNodeRow isProper 0 none lNode rNode dir
  have hfdL : ∀ q ∈ vertexFinset l.pts, fd.base q = l.handleOf q := fun q hq => by
    simp only [fd, TNode.forkDir, eq_true hq, ↓reduceIte]
  have hfdR : ∀ q ∈ vertexFinset r.pts, fd.base q = r.handleOf q := fun q hq => by
    have hnl : q ∉ vertexFinset l.pts := fun m => Finset.disjoint_left.mp hdisV m hq
    simp only [fd, TNode.forkDir, eq_false hnl, ↓reduceIte]
  have hBaseR : ∀ q ∈ UpperChain (l.pts ∪ r.pts),
      let b := fd.base q
      let leafB := if b ∈ l.addrs then leafL b else leafR b
      let topB := if b ∈ l.addrs then topL b else topR b
      ∃ row, baseRows.lookup b = some row ∧ row 6 = optPtr (leafB.map Prod.fst) ∧ row 8 = optPtr topB := by
    intro q hqU
    have hqV : q ∈ vertexFinset l.pts ∨ q ∈ vertexFinset r.pts := by
      have h1 : q ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
      rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp h1)) with hl | hr
      · exact .inl (visible_in_child subset_union_left hl h1)
      · exact .inr (visible_in_child subset_union_right hr h1)
    rcases hqV with hqL | hqR
    · have hfb : fd.base q = l.handleOf q := hfdL q hqL
      have he : (l.handleOf q, q) ∈ l.elems := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqL))
      have hInL : l.handleOf q ∈ l.addrs := mem_image_of_mem Prod.fst he
      obtain ⟨row, lk, _, _, _, r6, _, r8⟩ := hsbL (l.handleOf q, q) he
      refine ⟨row, by rw [hfb]; exact lk, by simp [hfb, hInL, r6], by simp [hfb, hInL, r8 rfl]⟩
    · have hfb : fd.base q = r.handleOf q := hfdR q hqR
      have he : (r.handleOf q, q) ∈ r.elems := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqR))
      have hInR : r.handleOf q ∈ r.addrs := mem_image_of_mem Prod.fst he
      have hNotL : r.handleOf q ∉ l.addrs := fun m => Finset.disjoint_left.mp hdisA m hInR
      obtain ⟨row, lk, _, _, _, r6, _, r8⟩ := hsbR (r.handleOf q, q) he
      refine ⟨row, by rw [hfb]; exact lk, by simp [hfb, hNotL, r6], by simp [hfb, hNotL, r8 rfl]⟩
  obtain ⟨tb18, entryRows', lh', rh', baseRows', segList, abL', abR',
      q18b, hheap18, hforkNotE', hlh'K, hrh'K, hb'K, hdisEL', hdisER', hdisEB', hdisEO', hdisEMF',
      hsegMap, hDll', hL', hR', habL', habR', hb'Out, hb'In, hA4Sp, hpres18⟩ :=
    spliceReport_runs M (above := fun _ => none) (A := []) (B := []) (R := UpperChain (l.pts ∪ r.pts)) (tailWord := .nil)
      hvL hvR hdisA hdisV hL hR (fun _ h => h) (upperChain_nodup' _) (fun _ _ => rfl) hBaseR
      ⟨rfl, rfl⟩ Finmap.notMem_empty (by simp [forkNodeRow, mkRow])
      (by simp [forkNodeRow, mkRow, optPtr]) (by simp [forkNodeRow, mkRow])
      hrawPktRestr hdisLR hdisFL hdisFR hdisFB hdisFRaw hdisFMF
      hdisLB hdisRL.symm (rows_disjoint_union_right.mpr ⟨hdisML.symm, hdisLF⟩)
      hdisRB hdisRRh.symm (rows_disjoint_union_right.mpr ⟨hdisMRh.symm, hdisRF⟩)
      hdisRB_.symm (rows_disjoint_union_right.mpr ⟨hdisMB'.symm, hdisBF⟩)
      (rows_disjoint_union_right.mpr ⟨hdisMR.symm, hdisRF_⟩)
      hs17Heap hs17A0 hs17A1 hs17A2 hs17A3 hs17A4 hs17TNil
  have q18 := (bank4_runs q18b).mono le_rfl hs17Cap
  let s18 := tb18.extend s17.extra
  have hs18Sz : s18.size ≤ P_cap := by
    obtain ⟨_, _, tr⟩ := q18b
    exact (trace_end_card_le tr).trans hs17Cap
  let headF := segList.head?.map Prod.fst
  let forkRow' := forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headF lNode rNode dir
  have hforkRowUpd : Function.update (Function.update forkRow0 1 (.scalar (([] ++ segList ++ []).length : ℝ))) 2 (optPtr headF) = forkRow' := by
    have hlen : ([] ++ segList ++ []).length = (UpperChain (l.pts ∪ r.pts)).length := by
      simpa using congrArg List.length hsegMap
    rw [hlen]; funext k; fin_cases k <;> simp [forkRow0, forkRow', forkNodeRow, mkRow, optPtr]
  let rawRows' := updField rawRows rawAddrs.getLast? 1 .nil
  obtain ⟨hraw'Keys, hraw'Sp0⟩ := spine_updField_last_nil hrawNd (packet10_to_spine (reportPacket10_to_packet10 hrawPktRestr))
  let thF := (entryRows' ∪ ownM ∪ lh' ∪ rh').insert forkNode forkRow'
  have hdisLR' : lh'.Disjoint rh' := fun k a b =>
    hdisLR k (Finmap.mem_keys.mp (hlh'K ▸ Finmap.mem_keys.mpr a)) (Finmap.mem_keys.mp (hrh'K ▸ Finmap.mem_keys.mpr b))
  have hdisML' : ownM.Disjoint lh' := fun k a b => hdisML k a (Finmap.mem_keys.mp (hlh'K ▸ Finmap.mem_keys.mpr b))
  have hdisMR' : ownM.Disjoint rh' := fun k a b => hdisMRh k a (Finmap.mem_keys.mp (hrh'K ▸ Finmap.mem_keys.mpr b))
  have hdisEM' : entryRows'.Disjoint ownM := fun k a b =>
    hdisEMF' k (Finmap.mem_insert.mpr (.inr a)) (Finmap.mem_union.mpr (.inl b))
  have hdisEF' : entryRows'.Disjoint frame := fun k a b =>
    hdisEMF' k (Finmap.mem_insert.mpr (.inr a)) (Finmap.mem_union.mpr (.inr b))
  have hdisEL'' : entryRows'.Disjoint lh' := fun k a b => hdisEL' k (Finmap.mem_insert.mpr (.inr a)) b
  have hdisER'' : entryRows'.Disjoint rh' := fun k a b => hdisER' k (Finmap.mem_insert.mpr (.inr a)) b
  have hdisLB' : lh'.Disjoint baseRows' := fun k a b =>
    hdisLB k (Finmap.mem_keys.mp (hlh'K ▸ Finmap.mem_keys.mpr a)) (Finmap.mem_keys.mp (hb'K ▸ Finmap.mem_keys.mpr b))
  have hdisRB' : rh'.Disjoint baseRows' := fun k a b =>
    hdisRB k (Finmap.mem_keys.mp (hrh'K ▸ Finmap.mem_keys.mpr a)) (Finmap.mem_keys.mp (hb'K ▸ Finmap.mem_keys.mpr b))
  have hdisMB'' : ownM.Disjoint baseRows' := fun k a b =>
    hdisMB' k a (Finmap.mem_keys.mp (hb'K ▸ Finmap.mem_keys.mpr b))
  have hdisLF' : lh'.Disjoint frame := fun k a b => hdisLF k (Finmap.mem_keys.mp (hlh'K ▸ Finmap.mem_keys.mpr a)) b
  have hdisRF'' : rh'.Disjoint frame := fun k a b => hdisRF k (Finmap.mem_keys.mp (hrh'K ▸ Finmap.mem_keys.mpr a)) b
  have hdisBF' : baseRows'.Disjoint frame := fun k a b => hdisBF k (Finmap.mem_keys.mp (hb'K ▸ Finmap.mem_keys.mpr a)) b
  have hdisThFB : thF.Disjoint baseRows' := fun k a b => by
    rcases Finmap.mem_insert.mp a with hkEq | a1
    · exact hdisEB' k (hkEq ▸ Finmap.mem_insert.mpr (.inl rfl)) b
    · rcases Finmap.mem_union.mp a1 with a2 | hR_
      · rcases Finmap.mem_union.mp a2 with a3 | hL_
        · rcases Finmap.mem_union.mp a3 with hE | hM
          · exact hdisEB' k (Finmap.mem_insert.mpr (.inr hE)) b
          · exact hdisMB'' k hM b
        · exact hdisLB' k hL_ b
      · exact hdisRB' k hR_ b
  have hdisThFF : thF.Disjoint frame := fun k a b => by
    rcases Finmap.mem_insert.mp a with hkEq | a1
    · exact hdisEMF' k (hkEq ▸ Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_union.mpr (.inr b))
    · rcases Finmap.mem_union.mp a1 with a2 | hR_
      · rcases Finmap.mem_union.mp a2 with a3 | hL_
        · rcases Finmap.mem_union.mp a3 with hE | hM
          · exact hdisEF' k hE b
          · exact hdisMF k hM b
        · exact hdisLF' k hL_ b
      · exact hdisRF'' k hR_ b
  have hdisRawAll : rawRows'.Disjoint (thF ∪ baseRows' ∪ frame) := fun k a b => by
    have ha : k ∈ rawRows := Finmap.mem_keys.mp (hraw'Keys ▸ Finmap.mem_keys.mpr a)
    rcases Finmap.mem_union.mp b with b1 | hF
    · rcases Finmap.mem_union.mp b1 with hT | hB
      · rcases Finmap.mem_insert.mp hT with hkEq | t1
        · exact hdisEO' k (hkEq ▸ Finmap.mem_insert.mpr (.inl rfl)) a
        · rcases Finmap.mem_union.mp t1 with t2 | hR_
          · rcases Finmap.mem_union.mp t2 with t3 | hL_
            · rcases Finmap.mem_union.mp t3 with hE | hM
              · exact hdisEO' k (Finmap.mem_insert.mpr (.inr hE)) a
              · exact hdisMR k hM ha
            · exact hdisRL k ha (Finmap.mem_keys.mp (hlh'K ▸ Finmap.mem_keys.mpr hL_))
          · exact hdisRRh k ha (Finmap.mem_keys.mp (hrh'K ▸ Finmap.mem_keys.mpr hR_))
      · exact hdisRB_ k ha (Finmap.mem_keys.mp (hb'K ▸ Finmap.mem_keys.mpr hB))
    · exact hdisRF_ k ha hF
  have hs18Heap : s18.heap = rawRows' ∪ (thF ∪ baseRows' ∪ frame) := by
    change tb18.heap = _
    have hEqF : Function.update (Function.update forkRow0 1 (.scalar (([] ++ segList ++ []).length : ℝ))) 2
        (optPtr (([] ++ segList ++ []).head?.map Prod.fst)) = forkRow' := by simpa [headF] using hforkRowUpd
    have hdisEO'' : (entryRows'.insert forkNode forkRow').Disjoint rawRows' := hEqF ▸ hdisEO'
    rw [hheap18, hEqF]; apply Finmap.ext_lookup; intro k
    by_cases hRaw : k ∈ rawRows'
    · have hnTh : k ∉ thF := fun m => hdisRawAll k hRaw (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl m))))
      have hnB : k ∉ baseRows' := fun m => hdisRawAll k hRaw (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr m))))
      have hnE : k ∉ entryRows'.insert forkNode forkRow' := fun m => hdisEO'' k m hRaw
      have hnLR : k ∉ lh' ∪ rh' := fun m =>
        (Finmap.mem_union.mp m).elim (fun x => hnTh (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr x)))))))
          (fun x => hnTh (Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr x)))))
      simp [rawRows', Finmap.lookup_union_left, Finmap.lookup_union_right, hRaw, hnE, hnLR, hnB]
    · by_cases hk : k = forkNode
      · rw [hk]
        have hRawF : forkNode ∉ rawRows' := hk ▸ hRaw
        have hInE : forkNode ∈ entryRows'.insert forkNode forkRow' := Finmap.mem_insert.mpr (.inl rfl)
        have hInT : forkNode ∈ thF := Finmap.mem_insert.mpr (.inl rfl)
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hInE)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hInE)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hInE)),
          Finmap.lookup_union_left hInE, Finmap.lookup_insert,
          Finmap.lookup_union_right hRawF,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hInT)),
          Finmap.lookup_union_left hInT]
        simp [thF]
      · have hnE1 : k ∉ entryRows'.insert forkNode forkRow' ↔ k ∉ entryRows' := by simp [hk]
        by_cases hE : k ∈ entryRows'
        · have hE1 : k ∈ entryRows'.insert forkNode forkRow' := Finmap.mem_insert.mpr (.inr hE)
          have hT : k ∈ thF := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hE)))))))
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hE1)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hE1)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hE1)),
            Finmap.lookup_union_left hE1, Finmap.lookup_insert_of_ne _ hk,
            Finmap.lookup_union_right hRaw,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hT)),
            Finmap.lookup_union_left hT]
          simp [thF, Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_left, hE]
        · have hnE : k ∉ entryRows'.insert forkNode forkRow' := hnE1.mpr hE
          by_cases hL_ : k ∈ lh'
          · have hnM : k ∉ ownM := fun m => hdisML' k m hL_
            have hT : k ∈ thF := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hL_)))))
            rw [Finmap.lookup_union_right hRaw,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hT)),
              Finmap.lookup_union_left hT]
            simp [thF, Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_left, Finmap.lookup_union_right,
              hE, hnE, hL_, hnM]
          · by_cases hR_ : k ∈ rh'
            · have hnM : k ∉ ownM := fun m => hdisMR' k m hR_
              have hT : k ∈ thF := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hR_)))
              rw [Finmap.lookup_union_right hRaw,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hT)),
                Finmap.lookup_union_left hT]
              simp [thF, Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_left, Finmap.lookup_union_right,
                hE, hnE, hL_, hR_, hnM]
            · by_cases hB : k ∈ baseRows'
              · have hnT : k ∉ thF := fun m => hdisThFB k m hB
                rw [Finmap.lookup_union_right hRaw,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hB)),
                  Finmap.lookup_union_right hnT]
                simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hnE, hL_, hR_, hB]
              · by_cases hM : k ∈ ownM
                · have hT : k ∈ thF := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hM)))))))
                  have hRaw' : k ∉ updField rawRows rawAddrs.getLast? 1 .nil := hRaw
                  rw [Finmap.lookup_union_right hRaw,
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hT)),
                    Finmap.lookup_union_left hT]
                  simp [thF, Finmap.lookup_insert_of_ne _ hk, Finmap.lookup_union_left, Finmap.lookup_union_right,
                    hE, hnE, hL_, hR_, hB, hRaw', hM]
                · have hnT : k ∉ thF := fun m =>
                    (Finmap.mem_insert.mp m).elim hk fun m1 =>
                      (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hE hM) hL_) hR_
                  have hRaw' : k ∉ updField rawRows rawAddrs.getLast? 1 .nil := hRaw
                  rw [Finmap.lookup_union_right hRaw,
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnT hB)]
                  simp [Finmap.lookup_union_right, hnE, hL_, hR_, hB, hRaw', hM]
  have hA4Eq : s18.reg (tA4 M) = optPtr rawAddrs.head? := by
    have h1 : s18.reg (tA4 M) = tb18.reg (rA4 M) := by simp [s18, tA4]
    rw [h1, hA4Sp]; cases rawAddrs <;> rfl
  obtain ⟨s19, q19, hs19Heap, _, hs19SNil, hs19Pres⟩ :=
    freeSpine_runs 1 (tA4 M) (tA5 M) (sNil M)
      (by intro h; have := congrArg Fin.val h; simp [tA4, tA5, liftReg, cReg] at this)
      (by simp) (by simp) hs18Heap hdisRawAll (hraw'Keys.trans hrawKeys) hrawNd (hA4Eq.symm ▸ hraw'Sp0)
  let fNode := TNode.fork l r dir loc phiM ownM
  have hfValid : fNode.Valid M := ⟨hvL, hvR, hdisA, hdisV, hrepM⟩
  have hforkNotIn : forkNode ∉ entryRows' ∪ ownM ∪ lh' ∪ rh' := fun m => by
    simp only [Finmap.mem_union] at m
    rcases m with (((hE | hM) | hL_) | hR_)
    · exact hforkNotE' hE
    · exact hdisEMF' forkNode (Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_union.mpr (.inl hM))
    · exact hdisEL' forkNode (Finmap.mem_insert.mpr (.inl rfl)) hL_
    · exact hdisER' forkNode (Finmap.mem_insert.mpr (.inl rfl)) hR_
  have hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts), ∃ a, (a, q) ∈ segList := by
    intro q hq
    have hm : q ∈ segList.map Prod.snd := hsegMap.symm ▸ hq
    obtain ⟨⟨a, q'⟩, ha, heq⟩ := List.mem_map.mp hm
    exact ⟨a, (show q' = q from heq) ▸ ha⟩
  have hfdEq : ∀ q ∈ UpperChain (l.pts ∪ r.pts), fNode.handleOf q = fd.base q := by
    intro q hqU
    have hqV : q ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
    have hqVf : q ∈ vertexFinset fNode.pts := by simpa [fNode] using hqV
    rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hqV)) with hl | hr
    · have hqL : q ∈ vertexFinset l.pts := visible_in_child subset_union_left hl hqV
      rw [hfdL q hqL]
      exact (hfValid.handleOf_eq hqVf (Finset.mem_union_left _ (TNode.handleOf_mem hl))).symm
    · have hqR : q ∈ vertexFinset r.pts := visible_in_child subset_union_right hr hqV
      rw [hfdR q hqR]
      exact (hfValid.handleOf_eq hqVf (Finset.mem_union_right _ (TNode.handleOf_mem hr))).symm
  have hfindEq : ∀ b, segList.find? (fun eq_ => fNode.handleOf eq_.2 == b) =
      segList.find? (fun eq_ => fd.base eq_.2 == b) := fun b =>
    list_find?_congr fun eq_ heq => by rw [hfdEq eq_.2 (hsegMap ▸ List.mem_map_of_mem heq)]
  have hDllF : DLL (fun q n p =>
      let b := fNode.handleOf q
      let side := decide (q ∈ vertexFinset r.pts)
      let below := if side then topR b else topL b
      locEntryRow b n p (loc.locate q) forkNode side below none)
      entryRows' none headF segList := by
    have h1 : DLL (fun q n p =>
        let b := fd.base q
        let side := decide (q ∈ vertexFinset r.pts)
        let below := if side then topR b else topL b
        locEntryRow b n p (loc.locate q) forkNode side below none)
        entryRows' none headF segList := by simpa [headF] using hDll'
    exact dll_congr (fun x hx n p => by dsimp only; rw [hfdEq x.2 (hsegMap ▸ List.mem_map_of_mem hx)]) h1
  have habLEq : abL' = (fun b => if b ∈ l.addrs then (segList.find? (fun eq_ => fNode.handleOf eq_.2 == b)).map Prod.fst else none) := by
    funext b; rw [habL' b, hfindEq b]; cases segList.find? (fun eq_ => fd.base eq_.2 == b) <;> simp
  have habREq : abR' = (fun b => if b ∈ r.addrs then (segList.find? (fun eq_ => fNode.handleOf eq_.2 == b)).map Prod.fst else none) := by
    funext b; rw [habR' b, hfindEq b]; cases segList.find? (fun eq_ => fd.base eq_.2 == b) <;> simp
  have hTrF : TreeRep M (.branch isProper fl fr) fNode forkNode (fun _ => none)
      (fun b => match segList.find? (fun eq_ => fNode.handleOf eq_.2 == b) with
        | some eq_ => some eq_.1
        | none => if b ∈ l.addrs then topL b else topR b)
      (fun b => if b ∈ l.addrs then leafL b else leafR b) headF thF :=
    TreeRep.fork isProper fl fr l r dir loc phiM ownM forkNode lNode rNode (fun _ => none)
      topL topR leafL leafR headL headR headF lh' rh' entryRows' segList
      hsegMap hDllF hEntryAddr (habLEq ▸ hL') (habREq ▸ hR')
      hdisLR' hdisML' hdisMR' hdisEL'' hdisER'' hdisEM' hforkNotIn (fun _ h => (h rfl).elim)
  let topF := fun b => match segList.find? (fun eq_ => fNode.handleOf eq_.2 == b) with
    | some eq_ => some eq_.1
    | none => if b ∈ l.addrs then topL b else topR b
  have hSubBaseF : SubBase live fNode (fun _ => none) topF (fun b => if b ∈ l.addrs then leafL b else leafR b) baseRows' := by
    intro e he
    have heBase : ∃ row0, baseRows.lookup e.1 = some row0 ∧
        row0 0 = .scalar e.2.1 ∧ row0 1 = .scalar e.2.2 ∧
        row0 3 = (if live e.1 then .nil else .scalar 1) ∧
        row0 6 = optPtr ((if e.1 ∈ l.addrs then leafL e.1 else leafR e.1).map Prod.fst) ∧
        row0 7 = optPtr ((if e.1 ∈ l.addrs then leafL e.1 else leafR e.1).map Prod.snd) ∧
        row0 8 = optPtr (if e.1 ∈ l.addrs then topL e.1 else topR e.1) := by
      rcases Finset.mem_union.mp he with heL | heR
      · have hInL : e.1 ∈ l.addrs := mem_image_of_mem Prod.fst heL
        obtain ⟨row0, lk, r0, r1, r3, r6, r7, r8⟩ := hsbL e heL
        exact ⟨row0, lk, r0, r1, r3, by simp [hInL, r6], by simp [hInL, r7], by simp [hInL, r8 rfl]⟩
      · have hInR : e.1 ∈ r.addrs := mem_image_of_mem Prod.fst heR
        have hNotL : e.1 ∉ l.addrs := fun m => Finset.disjoint_left.mp hdisA m hInR
        obtain ⟨row0, lk, r0, r1, r3, r6, r7, r8⟩ := hsbR e heR
        exact ⟨row0, lk, r0, r1, r3, by simp [hNotL, r6], by simp [hNotL, r7], by simp [hNotL, r8 rfl]⟩
    obtain ⟨row0, lk0, r0, r1, r3, r6, r7, r8⟩ := heBase
    cases hfind : segList.find? (fun eq_ => fNode.handleOf eq_.2 == e.1) with
    | some eq_ =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hqU : eq_.2 ∈ UpperChain (l.pts ∪ r.pts) := hsegMap ▸ List.mem_map_of_mem hmem
      have hbeq : fd.base eq_.2 = e.1 := (hfdEq eq_.2 hqU).symm.trans (beq_iff_eq.mp (by simpa using List.find?_some hfind))
      have hlk' := hb'In eq_.1 eq_.2 hmem row0 (by rw [hbeq]; exact lk0)
      rw [hbeq] at hlk'
      refine ⟨Function.update row0 8 (.ptr eq_.1), hlk', by simp [r0], by simp [r1], by simp [r3],
        by simp [r6], by simp [r7], fun _ => by simp [topF, hfind, optPtr]⟩
    | none =>
      have hnotR : e.1 ∉ (UpperChain (l.pts ∪ r.pts)).map fd.base := by
        intro hm
        obtain ⟨q, hqU, hqh⟩ := List.mem_map.mp hm
        obtain ⟨a, ha⟩ := hEntryAddr q hqU
        have hn := List.find?_eq_none.mp hfind (a, q) ha
        simp [hfdEq q hqU, hqh] at hn
      have hlk' : baseRows'.lookup e.1 = some row0 := (hb'Out e.1 hnotR).trans lk0
      exact ⟨row0, hlk', r0, r1, r3, r6, r7, fun _ => by simp [topF, hfind, r8]⟩
  have hFieldsKeep : ∀ b row row', baseRows.lookup b = some row → baseRows'.lookup b = some row' →
      row' 0 = row 0 ∧ row' 1 = row 1 ∧ row' 2 = row 2 ∧ row' 3 = row 3 ∧
      row' 4 = row 4 ∧ row' 5 = row 5 ∧ row' 6 = row 6 ∧ row' 7 = row 7 ∧ row' 9 = row 9 ∧
      (b ∉ (UpperChain (l.pts ∪ r.pts)).map fd.base → row' 8 = row 8) := by
    intro b row row' lk lk'
    by_cases hIn : b ∈ (UpperChain (l.pts ∪ r.pts)).map fd.base
    · obtain ⟨q, hqU, hqb⟩ := List.mem_map.mp hIn
      obtain ⟨a, ha⟩ := hEntryAddr q hqU
      have hlk2 := hb'In a q ha row (by rw [hqb]; exact lk)
      rw [hqb] at hlk2
      obtain rfl := Option.some.inj (lk'.symm.trans hlk2)
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        fun hn => (hn hIn).elim⟩
    · have hlk2 : baseRows'.lookup b = some row := (hb'Out b hIn).trans lk
      obtain rfl := Option.some.inj (lk'.symm.trans hlk2)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have hRunB := (Routine.seq_runs (sNil M) q18 (q19.mono le_rfl hs18Sz)).mono le_rfl (max_le le_rfl le_rfl)
  have hRun := (Routine.seq_runs (sNil M) hRunA hRunB).mono le_rfl (max_le le_rfl le_rfl)
  have hrawLenEq : rawAddrs.length = (UpperChain (l.pts ∪ r.pts)).length :=
    (packet10_length (reportPacket10_to_packet10 hrawPktRestr)).symm
  dsimp only [vL, vR] at hwA ⊢
  refine ⟨s19, forkNode, dir, phiM, _, loc, ownM, thF, baseRows', topF, headF,
    hRun, by omega, hs19Heap, hdisThFB, hdisThFF, hdisBF', hfValid, hTrF, hSubBaseF,
    hb'K, hFieldsKeep,
    fun b hnl hnr => treeRep_topIn_none_of_notMem hTrF (by simp [fNode, TNode.addrs_fork, hnl, hnr]),
    by rw [hs19Pres (tS0 M) (by simp) (by simp) (by simp)]; simpa [s18, tS0] using hs17S0,
    by rw [hs19Pres (tS2 M) (by simp) (by simp) (by simp)]; simpa [s18, tS2] using hs17S2,
    hs19SNil,
    by
      rw [hs19Pres (tNil M) (by intro h; have := congrArg Fin.val h; simp [tNil, tA4, liftReg, cReg] at this)
        (by intro h; have := congrArg Fin.val h; simp [tNil, tA5, liftReg, cReg] at this) (by simp)]
      have h1 : s18.reg (tNil M) = tb18.reg (rNil M) := by simp [s18, tNil]
      have h2 : tb18.reg (rNil M) = s17.base.reg (rNil M) := hpres18 8
      rw [h1, h2]; exact hs17TNil⟩

/-! ### Phase 3: Peak-Space Envelope, `CheckExtractor`, `buildRootChain`, and Top-Level `join_runs` -/

private theorem generated_pos {f : Form} {n : ℕ} (g : Generated f n) : 1 ≤ n := by
  induction g with
  | singleton => exact le_rfl
  | join _ _ iha ihb => omega

private theorem newlyVisible_len_le {A B : Finset Point} :
    (newlyVisible A B).length ≤ (UpperChain B).length :=
  List.length_filter_le ..

private theorem upperChain_empty_leaf (M : PhysMerger) :
    UpperChain (TNode.leaf (M := M) []).pts = [] := by
  rw [← List.length_eq_zero_iff, chain_length]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun q h => by
    simpa [TNode.pts_leaf] using upperVertices_subset _ (mem_vertexFinset.mp h))

private theorem card_live_bound {M : PhysMerger} {f : Form} {n : ℕ} {t : TNode M}
    (g : Generated f n) (hv : t.Valid M) (hf : TNode.Fits f true t) :
    t.nodes + t.entries + t.mergerSpace ≤ 4 * pkC0 M * n + 7 * pkC1 M * t.elems.card ∧
    t.nodes + t.entries + t.mergerSpace ≤ ownPeak M n t := by
  obtain ⟨hnodes, hent⟩ := TNode.generated_entries g t hv hf
  have hcache := TNode.cache_space hv
  have h1 : t.nodes + t.entries + t.mergerSpace ≤ pkC0 M * t.nodes + pkC1 M * t.entries := by
    unfold pkC0 pkC1; nlinarith
  have hmN := Nat.mul_le_mul_left (pkC0 M) (show t.nodes ≤ 4 * n by omega)
  have hmE := Nat.mul_le_mul_left (pkC1 M) (show t.entries ≤ 7 * t.elems.card by omega)
  have hmulN : pkC0 M * (4 * n) = 4 * pkC0 M * n := by ring
  have hmulE : pkC1 M * (7 * t.elems.card) = 7 * pkC1 M * t.elems.card := by ring
  have hbd : t.nodes + t.entries + t.mergerSpace ≤ 4 * pkC0 M * n + 7 * pkC1 M * t.elems.card := by omega
  have hK : 4 * pkC0 M ≤ pkK M := by unfold pkK; omega
  have hL : 7 * pkC1 M + pkAlpha M ≤ pkL M := by unfold pkL; omega
  have hvis := vertexFinset_card_le_elems t
  have hmulK := Nat.mul_le_mul_right n hK
  have hmulL := Nat.mul_le_mul_right t.elems.card hL
  have hmulV := Nat.mul_le_mul_left (pkAlpha M) hvis
  have hLdist : (7 * pkC1 M + pkAlpha M) * t.elems.card = 7 * pkC1 M * t.elems.card + pkAlpha M * t.elems.card := by ring
  exact ⟨hbd, by unfold ownPeak; omega⟩

private theorem ord_card_bound {M : PhysMerger} {fa fb : Form} {na nb : ℕ}
    {l r : TNode M} {dir loc phiM ownM}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvc : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hfl : TNode.Fits fa true l) (hfr : TNode.Fits fb true r) :
    (TNode.fork l r dir loc phiM ownM).nodes + (TNode.fork l r dir loc phiM ownM).entries +
      (TNode.fork l r dir loc phiM ownM).mergerSpace ≤
      4 * pkC0 M * (na + nb) + 7 * pkC1 M * (l.elems.card + r.elems.card) +
        (M.C + 1) * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card) := by
  have hL := (card_live_bound ga hvc.1 hfl).1
  have hR := (card_live_bound gb hvc.2.1 hfr).1
  have hown : ownM.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) :=
    M.live_space hvc.2.2.2.2
  have hvU : (vertexFinset (l.pts ∪ r.pts)).card ≤ (vertexFinset l.pts).card + (vertexFinset r.pts).card := by
    simpa only [chain_length] using upperChain_union_len_le (A := l.pts) (B := r.pts)
  rw [chain_length, chain_length] at hown
  simp only [TNode.nodes, TNode.entries, TNode.mergerSpace]
  have hm1 : 4 * pkC0 M * (na + nb) = 4 * pkC0 M * na + 4 * pkC0 M * nb := by ring
  have hm2 : 7 * pkC1 M * (l.elems.card + r.elems.card) = 7 * pkC1 M * l.elems.card + 7 * pkC1 M * r.elems.card := by ring
  have hm3 : (M.C + 1) * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card) =
      M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card) +
        (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card) := by ring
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
    unfold ownPeak
    have : (7 * pkC1 M + pkAlpha M) * l.elems.card = 7 * pkC1 M * l.elems.card + pkAlpha M * l.elems.card := by ring
    omega
  have hm1 : 4 * pkC0 M * (na + nb) = 4 * pkC0 M * na + 4 * pkC0 M * nb := by ring
  have hm2 : 7 * pkC1 M * (l.elems.card + r.elems.card) = 7 * pkC1 M * l.elems.card + 7 * pkC1 M * r.elems.card := by ring
  omega

private theorem shrink_S_mono {M : PhysMerger} {a0 b0 a b l r : TNode M}
    (hla : l.elems ⊆ a.elems) (ha0 : a.elems ⊆ a0.elems)
    (hrb : r.elems ⊆ b.elems) (hb0 : b.elems ⊆ b0.elems) :
    (vertexFinset a.pts).card + (vertexFinset b.pts).card +
      (a0.elems.card - a.elems.card) + (b0.elems.card - b.elems.card) ≤
    (vertexFinset l.pts).card + (vertexFinset r.pts).card +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card) := by
  have h1 := TNode.visible_shrink_bound hla
  have h2 := TNode.visible_shrink_bound hrb
  have h3 := card_le_card hla; have h4 := card_le_card ha0
  have h5 := card_le_card hrb; have h6 := card_le_card hb0
  omega

private theorem lin_le_pkC3_pkBeta (M : PhysMerger) {cA cB S : ℕ}
    (hA : cA ≤ 6 * M.C + 30) (hB : cB ≤ 6 * M.C + 20) :
    cA + cB * S ≤ pkC3 M + pkBeta M * S := by
  unfold pkC3 pkBeta
  have := Nat.mul_le_mul_right S hB
  omega

private theorem join_peak_step (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {a0 b0 l r : TNode M}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hl : l.elems ⊆ a0.elems) (hr : r.elems ⊆ b0.elems) :
    let S := (vertexFinset l.pts).card + (vertexFinset r.pts).card +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)
    let u0Peak := pkK M * (na + nb) + pkL M * (a0.elems.card + b0.elems.card)
    ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S) ≤ u0Peak ∧
    ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S) ≤ u0Peak := by
  intro S u0Peak
  have hna := generated_pos ga; have hnb := generated_pos gb
  have hsubA := card_le_card hl; have hsubB := card_le_card hr
  have hva := vertexFinset_card_le_elems l; have hvb := vertexFinset_card_le_elems r
  have hα : 2 * pkBeta M ≤ pkAlpha M := by unfold pkAlpha; omega
  have hL : 2 * pkAlpha M + 7 * pkC1 M + pkC3 M ≤ pkL M := by unfold pkL; omega
  have hK : 4 * pkC0 M + pkC3 M ≤ pkK M := by unfold pkK; omega
  have hLside := peak_fork_step_nodens (K := pkK M) (L := pkL M) (α := pkAlpha M) (β := pkBeta M)
    (c0 := pkC0 M) (c1 := pkC1 M) (c3 := pkC3 M) (na := na) (nb := nb) (ex := 0)
    hsubA hsubB hva hvb hα hL hK hnb
  have hRside := peak_fork_step_nodens (K := pkK M) (L := pkL M) (α := pkAlpha M) (β := pkBeta M)
    (c0 := pkC0 M) (c1 := pkC1 M) (c3 := pkC3 M) (na := nb) (nb := na) (ex := 0)
    hsubB hsubA hvb hva hα hL hK hna
  have hScomm : (vertexFinset r.pts).card + (vertexFinset l.pts).card + 0 +
      (b0.elems.card - r.elems.card) + (a0.elems.card - l.elems.card) = S := by dsimp [S]; omega
  rw [hScomm] at hRside
  have hSL : (vertexFinset l.pts).card + (vertexFinset r.pts).card + 0 +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card) = S := by dsimp [S]
  rw [hSL] at hLside
  have hcomm1 : pkK M * (nb + na) = pkK M * (na + nb) := by ring
  have hcomm2 : pkL M * (b0.elems.card + a0.elems.card + 0) = pkL M * (a0.elems.card + b0.elems.card) := by ring
  have hcomm3 : pkL M * (a0.elems.card + b0.elems.card + 0) = pkL M * (a0.elems.card + b0.elems.card) := by ring
  rw [hcomm1, hcomm2] at hRside; rw [hcomm3] at hLside
  exact ⟨by unfold ownPeak; dsimp only [u0Peak]; omega, by unfold ownPeak; dsimp only [u0Peak]; omega⟩

private def joinOrdCap (M : PhysMerger) (na nb : ℕ) (a0 b0 : TNode M)
    (nF0 : ℕ) : TNode M → ℕ → ℕ → ℕ
  | .fork a b _ _ _ _, nB, nF =>
      if a.elems ⊆ a0.elems ∧ b.elems ⊆ b0.elems ∧
         nF ≤ nF0 + (M.C + 5) + (M.C + 4) * ((vertexFinset a.pts).card + (vertexFinset b.pts).card +
           (a0.elems.card - a.elems.card) + (b0.elems.card - b.elems.card))
      then pkK M * (na + nb) + pkL M * (a0.elems.card + b0.elems.card) + nB + nF0
      else pkK M * (na + nb) + (pkL M + 7 * pkC1 M + 4 * M.C + 30) * (a.elems.card + b.elems.card + 1) + nB + nF
  | _, _, _ => 0

private theorem join_ord_cap (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {a0 b0 : TNode M} {nF0 : ℕ}
    (ga : Generated fa na) (gb : Generated fb nb) :
    let capC := joinOrdCap M na nb a0 b0 nF0
    ∀ (l r : TNode M) (dir loc phiM ownM nB nF),
      (TNode.fork l r dir loc phiM ownM).Valid M →
      TNode.Fits fa true l → TNode.Fits fb true r →
      ForkRawCap M fa fb (fun t nB nF => ownPeak M na t + nB + nF)
        (fun t nB nF => ownPeak M nb t + nB + nF) l r nB nF (capC (.fork l r dir loc phiM ownM) nB nF) := by
  intro capC a b dir loc phiM ownM nB nF _ _ _ l r lh rh ownMCard ex hlAf hrBf hvl hvr hfl hfr hlh hrh hown hex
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
  set u0Peak := pkK M * (na + nb) + pkL M * (a0.elems.card + b0.elems.card)
  by_cases hcond : a.elems ⊆ a0.elems ∧ b.elems ⊆ b0.elems ∧
      nF ≤ nF0 + (M.C + 5) + (M.C + 4) * ((vertexFinset a.pts).card + (vertexFinset b.pts).card +
        (a0.elems.card - a.elems.card) + (b0.elems.card - b.elems.card))
  · simp only [capC, joinOrdCap, hcond, and_self, ↓reduceIte]
    have hl0 : l.elems ⊆ a0.elems := hlA.trans hcond.1
    have hr0 : r.elems ⊆ b0.elems := hrB.trans hcond.2.1
    have hSm := shrink_S_mono hlA hcond.1 hrB hcond.2.1
    set S := (vertexFinset l.pts).card + (vertexFinset r.pts).card +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)
    change _ ≤ S at hSm
    have hnF : nF ≤ nF0 + (M.C + 5) + (M.C + 4) * S := by
      have := Nat.mul_le_mul_left (M.C + 4) hSm; omega
    have hP : ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S) ≤ u0Peak ∧
        ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S) ≤ u0Peak :=
      join_peak_step M ga gb hl0 hr0
    have hlvS : (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ S := by omega
    have h1 : 2 + (UpperChain (l.pts ∪ r.pts)).length + ownMCard + ex + nF ≤
        nF0 + (pkC3 M + pkBeta M * S) := by
      have hm1 := Nat.mul_le_mul_left M.C hlvS
      have hmul : (2 * M.C + 6) * S = M.C * S + (M.C + 4) * S + 2 * S := by ring
      have hlin := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 7) (cB := 2 * M.C + 6) (S := S) (by omega) (by omega)
      omega
    refine ⟨by dsimp only [u0Peak] at hP; omega, by dsimp only [u0Peak] at hP; omega, by dsimp only [u0Peak] at hP; omega, ?_, ?_⟩
    · intro l' ownM' lh' hll'f hvl' hfl' hlh' hown'M
      have hll' := hll'f.elems_subset
      have hbl' := card_live_bound ga hvl' hfl'
      have hSm' := shrink_S_mono hll' hl0 Subset.rfl hr0
      have hLlen : (newlyVisible l.pts l'.pts).length ≤ (vertexFinset l'.pts).card := by
        simpa only [chain_length] using newlyVisible_len_le (A := l.pts) (B := l'.pts)
      have hRlen : (newlyVisible (l.pts ∪ r.pts) (l'.pts ∪ r.pts)).length ≤
          (vertexFinset l'.pts).card + (vertexFinset r.pts).card :=
        newlyVisible_len_le.trans (by simpa only [chain_length] using upperChain_union_len_le (A := l'.pts) (B := r.pts))
      rw [chain_length, chain_length] at hown'M
      set S' := (vertexFinset l'.pts).card + (vertexFinset r.pts).card +
        (a0.elems.card - l'.elems.card) + (b0.elems.card - r.elems.card)
      change S ≤ S' at hSm'
      have hP' : ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S') ≤ u0Peak ∧
          ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l'.elems.card) + (pkC3 M + pkBeta M * S') ≤ u0Peak :=
        join_peak_step M ga gb (hll'.trans hl0) hr0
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
      dsimp only [u0Peak] at hP'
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
      have hSm' := shrink_S_mono Subset.rfl hl0 hrr' hr0
      have hLlen : (newlyVisible r.pts r'.pts).length ≤ (vertexFinset r'.pts).card := by
        simpa only [chain_length] using newlyVisible_len_le (A := r.pts) (B := r'.pts)
      have hRlen : (newlyVisible (l.pts ∪ r.pts) (l.pts ∪ r'.pts)).length ≤
          (vertexFinset l.pts).card + (vertexFinset r'.pts).card :=
        newlyVisible_len_le.trans (by simpa only [chain_length] using upperChain_union_len_le (A := l.pts) (B := r'.pts))
      rw [chain_length, chain_length] at hown'M
      set S' := (vertexFinset l.pts).card + (vertexFinset r'.pts).card +
        (a0.elems.card - l.elems.card) + (b0.elems.card - r'.elems.card)
      change S ≤ S' at hSm'
      have hP' : ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) + (pkC3 M + pkBeta M * S') ≤ u0Peak ∧
          ownPeak M nb r' + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S') ≤ u0Peak :=
        join_peak_step M ga gb hl0 (hrr'.trans hr0)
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
      dsimp only [u0Peak] at hP'
      refine max_le (by omega) (max_le ?_ (by omega))
      rw [chain_length, chain_length]
      have hmc : M.C * (1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible r.pts r'.pts).length) ≤
          M.C + M.C * S' + M.C * S' := by
        have hsum : 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card + (newlyVisible r.pts r'.pts).length ≤ 1 + S' + S' := by omega
        have := Nat.mul_le_mul_left M.C hsum
        have : M.C * (1 + S' + S') = M.C + M.C * S' + M.C * S' := by ring
        omega
      omega
  · simp only [capC, joinOrdCap, hcond, ↓reduceIte]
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

private theorem join_ext_cap (M : PhysMerger) {fa fb : Form} {na nb : ℕ}
    {a0 b0 : TNode M} {dirC phiC dirU phiU nB0 nF0 : ℕ}
    {locC locU : LocatorTable} {ownC ownU : Rows 10}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvu0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU).Valid M) :
    let c0 : TNode M := .fork a0 b0 dirC locC phiC ownC
    let capC := joinOrdCap M na nb a0 b0 nF0
    ExtractPeakCap M (.branch false fa fb) capC c0 0
      (UpperChain (TNode.fork c0 (.leaf []) dirU locU phiU ownU).pts).length
      ownU.keys.card nB0 nF0 (pkK M * (na + nb) + pkL M * (a0.elems.card + b0.elems.card) + nB0 + nF0) := by
  intro c0 capC
  set u0Peak := pkK M * (na + nb) + pkL M * (a0.elems.card + b0.elems.card)
  have hxChain : (UpperChain (TNode.leaf (M := M) []).pts).length = 0 := by
    rw [upperChain_empty_leaf]; rfl
  have hvc0Len : (UpperChain c0.pts).length ≤ (vertexFinset a0.pts).card + (vertexFinset b0.pts).card := by
    dsimp only [c0]; rw [TNode.pts_fork]
    simpa only [chain_length] using upperChain_union_len_le (A := a0.pts) (B := b0.pts)
  have hvU0 : (UpperChain (TNode.fork c0 (.leaf []) dirU locU phiU ownU).pts).length ≤
      (vertexFinset a0.pts).card + (vertexFinset b0.pts).card := by
    rw [TNode.pts_fork]
    have h1 := upperChain_union_len_le (A := c0.pts) (B := (TNode.leaf (M := M) []).pts)
    omega
  have hownU : ownU.keys.card ≤ M.C * (1 + (vertexFinset a0.pts).card + (vertexFinset b0.pts).card) := by
    have h1 : ownU.keys.card ≤ M.C * (1 + (UpperChain c0.pts).length + (UpperChain (TNode.leaf (M := M) []).pts).length) :=
      M.live_space hvu0.2.2.2.2
    exact h1.trans (Nat.mul_le_mul_left _ (by omega))
  intro c ch hcSub hvc hfc hch
  cases c with
  | leaf _ => exact False.elim hfc
  | fork l r dirC' locC' phiC' ownC' =>
    have hl0 := hcSub.2.1; have hr0 := hcSub.2.2
    have hSm := shrink_S_mono hl0 Subset.rfl hr0 Subset.rfl
    set S := (vertexFinset l.pts).card + (vertexFinset r.pts).card +
      (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)
    have hSm' : (vertexFinset a0.pts).card + (vertexFinset b0.pts).card ≤ S := by
      have : (vertexFinset a0.pts).card + (vertexFinset b0.pts).card +
          (a0.elems.card - a0.elems.card) + (b0.elems.card - b0.elems.card) ≤ S := hSm
      omega
    have hP : ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) + (pkC3 M + pkBeta M * S) ≤ u0Peak ∧
        ownPeak M nb r + (4 * pkC0 M * na + 7 * pkC1 M * l.elems.card) + (pkC3 M + pkBeta M * S) ≤ u0Peak :=
      join_peak_step M ga gb hl0 hr0
    have hchToOwn : ch.keys.card ≤ ownPeak M na l + (4 * pkC0 M * nb + 7 * pkC1 M * r.elems.card) +
        (M.C + 1) + (M.C + 1) * S := by
      have h1 := ord_card_le_own M ga gb hvc hfc.1 hfc.2.1
      have h2 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset l.pts).card + (vertexFinset r.pts).card ≤ 1 + S by omega)
      have hm : (M.C + 1) * (1 + S) = (M.C + 1) + (M.C + 1) * S := by ring
      omega
    have hvU0S : (UpperChain (TNode.fork c0 (.leaf []) dirU locU phiU ownU).pts).length ≤ S := by omega
    have hownUS : ownU.keys.card ≤ M.C + M.C * S := by
      have h1 := Nat.mul_le_mul_left M.C (show 1 + (vertexFinset a0.pts).card + (vertexFinset b0.pts).card ≤ 1 + S by omega)
      have hm : M.C * (1 + S) = M.C + M.C * S := by ring
      omega
    have hlin1 := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 2 * M.C + 5) (S := S) (by omega) (by omega)
    have hm1 : (2 * M.C + 5) * S = M.C * S + (M.C + 1) * S + 4 * S := by ring
    refine ⟨by dsimp only [u0Peak] at hP; omega, ?_, ?_, ?_⟩
    · have hcondC : l.elems ⊆ a0.elems ∧ r.elems ⊆ b0.elems ∧
          (1 + (UpperChain (TNode.fork c0 (.leaf []) dirU locU phiU ownU).pts).length + ownU.keys.card + (1 + 0)) + nF0 + 1 ≤
          nF0 + (M.C + 5) + (M.C + 4) * ((vertexFinset l.pts).card + (vertexFinset r.pts).card +
            (a0.elems.card - l.elems.card) + (b0.elems.card - r.elems.card)) := by
        refine ⟨hl0, hr0, ?_⟩
        change _ ≤ nF0 + (M.C + 5) + (M.C + 4) * S
        have : (M.C + 4) * S = M.C * S + 4 * S := by ring
        omega
      dsimp only [capC, joinOrdCap]; simp only [eq_true hcondC, ↓reduceIte]; exact le_rfl
    · intro c' ch' hc'Sub hvc' hfc' hch'
      cases c' with
      | leaf _ => exact False.elim hfc'
      | fork l' r' dirC'' locC'' phiC'' ownC'' =>
        have hll' := hc'Sub.2.1; have hrr' := hc'Sub.2.2
        have hl'0 := hll'.trans hl0; have hr'0 := hrr'.trans hr0
        have hSm2 := shrink_S_mono hll' hl0 hrr' hr0
        set S' := (vertexFinset l'.pts).card + (vertexFinset r'.pts).card +
          (a0.elems.card - l'.elems.card) + (b0.elems.card - r'.elems.card)
        change S ≤ S' at hSm2
        have hP' : ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) + (pkC3 M + pkBeta M * S') ≤ u0Peak ∧
            ownPeak M nb r' + (4 * pkC0 M * na + 7 * pkC1 M * l'.elems.card) + (pkC3 M + pkBeta M * S') ≤ u0Peak :=
          join_peak_step M ga gb hl'0 hr'0
        have hch'ToOwn : ch'.keys.card ≤ ownPeak M na l' + (4 * pkC0 M * nb + 7 * pkC1 M * r'.elems.card) +
            (M.C + 1) + (M.C + 1) * S' := by
          have h1 := ord_card_le_own M ga gb hvc' hfc'.1 hfc'.2.1
          have h2 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset l'.pts).card + (vertexFinset r'.pts).card ≤ 1 + S' by omega)
          have hm : (M.C + 1) * (1 + S') = (M.C + 1) + (M.C + 1) * S' := by ring
          omega
        have hnv : (newlyVisible (TNode.fork l r dirC' locC' phiC' ownC').pts
            (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length ≤ S' := by
          have h1 := newlyVisible_len_le (A := (TNode.fork l r dirC' locC' phiC' ownC').pts)
            (B := (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts)
          have h2 : (UpperChain (TNode.fork l' r' dirC'' locC'' phiC'' ownC'').pts).length ≤
              (vertexFinset l'.pts).card + (vertexFinset r'.pts).card := by
            rw [TNode.pts_fork]
            simpa only [chain_length] using upperChain_union_len_le (A := l'.pts) (B := r'.pts)
          omega
        have hownUS' : ownU.keys.card ≤ M.C + M.C * S' := by
          have := Nat.mul_le_mul_left M.C hSm2; omega
        have hlin2 := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 2 * M.C + 5) (S := S') (by omega) (by omega)
        have hm2 : (2 * M.C + 5) * S' = M.C * S' + (M.C + 1) * S' + 4 * S' := by ring
        dsimp only [u0Peak] at hP'; omega
    · have hmc : M.C * (1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
          (UpperChain (TNode.fork c0 (.leaf []) dirU locU phiU ownU).pts).length) ≤ M.C + M.C * S + M.C * S := by
        have hvcLen : (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length ≤ S := by
          rw [TNode.pts_fork]
          have h1 : (UpperChain (l.pts ∪ r.pts)).length ≤ (vertexFinset l.pts).card + (vertexFinset r.pts).card := by
            simpa only [chain_length] using upperChain_union_len_le (A := l.pts) (B := r.pts)
          omega
        have h1 := Nat.mul_le_mul_left M.C (show 1 + (UpperChain (TNode.fork l r dirC' locC' phiC' ownC').pts).length +
            (UpperChain (TNode.fork c0 (.leaf []) dirU locU phiU ownU).pts).length ≤ 1 + S + S by omega)
        have h2 : M.C * (1 + S + S) = M.C + M.C * S + M.C * S := by ring
        omega
      have hlin3 := lin_le_pkC3_pkBeta M (cA := 2 * M.C + 5) (cB := 3 * M.C + 5) (S := S) (by omega) (by omega)
      have hm3 : (3 * M.C + 5) * S = M.C * S + M.C * S + (M.C + 1) * S + 4 * S := by ring
      dsimp only [u0Peak] at hP; omega

/-! ### `joinCheckAndFinishCode`: `CheckExtractor` + `buildRootChain` + Header Write -/

def joinCheckAndFinishCode (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    rWrite (tS2 M) 1 (tS0 M),
    rCopy (tS0 M) (tNode M),
    rConst 3 (tMode M),
    rClear (tStk M),
    rClear (tNil M),
    rConst 5 (tDone M),
    (engine M).bank 4,
    rRead (tS0 M) 2 (tA0 M),
    (buildRootChainCode M).bank 4,
    rWrite (tS2 M) 0 (tA1 M),
    rCopy (tS2 M) (topPub M 9)
  ]

private theorem baseRow_eq_of_fields' {row : Fin 10 → Word} {p : Point}
    {extB rc lp lc lt nb : Option ℕ} {live rootVis : Bool}
    (h0 : row 0 = .scalar p.1) (h1 : row 1 = .scalar p.2)
    (h2 : row 2 = optPtr extB) (h3 : row 3 = if live then .nil else .scalar 1)
    (h4 : row 4 = if rootVis then .scalar 1 else .nil) (h5 : row 5 = optPtr rc)
    (h6 : row 6 = optPtr lp) (h7 : row 7 = optPtr lc)
    (h8 : row 8 = optPtr lt) (h9 : row 9 = optPtr nb) :
    row = baseRow p extB live rootVis rc lp lc lt nb := by
  funext k; fin_cases k <;> assumption

private theorem join_baseTable {M : PhysMerger} {d : Directory}
    {live : ℕ → Bool} {bs : List Elem} {S : Finset Point}
    {u0 u' : TNode M} {topU0 topU' : ℕ → Option ℕ} {leafU0 leafU' : ℕ → Option (ℕ × ℕ)}
    {uNode : ℕ} {headU' : Option ℕ} {th' baseRowsU0 baseRows3 baseRows4 : Rows 10}
    {f : Form} {rcList : List (ℕ × Elem)}
    (hBT0 : BaseTable d live (fun _ => false) (fun _ => none) leafU0 topU0 bs baseRowsU0)
    (hleaf0None : ∀ b, b ∉ u0.addrs → leafU0 b = none)
    (htop0None : ∀ b, b ∉ u0.addrs → topU0 b = none)
    (hvu' : u'.Valid M) (hsubU : u'.elems ⊆ u0.elems)
    (hTreeSubBs : ∀ e ∈ u0.elems, e ∈ bs)
    (htr' : TreeRep M f u' uNode (fun _ => none) topU' leafU' headU' th')
    (hsb' : SubBase live u' (fun _ => none) topU' leafU' baseRows3)
    (hdelta' : BaseDelta u0 u' (fun _ => none) baseRowsU0 baseRows3)
    (hChain' : UpperChain u'.pts = UpperChain S)
    (hrcMap : rcList.map Prod.snd = (UpperChain u'.pts).map (fun q => (u'.handleOf q, q)))
    (hb4Keys : baseRows4.keys = baseRows3.keys)
    (hb4Out : ∀ b, b ∉ ((UpperChain u'.pts).map (fun q => (u'.handleOf q, q))).map Prod.fst →
      baseRows4.lookup b = baseRows3.lookup b)
    (hb4In : ∀ rc e, (rc, e) ∈ rcList → ∀ row, baseRows3.lookup e.1 = some row →
      baseRows4.lookup e.1 = some (Function.update (Function.update row 4 (.scalar 1)) 5 (.ptr rc))) :
    let rcCells' := rcList.map (fun x => (x.1, x.2.2))
    BaseTable d live
      (fun x => decide (∃ q ∈ UpperChain S, u'.handleOf q = x))
      (fun x => (rcCells'.find? (fun cp => u'.handleOf cp.2 == x)).map Prod.fst)
      leafU' topU' bs baseRows4 := by
  intro rcCells'
  have hkeys4 : baseRows4.keys = (bs.map Prod.fst).toFinset := by
    rw [hb4Keys, hdelta'.keys_eq, hBT0.2.1]
  refine ⟨hBT0.1, hkeys4, fun e he => ?_⟩
  have heInB0 : e.1 ∈ baseRowsU0 := Finmap.mem_keys.mp (hBT0.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he))
  have heInB3 : e.1 ∈ baseRows3 := Finmap.mem_keys.mp (hdelta'.keys_eq ▸ Finmap.mem_keys.mpr heInB0)
  obtain ⟨r3, hlk3⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heInB3)
  have hlk0 := hBT0.2.2 e he
  have hr3Base : r3 0 = .scalar e.2.1 ∧ r3 1 = .scalar e.2.2 ∧
      r3 2 = optPtr (if live e.1 then some (d.base e.2) else none) ∧
      r3 3 = (if live e.1 then .nil else .scalar 1) ∧
      r3 4 = .nil ∧ r3 5 = .nil ∧
      r3 6 = optPtr ((leafU' e.1).map Prod.fst) ∧
      r3 7 = optPtr ((leafU' e.1).map Prod.snd) ∧
      r3 8 = optPtr (topU' e.1) ∧
      r3 9 = optPtr (nextInList bs e.1) := by
    have hf0 := hdelta'.fields_keep e.1 _ r3 hlk0 hlk3
    refine ⟨hf0.1, hf0.2.1, hf0.2.2.1, hf0.2.2.2.1, hf0.2.2.2.2.1, hf0.2.2.2.2.2.1, ?_, ?_, ?_, hf0.2.2.2.2.2.2.1⟩
    · by_cases hm : e.1 ∈ u'.addrs
      · obtain ⟨e', he', hfst⟩ := mem_image.mp hm
        have heEq : e' = e := nodup_fst_eq hBT0.1 (hTreeSubBs e' (hsubU he')) he hfst
        subst heEq
        obtain ⟨row', lk', _, _, _, r6', _, _⟩ := hsb' e' he'
        obtain rfl := Option.some.inj (hlk3.symm.trans lk'); exact r6'
      · rw [treeRep_leafMap_none_of_notMem htr' hm]
        by_cases hm0 : e.1 ∈ u0.addrs
        · obtain ⟨row', lk', r6', _, _⟩ := hdelta'.removed_nil e.1 hm0 hm
          obtain rfl := Option.some.inj (hlk3.symm.trans lk'); exact r6'
        · have hlk30 := (hdelta'.outside e.1 hm0).trans hlk0
          obtain rfl := Option.some.inj (hlk3.symm.trans hlk30)
          simp [baseRow, mkRow, optPtr, hleaf0None e.1 hm0]
    · by_cases hm : e.1 ∈ u'.addrs
      · obtain ⟨e', he', hfst⟩ := mem_image.mp hm
        have heEq : e' = e := nodup_fst_eq hBT0.1 (hTreeSubBs e' (hsubU he')) he hfst
        subst heEq
        obtain ⟨row', lk', _, _, _, _, r7', _⟩ := hsb' e' he'
        obtain rfl := Option.some.inj (hlk3.symm.trans lk'); exact r7'
      · rw [treeRep_leafMap_none_of_notMem htr' hm]
        by_cases hm0 : e.1 ∈ u0.addrs
        · obtain ⟨row', lk', _, r7', _⟩ := hdelta'.removed_nil e.1 hm0 hm
          obtain rfl := Option.some.inj (hlk3.symm.trans lk'); exact r7'
        · have hlk30 := (hdelta'.outside e.1 hm0).trans hlk0
          obtain rfl := Option.some.inj (hlk3.symm.trans hlk30)
          simp [baseRow, mkRow, optPtr, hleaf0None e.1 hm0]
    · by_cases hm : e.1 ∈ u'.addrs
      · obtain ⟨e', he', hfst⟩ := mem_image.mp hm
        have heEq : e' = e := nodup_fst_eq hBT0.1 (hTreeSubBs e' (hsubU he')) he hfst
        subst heEq
        obtain ⟨row', lk', _, _, _, _, _, r8'⟩ := hsb' e' he'
        obtain rfl := Option.some.inj (hlk3.symm.trans lk'); exact r8' rfl
      · rw [treeRep_topIn_none_of_notMem htr' hm]
        by_cases hm0 : e.1 ∈ u0.addrs
        · obtain ⟨row', lk', _, _, r8'⟩ := hdelta'.removed_nil e.1 hm0 hm
          obtain rfl := Option.some.inj (hlk3.symm.trans lk'); exact r8'
        · have hlk30 := (hdelta'.outside e.1 hm0).trans hlk0
          obtain rfl := Option.some.inj (hlk3.symm.trans hlk30)
          simp [baseRow, mkRow, optPtr, htop0None e.1 hm0]
  -- Now finish field 4 & 5 from `hb4In` / `hb4Out`
  have hrcSnd : rcCells'.map Prod.snd = UpperChain u'.pts := by
    have h1 : rcCells'.map Prod.snd = (rcList.map Prod.snd).map Prod.snd := by
      simp only [rcCells', List.map_map]; rfl
    rw [h1, hrcMap, List.map_map]
    exact List.map_id _
  by_cases hVis : ∃ q ∈ UpperChain S, u'.handleOf q = e.1
  · obtain ⟨q, hqS, hqh⟩ := hVis
    have hqU : q ∈ UpperChain u'.pts := hChain'.symm ▸ hqS
    have hmemMap : (u'.handleOf q, q) ∈ rcList.map Prod.snd := hrcMap.symm ▸ List.mem_map_of_mem hqU
    obtain ⟨⟨rc, e'⟩, hrcMem, he'Eq⟩ := List.mem_map.mp hmemMap
    have hrcCellsMem : (rc, q) ∈ rcCells' := by
      have he'2 : e'.2 = q := congrArg Prod.snd he'Eq
      exact List.mem_map.mpr ⟨(rc, e'), hrcMem, by dsimp only; rw [he'2]⟩
    have hndRcSnd : (rcCells'.map Prod.snd).Nodup := hrcSnd ▸ upperChain_nodup' _
    have hfindSome : rcCells'.find? (fun cp => u'.handleOf cp.2 == e.1) = some (rc, q) := by
      have hPred : (fun cp : ℕ × Point => u'.handleOf cp.2 == e.1) (rc, q) = true := by simp [hqh]
      have hex : ∃ y, rcCells'.find? (fun cp => u'.handleOf cp.2 == e.1) = some y := by
        rcases hopt : rcCells'.find? (fun cp => u'.handleOf cp.2 == e.1) with _ | y
        · exact absurd hPred (by simpa using List.find?_eq_none.mp hopt (rc, q) hrcCellsMem)
        · exact ⟨y, hopt⟩
      obtain ⟨⟨rc', q'⟩, hfind⟩ := hex
      have hmem' := List.mem_of_find?_eq_some hfind
      have hqh' : u'.handleOf q' = e.1 := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hq'U : q' ∈ UpperChain u'.pts := hrcSnd ▸ List.mem_map_of_mem (f := Prod.snd) hmem'
      have hqq' : q' = q := hvu'.handleOf_injOn
        (Finset.mem_coe.mpr (mem_vertexFinset.mpr (mem_upperChain.mp hq'U)))
        (Finset.mem_coe.mpr (mem_vertexFinset.mpr (mem_upperChain.mp hqU))) (hqh'.trans hqh.symm)
      subst hqq'
      have hrcEq : rc' = rc := by
        have aux : ∀ (xs : List (ℕ × Point)), (xs.map Prod.snd).Nodup →
            (rc', q') ∈ xs → (rc, q') ∈ xs → rc' = rc := by
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons x xs ih =>
            intro hnd h1 h2
            simp only [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp h1 with h1eq | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
            · exact congrArg Prod.fst (h1eq.trans h2eq.symm)
            · have h1s : q' = x.2 := congrArg Prod.snd h1eq
              exact (hnd.1 (h1s ▸ List.mem_map_of_mem (f := Prod.snd) h2')).elim
            · have h2s : q' = x.2 := congrArg Prod.snd h2eq
              exact (hnd.1 (h2s ▸ List.mem_map_of_mem (f := Prod.snd) h1')).elim
            · exact ih hnd.2 h1' h2'
        exact aux rcCells' hndRcSnd hmem' hrcCellsMem
      rw [hfind, hrcEq]
    have he'1 : e'.1 = e.1 := (congrArg Prod.fst he'Eq).trans hqh
    have hlk4 := hb4In rc e' hrcMem r3 (he'1.symm ▸ hlk3)
    rw [he'1] at hlk4; rw [hlk4]; congr 1
    apply baseRow_eq_of_fields'
    · simp [hr3Base.1]
    · simp [hr3Base.2.1]
    · simp [hr3Base.2.2.1]
    · simp [hr3Base.2.2.2.1]
    · dsimp only
      rw [Function.update_of_ne (by decide), Function.update_self]
      split_ifs with h
      · rfl
      · exact absurd (decide_eq_true (⟨q, hqS, hqh⟩ : ∃ q ∈ UpperChain S, u'.handleOf q = e.1)) h
    · simp [hfindSome, optPtr]
    · simp [hr3Base.2.2.2.2.2.2.1]
    · simp [hr3Base.2.2.2.2.2.2.2.1]
    · simp [hr3Base.2.2.2.2.2.2.2.2.1]
    · simp [hr3Base.2.2.2.2.2.2.2.2.2]
  · have hnotIn : e.1 ∉ ((UpperChain u'.pts).map (fun q => (u'.handleOf q, q))).map Prod.fst := by
      intro hm
      rw [List.map_map] at hm
      obtain ⟨q, hqU, hqh⟩ := List.mem_map.mp hm
      exact hVis ⟨q, hChain' ▸ hqU, hqh⟩
    have hfindNone : rcCells'.find? (fun cp => u'.handleOf cp.2 == e.1) = none := by
      rw [List.find?_eq_none]
      intro cp hcp hbeq
      have hqU : cp.2 ∈ UpperChain u'.pts := hrcSnd ▸ List.mem_map_of_mem hcp
      exact hVis ⟨cp.2, hChain' ▸ hqU, beq_iff_eq.mp hbeq⟩
    rw [hb4Out e.1 hnotIn, hlk3]; congr 1
    apply baseRow_eq_of_fields'
    · exact hr3Base.1
    · exact hr3Base.2.1
    · exact hr3Base.2.2.1
    · exact hr3Base.2.2.2.1
    · dsimp only
      rw [hr3Base.2.2.2.2.1]
      split_ifs with h
      · exact absurd (decide_eq_true_eq.mp h) hVis
      · rfl
    · simp [hfindNone, optPtr, hr3Base.2.2.2.2.2.1]
    · exact hr3Base.2.2.2.2.2.2.1
    · exact hr3Base.2.2.2.2.2.2.2.1
    · exact hr3Base.2.2.2.2.2.2.2.2.1
    · exact hr3Base.2.2.2.2.2.2.2.2.2

private theorem packet10_to_buildRCEntries {M : PhysMerger} {u' : TNode M}
    {h : Rows 10} {w : Word} {as_ : List ℕ}
    (hp : Packet10 (nodeDir u') h w (UpperChain u'.pts) as_) :
    let entries := as_.zip ((UpperChain u'.pts).map (fun q => (u'.handleOf q, q)))
    entries.map Prod.snd = (UpperChain u'.pts).map (fun q => (u'.handleOf q, q)) ∧
    w = optPtr (entries.head?.map Prod.fst) ∧
    (∀ i (hi : i < entries.length), ∃ row, h.lookup entries[i].1 = some row ∧
      row 0 = .ptr entries[i].2.1 ∧ row 1 = optPtr (entries[i + 1]?.map Prod.fst)) := by
  have hlen : as_.length = (UpperChain u'.pts).length := (packet10_length hp).symm
  have hsnd : (as_.zip ((UpperChain u'.pts).map (fun q => (u'.handleOf q, q)))).map Prod.snd =
      (UpperChain u'.pts).map (fun q => (u'.handleOf q, q)) := by
    rw [List.map_snd_zip (by simp [hlen])]
  have hhd : w = optPtr ((as_.zip ((UpperChain u'.pts).map (fun q => (u'.handleOf q, q)))).head?.map Prod.fst) := by
    rw [packet10_head_eq hp]
    cases as_ with
    | nil => rfl
    | cons a rest =>
      cases hU : UpperChain u'.pts with
      | nil => rw [hU] at hlen; simp at hlen
      | cons q qs => rfl
  refine ⟨hsnd, hhd, ?_⟩
  have aux : ∀ {ps : List Point} {as_ : List ℕ} {w : Word},
      Packet10 (nodeDir u') h w ps as_ →
      ∀ i (hi : i < (as_.zip (ps.map (fun q => (u'.handleOf q, q)))).length),
        ∃ row, h.lookup (as_.zip (ps.map (fun q => (u'.handleOf q, q))))[i].1 = some row ∧
          row 0 = .ptr (as_.zip (ps.map (fun q => (u'.handleOf q, q))))[i].2.1 ∧
          row 1 = optPtr ((as_.zip (ps.map (fun q => (u'.handleOf q, q))))[i + 1]?.map Prod.fst) := by
    intro ps
    induction ps with
    | nil => intro as_ w hp i hi; cases as_ <;> simp at hi
    | cons q qs ih =>
      intro as_ w hp i hi
      cases as_ with
      | nil => exact hp.elim
      | cons a rest =>
        obtain ⟨rfl, row, lk, r0, tail⟩ := hp
        cases i with
        | zero =>
          refine ⟨row, lk, r0, ?_⟩
          have ht := packet10_head_eq tail
          have hlen' : rest.length = qs.length := (packet10_length tail).symm
          cases rest with
          | nil =>
            cases qs with
            | nil => simpa [optPtr] using ht
            | cons _ _ => simp at hlen'
          | cons b bs =>
            cases qs with
            | nil => simp at hlen'
            | cons q' qs' => simpa [optPtr] using ht
        | succ j => exact ih tail j (Nat.lt_of_succ_lt_succ hi)
  exact aux hp

private theorem joinCheckAndFinish_runs (M : PhysMerger) {d : Directory}
    {fa fb : Form} {na nb : ℕ} {live : ℕ → Bool} {bs : List Elem} {S : Finset Point}
    {a0 b0 : TNode M} {dirC phiC dirU phiU uNode newRoot blHead blTail : ℕ}
    {locC locU : LocatorTable} {ownC ownU thU0 baseRowsU0 frame : Rows 10}
    {topU0 : ℕ → Option ℕ} {leafU0 : ℕ → Option (ℕ × ℕ)} {headU0 : Option ℕ}
    {P_cap : ℕ}
    (ga : Generated fa na) (gb : Generated fb nb)
    (hvu0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU).Valid M)
    (hfits0 : TNode.Fits (.branch true (.branch false fa fb) .leaf) false
      (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU))
    (hclean0 : TreeClean live (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU))
    (hlinj0 : LiveInj live (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU))
    (hRlive0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU).RootLive live)
    (hLivePts0 : (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU).livePts live = S)
    (hTreeSubBs : ∀ e ∈ (TNode.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU).elems, e ∈ bs)
    (hU0 : TreeRep M (.branch true (.branch false fa fb) .leaf)
      (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU)
      uNode (fun _ => none) topU0 leafU0 headU0 thU0)
    (hsbU0 : SubBase live (.fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU)
      (fun _ => none) topU0 leafU0 baseRowsU0)
    (hBT0 : BaseTable d live (fun _ => false) (fun _ => none) leafU0 topU0 bs baseRowsU0)
    (hdisTB : thU0.Disjoint baseRowsU0)
    (hdisTR : thU0.Disjoint ((∅ : Rows 10).insert newRoot
      (mkRow .nil .nil (.ptr blHead) (.ptr blTail) .nil .nil .nil .nil .nil .nil) ∪ frame))
    (hdisBR : baseRowsU0.Disjoint ((∅ : Rows 10).insert newRoot
      (mkRow .nil .nil (.ptr blHead) (.ptr blTail) .nil .nil .nil .nil .nil .nil) ∪ frame))
    (hdisRF : ((∅ : Rows 10).insert newRoot
      (mkRow .nil .nil (.ptr blHead) (.ptr blTail) .nil .nil .nil .nil .nil .nil)).Disjoint frame)
    (hCapJoin : pkK M * (na + nb) + pkL M * (a0.elems.card + b0.elems.card) +
      baseRowsU0.keys.card + (1 + frame.keys.card) ≤ P_cap ∧
      11 * (M.C + 1) * (na + nb) + baseRowsU0.keys.card + 1 + frame.keys.card + (na + nb) ≤ P_cap)
    (hTreeElemLe : a0.elems.card + b0.elems.card ≤ na + nb)
    {s : Store (TopRegs M) 10}
    (hheap : s.heap = thU0 ∪ baseRowsU0 ∪ ((∅ : Rows 10).insert newRoot
      (mkRow .nil .nil (.ptr blHead) (.ptr blTail) .nil .nil .nil .nil .nil .nil) ∪ frame))
    (hS0 : s.reg (tS0 M) = .ptr uNode) (hS2 : s.reg (tS2 M) = .ptr newRoot)
    (hsNil : s.reg (sNil M) = .nil) (hsSz : s.size ≤ P_cap) :
    let u0 : TNode M := .fork (.fork a0 b0 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU
    ∃ (t : Store (TopRegs M) 10) (u' : TNode M) (th' rcRows baseRows4 : Rows 10)
      (topU' : ℕ → Option ℕ) (leafU' : ℕ → Option (ℕ × ℕ)) (headU' rcHead : Option ℕ)
      (rcCells' : List (ℕ × Point)) (wCF : ℕ),
      (joinCheckAndFinishCode M).Runs s t wCF P_cap ∧
      wCF + treePhi M live u' ≤ treePhi M live u0 + 25 * (na + nb) + 150 ∧
      let hdrRow := headerRow rcHead uNode blHead blTail
      let owned' := (rcRows ∪ baseRows4 ∪ th').insert newRoot hdrRow
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      th'.Disjoint baseRows4 ∧ th'.Disjoint rcRows ∧ baseRows4.Disjoint rcRows ∧
      newRoot ∉ rcRows ∪ baseRows4 ∪ th' ∧
      u'.Valid M ∧ TNode.Fits (.branch true (.branch false fa fb) .leaf) true u' ∧
      TreeClean live u' ∧ u'.RootLive live ∧ u'.livePts live = S ∧
      u'.elems ⊆ u0.elems ∧ (∀ e ∈ u0.elems, live e.1 = true → e ∈ u'.elems) ∧
      TreeRep M (.branch true (.branch false fa fb) .leaf) u' uNode (fun _ => none) topU' leafU' headU' th' ∧
      rcCells'.map Prod.snd = UpperChain S ∧
      DLL (fun q n p => rootCellRow (d.base q) n p (u'.handleOf q)) rcRows none rcHead rcCells' ∧
      BaseTable d live
        (fun x => decide (∃ q ∈ UpperChain S, u'.handleOf q = x))
        (fun x => (rcCells'.find? (fun cp => u'.handleOf cp.2 == x)).map Prod.fst)
        leafU' topU' bs baseRows4 ∧
      t.reg (topPub M 9) = .ptr newRoot := by
  intro u0
  let rootRow0 := mkRow .nil .nil (.ptr blHead) (.ptr blTail) .nil .nil .nil .nil .nil .nil
  let rootH0 : Rows 10 := (∅ : Rows 10).insert newRoot rootRow0
  let rootRow1 := Function.update rootRow0 1 (.ptr uNode)
  let rootH1 : Rows 10 := (∅ : Rows 10).insert newRoot rootRow1
  have hnewNotF : newRoot ∉ frame := fun m => hdisRF newRoot (Finmap.mem_insert.mpr (.inl rfl)) m
  have hnewNotT : newRoot ∉ thU0 := fun m => hdisTR newRoot m (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl))))
  have hnewNotB : newRoot ∉ baseRowsU0 := fun m => hdisBR newRoot m (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl))))
  have hlkNewS : s.heap.lookup newRoot = some rootRow0 := by
    rw [hheap, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnewNotT hnewNotB),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  -- Steps 1–6: write `newRoot[1] := uNode` and set engine registers for `MODE 3`
  have p1 := (rWrite_runs s (tS2 M) 1 (tS0 M) hS2 hlkNewS).mono le_rfl hsSz
  let s1 : Store (TopRegs M) 10 := ⟨s.reg, thU0 ∪ baseRowsU0 ∪ (rootH1 ∪ frame)⟩
  have hs1Eq : (⟨s.reg, s.heap.insert newRoot (Function.update rootRow0 1 (s.reg (tS0 M)))⟩ : Store (TopRegs M) 10) = s1 := by
    rw [hS0]; dsimp only [s1]; congr 1
    rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases hk : k = newRoot
    · rw [hk, Finmap.lookup_insert,
        Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnewNotT hnewNotB),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hk]
      have hn0 : k ∉ rootH0 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      have hn1 : k ∉ rootH1 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      by_cases hT : k ∈ thU0
      · simp [Finmap.lookup_union_left, hT]
      · by_cases hB : k ∈ baseRowsU0
        · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hT, hB]
        · dsimp only [rootH0, rootRow0] at hn0
          dsimp only [rootH1] at hn1 ⊢
          simp [Finmap.lookup_union_right, hT, hB, hn0, hn1]
  rw [hs1Eq] at p1
  have hrootH1Keys : rootH1.keys = rootH0.keys := by simp [rootH1, rootH0, keys_insert_eq]
  have hdisTR1 : thU0.Disjoint (rootH1 ∪ frame) := fun k a b =>
    hdisTR k a (by
      rcases Finmap.mem_union.mp b with b1 | bf
      · exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hrootH1Keys ▸ Finmap.mem_keys.mpr b1)))
      · exact Finmap.mem_union.mpr (.inr bf))
  have hdisBR1 : baseRowsU0.Disjoint (rootH1 ∪ frame) := fun k a b =>
    hdisBR k a (by
      rcases Finmap.mem_union.mp b with b1 | bf
      · exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hrootH1Keys ▸ Finmap.mem_keys.mpr b1)))
      · exact Finmap.mem_union.mpr (.inr bf))
  have hdisR1F : rootH1.Disjoint frame := fun k a b =>
    hdisRF k (Finmap.mem_keys.mp (hrootH1Keys ▸ Finmap.mem_keys.mpr a)) b
  have hs1Sz : s1.size = s.size := by
    have h1 : s1.heap.keys.card = (s.heap.insert newRoot rootRow1).keys.card := by
      have : s1.heap = s.heap.insert newRoot rootRow1 := by
        have := (congrArg Store.heap hs1Eq).symm; rwa [hS0] at this
      rw [this]
    change s1.heap.keys.card = s.heap.keys.card
    rw [h1, keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkNewS))]
  have hs1P : s1.size ≤ P_cap := by omega
  have p2 := (rCopy_runs s1 (tS0 M) (tNode M)).mono le_rfl hs1P
  let s2 := s1.put (tNode M) (.ptr uNode)
  have hp2 : s1.put (tNode M) (s1.reg (tS0 M)) = s2 := by simp [s2, s1, hS0]
  rw [hp2] at p2
  have p3 := (rConst_runs s2 3 (tMode M)).mono le_rfl hs1P; let s3 := s2.put (tMode M) (.scalar 3)
  have p4 := (rClear_runs s3 (tStk M)).mono le_rfl hs1P; let s4 := s3.put (tStk M) .nil
  have p5 := (rClear_runs s4 (tNil M)).mono le_rfl hs1P; let s5 := s4.put (tNil M) .nil
  have p6 := (rConst_runs s5 5 (tDone M)).mono le_rfl hs1P; let s6 := s5.put (tDone M) (.scalar 5)
  -- Step 7: run `(engine M).bank 4` via `properFork_check_runs` + `returnDone_step` + `whileNeq_finish`
  have hR1FCard : (rootH1 ∪ frame).keys.card = 1 + frame.keys.card := by
    rw [rows_union_card hdisR1F]
    have h1 : rootH1.keys.card = 1 := by simp [rootH1, keys_insert_eq]
    omega
  let capC := joinOrdCap M na nb a0 b0 (rootH1 ∪ frame).keys.card
  have hChildC : ChildCapSpec M (.branch false fa fb) live capC :=
    ordinaryFork_delAt M (delAt_generated M ga live) (delAt_generated M gb live) (join_ord_cap M ga gb)
  have hExtCap0 := join_ext_cap M (nB0 := baseRowsU0.keys.card) (nF0 := (rootH1 ∪ frame).keys.card) ga gb hvu0
  have hExtPeakLe : pkK M * (na + nb) + pkL M * (a0.elems.card + b0.elems.card) +
      baseRowsU0.keys.card + (rootH1 ∪ frame).keys.card ≤ P_cap := by rw [hR1FCard]; exact hCapJoin.1
  have hExtCap : ExtractPeakCap M (.branch false fa fb) capC (.fork a0 b0 dirC locC phiC ownC) 0
      (UpperChain u0.pts).length ownU.keys.card baseRowsU0.keys.card (rootH1 ∪ frame).keys.card P_cap := by
    intro c ch hsub hvc hfc hch
    obtain ⟨a1, a2, a3, a4⟩ := hExtCap0 c ch hsub hvc hfc hch
    exact ⟨a1.trans hExtPeakLe, a2.trans hExtPeakLe,
      fun c' ch' h1 h2 h3 h4 => (a3 c' ch' h1 h2 h3 h4).trans hExtPeakLe, a4.trans hExtPeakLe⟩
  obtain ⟨tb1, u', th', baseRows3, topU', leafU', headU', wCheck,
      hloop1, hphiCheck, hheap1, hdisT'B3, hdisT'RF1, hdisB3RF1,
      hvu', hfits', hclean', hsubU, hlivePres, hChainEq, hHandleEq, htr', hsb', hdelta', _,
      hmode1, hstk1, _, _, hnil1, hdone1⟩ :=
    properFork_check_runs M hChildC hvu0 hfits0 hclean0 hlinj0 hU0 hsbU0 hExtCap
      hdisTB hdisTR1 hdisBR1 (show s6.base.heap = thU0 ∪ baseRowsU0 ∪ (rootH1 ∪ frame) from rfl)
      (by simp [s6, s5, s4, s3, Store.put, tMode, tStk, tNil, tDone])
      (by simp [s6, s5, s4, s3, s2, Store.put, tMode, tStk, tNil, tDone, tNode])
      (by simp [s6, s5, Store.put, tNil, tDone])
      (by simp [s6, Store.put, tDone])
  have hstkNil : tb1.reg (rStk M) = .nil := by rw [hstk1]; simp [s6, s5, s4, Store.put, tStk, tNil, tDone]
  obtain ⟨tb2, hloop2, hheap2, hmode2, _, hnil2, hdone2⟩ := returnDone_step M hmode1 hstkNil hnil1 hdone1
  have htb1Sz : tb1.size ≤ P_cap := trace_end_card_le hloop1
  have htb2Sz : tb2.size = tb1.size := by change tb2.heap.keys.card = tb1.heap.keys.card; rw [hheap2]
  have hengRuns : (engine M).Runs s6.base tb2 (wCheck + 20 + 1) P_cap :=
    (whileNeq_finish (hloop1.trans hloop2) (hmode2.trans hdone2.symm)).mono le_rfl (by omega)
  have p7 := bank4_runs hengRuns
  let s7 := tb2.extend s6.extra
  have hs7Sz : s7.size ≤ P_cap := by change tb2.size ≤ P_cap; omega
  -- Algebraic properties of `u'`
  have hliveElemsEq : u'.liveElems live = u0.liveElems live := by
    ext e; simp only [TNode.liveElems, mem_filter]
    exact ⟨fun ⟨he, hl⟩ => ⟨hsubU he, hl⟩, fun ⟨he, hl⟩ => ⟨hlivePres e he hl, hl⟩⟩
  have hlivePts' : u'.livePts live = S := by rw [TNode.livePts, hliveElemsEq]; exact hLivePts0
  have hrootLive' : u'.RootLive live := by
    intro q hqV'
    have hqV0 : q ∈ vertexFinset u0.pts := mem_vertexFinset.mpr (mem_upperChain.mp (hChainEq ▸ mem_upperChain.mpr (mem_vertexFinset.mp hqV')))
    have hlv := hRlive0 q hqV0
    simp only [TNode.liveAt] at hlv ⊢
    rwa [hHandleEq q hqV0]
  have hChain' : UpperChain u'.pts = UpperChain S := by rw [hrootLive'.chain_eq_livePts, hlivePts']
  -- Step 8: read `uNode[2]` into `tA0`
  obtain ⟨uRow', huLk', hu2'⟩ := treeRep_root_head_lookup htr'
  have huLkS7 : s7.heap.lookup uNode = some uRow' := by
    change tb2.heap.lookup uNode = some uRow'
    rw [hheap2, hheap1]
    have hIn : uNode ∈ th' := Finmap.mem_of_lookup_eq_some huLk'
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hIn)), Finmap.lookup_union_left hIn]; exact huLk'
  have hs7S0 : s7.reg (tS0 M) = .ptr uNode := by simp [s7, tS0, s6, s5, s4, s3, s2, s1, Store.put, hS0]
  have hs7S2 : s7.reg (tS2 M) = .ptr newRoot := by simp [s7, tS2, s6, s5, s4, s3, s2, s1, Store.put, hS2]
  have hs7SNil : s7.reg (sNil M) = .nil := by simp [s7, sNil, s6, s5, s4, s3, s2, s1, Store.put, hsNil]
  have p8 := (rRead_runs s7 (tS0 M) 2 (tA0 M) hs7S0 huLkS7).mono le_rfl hs7Sz
  let s8 := s7.put (tA0 M) (optPtr headU')
  have hp8 : s7.put (tA0 M) (uRow' 2) = s8 := by simp [s8, hu2']
  rw [hp8] at p8
  -- Step 9: run `(buildRootChainCode M).bank 4`
  obtain ⟨entAddrs, _, hsubEnt, hpktEnt⟩ := htr'.packet10 hvu' (intDir := nodeDir u') (fun _ _ => rfl)
  obtain ⟨hentSnd, hentHd, hentSp0⟩ := packet10_to_buildRCEntries hpktEnt
  let entriesE := entAddrs.zip ((UpperChain u'.pts).map (fun q => (u'.handleOf q, q)))
  let rcFr := th' ∪ (rootH1 ∪ frame)
  have hdisB3RcFr : baseRows3.Disjoint rcFr := rows_disjoint_union_right.mpr ⟨hdisT'B3.symm, hdisB3RF1⟩
  have hentSp : ∀ i (hi : i < entriesE.length), ∃ row, rcFr.lookup entriesE[i].1 = some row ∧
      row 0 = .ptr entriesE[i].2.1 ∧ row 1 = optPtr (entriesE[i + 1]?.map Prod.fst) := by
    intro i hi
    obtain ⟨row, lk, r0, r1⟩ := hentSp0 i hi
    have hIn : entriesE[i].1 ∈ th' := Finmap.mem_of_lookup_eq_some lk
    exact ⟨row, by dsimp only [rcFr]; rw [Finmap.lookup_union_left hIn]; exact lk, r0, r1⟩
  have hentNdB : (entriesE.map (fun x => x.2.1)).Nodup := by
    have h1 : entriesE.map (fun x => x.2.1) = (UpperChain u'.pts).map u'.handleOf := by
      have : entriesE.map (fun x => x.2.1) = (entriesE.map Prod.snd).map Prod.fst := by rw [List.map_map]; rfl
      rw [this, hentSnd, List.map_map]; rfl
    rw [h1]
    exact (upperChain_nodup' u'.pts).map_on fun q1 h1 q2 h2 eq =>
      hvu'.handleOf_injOn (Finset.mem_coe.mpr (mem_vertexFinset.mpr (mem_upperChain.mp h1)))
        (Finset.mem_coe.mpr (mem_vertexFinset.mpr (mem_upperChain.mp h2))) eq
  have hentBase : ∀ x ∈ entriesE, ∃ row, baseRows3.lookup x.2.1 = some row ∧ row 2 = .ptr (d.base x.2.2) := by
    intro x hx
    have hmem : x.2 ∈ (UpperChain u'.pts).map (fun q => (u'.handleOf q, q)) := hentSnd ▸ List.mem_map_of_mem hx
    obtain ⟨q, hqU, hqEq⟩ := List.mem_map.mp hmem
    have hqV : q ∈ vertexFinset u'.pts := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
    have hliveQ : live (u'.handleOf q) = true := hrootLive' q hqV
    have heElem : (u'.handleOf q, q) ∈ u'.elems := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV))
    have heBs : (u'.handleOf q, q) ∈ bs := hTreeSubBs _ (hsubU heElem)
    have hlk0 := hBT0.2.2 _ heBs
    have hIn3 : u'.handleOf q ∈ baseRows3 :=
      Finmap.mem_keys.mp (hdelta'.keys_eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk0))
    obtain ⟨row3, lk3⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hIn3)
    have hf := hdelta'.fields_keep _ _ row3 hlk0 lk3
    refine ⟨row3, by rw [← hqEq]; exact lk3, ?_⟩
    rw [← hqEq]; simpa [hliveQ, baseRow, mkRow, optPtr] using hf.2.2.1
  have hs8Heap : s8.base.heap = baseRows3 ∪ rcFr := by
    have h8H : s8.base.heap = th' ∪ baseRows3 ∪ (rootH1 ∪ frame) := hheap2.trans hheap1
    rw [h8H]; dsimp only [rcFr]; apply Finmap.ext_lookup; intro k
    by_cases hB : k ∈ baseRows3
    · have hnT : k ∉ th' := fun m => hdisT'B3 k m hB
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, hnT]
    · by_cases hT : k ∈ th'
      · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hB, hT]
      · simp [Finmap.lookup_union_right, hB, hT]
  obtain ⟨tb9, rcRows, baseRows4, rcList, rcHead, q9b, hheap9,
      hdisRcB4, hdisRcFr, hdisB4Fr, hrcListMap, hrcDllE, hb4Keys, hb4Out, hb4In, hA1Rc, _⟩ :=
    buildRootChain_runs M hentSp hentNdB hentBase hdisB3RcFr hs8Heap
      (by dsimp only [entriesE]; simpa [s8, Store.put, tA0, liftReg, Store.base] using hentHd)
      (by
        have h1 : s8.base.reg (rNil M) = tb2.reg (rNil M) := by simp [s8, s7, Store.put, tA0]
        rw [h1, hnil2])
  have hentLenLe : entriesE.length ≤ na + nb := by
    have h1 : entriesE.length = (UpperChain u'.pts).length := by
      have := congrArg List.length hentSnd; simpa [entriesE] using this
    rw [h1, chain_length]
    have h2 := vertexFinset_card_le_elems u'
    have h3 : u'.elems.card ≤ a0.elems.card + b0.elems.card := by
      have := card_le_card hsubU
      have h0 : u0.elems.card ≤ a0.elems.card + b0.elems.card := by
        simp only [u0, TNode.elems, List.toFinset_nil, Finset.union_empty]
        exact Finset.card_union_le ..
      dsimp only [u0] at h0
      omega
    omega
  have hs8RcCap : s8.base.size + entriesE.length ≤ P_cap := by
    have hth'C : th'.keys.card ≤ 11 * (M.C + 1) * (na + nb) := by
      rw [htr'.card_eq]
      obtain ⟨hn, he⟩ := TNode.generated_entries (Generated.join ga gb) u' hvu' hfits'
      have hc := TNode.cache_space hvu'
      have he' : u'.elems.card ≤ na + nb := by
        have h1 := card_le_card hsubU
        have h0 : u0.elems.card ≤ a0.elems.card + b0.elems.card := by
          simp only [u0, TNode.elems, List.toFinset_nil, Finset.union_empty]
          exact Finset.card_union_le ..
        dsimp only [u0] at h0
        omega
      have hne : u'.nodes + u'.entries ≤ 11 * (na + nb) := by omega
      have hm1 := Nat.mul_le_mul_left M.C hne
      have hm2 : 11 * (M.C + 1) * (na + nb) = M.C * (11 * (na + nb)) + 11 * (na + nb) := by ring
      omega
    have hb3C : baseRows3.keys.card = baseRowsU0.keys.card := by rw [hdelta'.keys_eq]
    have h8sz : s8.base.size = th'.keys.card + baseRows3.keys.card + (rootH1 ∪ frame).keys.card := by
      have h8H : s8.base.heap = th' ∪ baseRows3 ∪ (rootH1 ∪ frame) := hheap2.trans hheap1
      change s8.base.heap.keys.card = _
      rw [h8H, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisT'RF1, hdisB3RF1⟩), rows_union_card hdisT'B3]
    omega
  have p9 := (bank4_runs q9b).mono le_rfl hs8RcCap
  let s9 := tb9.extend s8.extra
  have hs9Sz : s9.size ≤ P_cap := by
    obtain ⟨_, _, tr⟩ := q9b
    exact (trace_end_card_le tr).trans hs8RcCap
  -- Steps 10–11: write `newRoot[0] := rcHead` and copy `newRoot → topPub 9`
  have hdisRcT' : rcRows.Disjoint th' := fun k a b => hdisRcFr k a (Finmap.mem_union.mpr (.inl b))
  have hdisRcR1 : rcRows.Disjoint rootH1 := fun k a b => hdisRcFr k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl b))))
  have hdisRcF : rcRows.Disjoint frame := fun k a b => hdisRcFr k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr b))))
  have hdisB4T' : baseRows4.Disjoint th' := fun k a b => hdisB4Fr k a (Finmap.mem_union.mpr (.inl b))
  have hdisB4R1 : baseRows4.Disjoint rootH1 := fun k a b => hdisB4Fr k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl b))))
  have hdisB4F : baseRows4.Disjoint frame := fun k a b => hdisB4Fr k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr b))))
  have hdisT'R1 : th'.Disjoint rootH1 := fun k a b => hdisT'RF1 k a (Finmap.mem_union.mpr (.inl b))
  have hdisT'F : th'.Disjoint frame := fun k a b => hdisT'RF1 k a (Finmap.mem_union.mpr (.inr b))
  have hnewNotOwn : newRoot ∉ rcRows ∪ baseRows4 ∪ th' := fun m => by
    have hInR1 : newRoot ∈ rootH1 := Finmap.mem_insert.mpr (.inl rfl)
    rcases Finmap.mem_union.mp m with m1 | mT
    · rcases Finmap.mem_union.mp m1 with mR | mB
      · exact hdisRcR1 newRoot mR hInR1
      · exact hdisB4R1 newRoot mB hInR1
    · exact hdisT'R1 newRoot mT hInR1
  have hlkNewS9 : s9.heap.lookup newRoot = some rootRow1 := by
    change tb9.heap.lookup newRoot = some rootRow1
    rw [hheap9]
    have hInR1 : newRoot ∈ rootH1 := Finmap.mem_insert.mpr (.inl rfl)
    have hnRB : newRoot ∉ rcRows ∪ baseRows4 := fun m => hnewNotOwn (Finmap.mem_union.mpr (.inl m))
    have hnT : newRoot ∉ th' := fun m => hnewNotOwn (Finmap.mem_union.mpr (.inr m))
    rw [Finmap.lookup_union_right hnRB]; dsimp only [rcFr]
    rw [Finmap.lookup_union_right hnT, Finmap.lookup_union_left hInR1, Finmap.lookup_insert]
  have hs9S2 : s9.reg (tS2 M) = .ptr newRoot := by simp [s9, tS2, s8, Store.put, hs7S2]
  have hs9A1 : s9.reg (tA1 M) = optPtr rcHead := by simp [s9, tA1, hA1Rc]
  have p10 := (rWrite_runs s9 (tS2 M) 0 (tA1 M) hs9S2 hlkNewS9).mono le_rfl hs9Sz
  let hdrRow := headerRow rcHead uNode blHead blTail
  have hhdrEq : Function.update rootRow1 0 (optPtr rcHead) = hdrRow := by
    funext k; fin_cases k <;> simp [hdrRow, headerRow, rootRow1, rootRow0, mkRow]
  let owned' := (rcRows ∪ baseRows4 ∪ th').insert newRoot hdrRow
  let s10 : Store (TopRegs M) 10 := ⟨s9.reg, owned' ∪ frame⟩
  have hs10Eq : (⟨s9.reg, s9.heap.insert newRoot (Function.update rootRow1 0 (s9.reg (tA1 M)))⟩ : Store (TopRegs M) 10) = s10 := by
    rw [hs9A1, hhdrEq]; dsimp only [s10]; congr 1
    change tb9.heap.insert newRoot hdrRow = owned' ∪ frame
    rw [hheap9]; apply Finmap.ext_lookup; intro k
    by_cases hk : k = newRoot
    · rw [hk, Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hk]
      have hnR1 : k ∉ rootH1 := fun m => (Finmap.mem_insert.mp m).elim hk Finmap.notMem_empty
      by_cases hR : k ∈ rcRows
      · have hO : k ∈ owned' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hR)))))
        simp [owned', Finmap.lookup_union_left, Finmap.lookup_insert_of_ne _ hk, hR, hO]
      · by_cases hB : k ∈ baseRows4
        · have hO : k ∈ owned' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hB)))))
          simp [owned', Finmap.lookup_union_left, Finmap.lookup_union_right, Finmap.lookup_insert_of_ne _ hk, hR, hB, hO]
        · by_cases hT : k ∈ th'
          · have hO : k ∈ owned' := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inr hT)))
            simp [owned', rcFr, Finmap.lookup_union_left, Finmap.lookup_union_right, Finmap.lookup_insert_of_ne _ hk, hR, hB, hT, hO]
          · have hnO : k ∉ owned' := fun m =>
              (Finmap.mem_insert.mp m).elim hk fun m1 =>
                (Finmap.mem_union.mp m1).elim (fun m2 => (Finmap.mem_union.mp m2).elim hR hB) hT
            simp [rcFr, Finmap.lookup_union_right, hR, hB, hT, hnR1, hnO]
  rw [hs10Eq] at p10
  have hs10Sz : s10.size ≤ P_cap := by
    have h1 : s10.size = s9.size := by
      have : s10.heap = s9.heap.insert newRoot hdrRow := by
        have := (congrArg Store.heap hs10Eq).symm; rwa [hs9A1, hhdrEq] at this
      change s10.heap.keys.card = s9.heap.keys.card
      rw [this, keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkNewS9))]
    omega
  have p11 := (rCopy_runs s10 (tS2 M) (topPub M 9)).mono le_rfl hs10Sz
  let s11 := s10.put (topPub M 9) (.ptr newRoot)
  have hp11 : s10.put (topPub M 9) (s10.reg (tS2 M)) = s11 := by simp [s11, s10, hs9S2]
  rw [hp11] at p11
  -- Assemble `DLL`, `BaseTable`, `owned'.Disjoint frame`, and run composition!
  let rcCells' := rcList.map (fun x => (x.1, x.2.2))
  have hrcCellsMatch : rcCells'.map Prod.snd = UpperChain S := by
    have h1 : rcCells'.map Prod.snd = (rcList.map Prod.snd).map Prod.snd := by
      simp only [rcCells', List.map_map]; rfl
    rw [h1, hrcListMap, hentSnd, List.map_map]
    exact (List.map_id _).trans hChain'
  have hrcDll' : DLL (fun q n p => rootCellRow (d.base q) n p (u'.handleOf q)) rcRows none rcHead rcCells' := by
    have hsub : ∀ x ∈ rcList, x.2.1 = u'.handleOf x.2.2 := fun x hx => by
      have hm : x.2 ∈ (UpperChain u'.pts).map (fun q => (u'.handleOf q, q)) := hentSnd ▸ hrcListMap ▸ List.mem_map_of_mem hx
      obtain ⟨q, _, hqEq⟩ := List.mem_map.mp hm
      rw [← hqEq]
    have aux : ∀ (prev head : Option ℕ) (xs : List (ℕ × Elem)) (h : Rows 10),
        (∀ x ∈ xs, x.2.1 = u'.handleOf x.2.2) →
        DLL (fun e n p => rootCellRow (d.base e.2) n p e.1) h prev head xs →
        DLL (fun q n p => rootCellRow (d.base q) n p (u'.handleOf q)) h prev head (xs.map (fun x => (x.1, x.2.2))) := by
      intro prev head xs h hs hd
      induction xs generalizing prev head h with
      | nil => exact hd
      | cons x rest ih =>
        rcases x with ⟨a, e⟩
        obtain ⟨rfl, restH, hnot, hrowEq, hrest⟩ := hd
        have hhdR : ((rest.map (fun y => (y.1, y.2.2))).head?.map Prod.fst) = rest.head?.map Prod.fst := by
          cases rest <;> rfl
        have hhe : e.1 = u'.handleOf e.2 := hs (a, e) List.mem_cons_self
        refine ⟨rfl, restH, hnot, ?_, ?_⟩
        · dsimp only; rw [hhdR, ← hhe]; exact hrowEq
        · rw [hhdR]
          exact ih (some a) (rest.head?.map Prod.fst) restH
            (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hrest
    exact aux none rcHead rcList rcRows hsub hrcDllE
  have hBT4 : BaseTable d live
      (fun x => decide (∃ q ∈ UpperChain S, u'.handleOf q = x))
      (fun x => (rcCells'.find? (fun cp => u'.handleOf cp.2 == x)).map Prod.fst)
      leafU' topU' bs baseRows4 :=
    join_baseTable hBT0 (fun b hb => treeRep_leafMap_none_of_notMem hU0 hb)
      (fun b hb => treeRep_topIn_none_of_notMem hU0 hb)
      hvu' hsubU hTreeSubBs htr' hsb' hdelta' hChain'
      (hrcListMap.trans hentSnd) hb4Keys
      (fun b hb => hb4Out b (by
        have h1 : entriesE.map (fun x => x.2.1) = ((UpperChain u'.pts).map (fun q => (u'.handleOf q, q))).map Prod.fst := by
          have : entriesE.map (fun x => x.2.1) = (entriesE.map Prod.snd).map Prod.fst := by rw [List.map_map]; rfl
          rw [this, hentSnd]
        rwa [h1]))
      hb4In
  have hdisOwnF : owned'.Disjoint frame := fun k a b => by
    rcases Finmap.mem_insert.mp a with hkEq | a1
    · exact hnewNotF (hkEq ▸ b)
    · rcases Finmap.mem_union.mp a1 with a2 | hT
      · rcases Finmap.mem_union.mp a2 with hR | hB
        · exact hdisRcF k hR b
        · exact hdisB4F k hB b
      · exact hdisT'F k hT b
  have hRun :=
    seqList_cons_le (sNil M) p1 (seqList_cons_le (sNil M) p2 (seqList_cons_le (sNil M) p3
    (seqList_cons_le (sNil M) p4 (seqList_cons_le (sNil M) p5 (seqList_cons_le (sNil M) p6
    (seqList_cons_le (sNil M) p7 (seqList_cons_le (sNil M) p8 (seqList_cons_le (sNil M) p9
    (seqList_pair_le (sNil M) p10 p11)))))))))
  exact ⟨s11, u', th', rcRows, baseRows4, topU', leafU', headU', rcHead, rcCells', _,
    hRun, by dsimp only [u0] at hphiCheck ⊢; omega, rfl, hdisOwnF, hdisB4T'.symm, hdisRcT'.symm, hdisRcB4.symm, hnewNotOwn,
    hvu', hfits', hclean', hrootLive', hlivePts', hsubU, hlivePres, htr',
    hrcCellsMatch, hrcDll', hBT4, by simp [s11, Store.put]⟩

/-! ### Top-Level `joinCode` and `join_runs` -/

def joinCode (M : PhysMerger) : Routine (TopRegs M) 10 :=
  seqList (sNil M) [
    joinPrepCode M,
    joinMakeForkCode false M,
    joinAllocEmptyLeafCode M,
    joinMakeForkCode true M,
    joinCheckAndFinishCode M
  ]

private theorem levelCredit_le_of_rootLive {M : PhysMerger} {live : ℕ → Bool} {t : TNode M}
    (hrl : t.RootLive live) :
    t.levelCredit live ≤ 8 * ((t.liveElems live).card : ℤ) := by
  have hdead : deadCount (t.liveAt live) (UpperChain t.pts) = 0 := by
    unfold deadCount
    have hf : (UpperChain t.pts).filter (fun q => !t.liveAt live q) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      have hqV : q ∈ vertexFinset t.pts := mem_vertexFinset.mpr (mem_upperChain.mp hq)
      simp [hrl q hqV]
    simp [hf]
  have hlc0 : (0 : ℤ) ≤ liveCount (t.liveAt live) (UpperChain t.pts) := by
    unfold liveCount; exact Nat.cast_nonneg _
  unfold TNode.levelCredit
  rw [hdead]; omega

private theorem fork_rootLive {M : PhysMerger} {live : ℕ → Bool} {l r : TNode M}
    {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hl : l.RootLive live) (hr : r.RootLive live) :
    (TNode.fork l r dir loc phiM ownM).RootLive live := by
  intro q hqV
  have hqU : q ∈ vertexFinset (l.pts ∪ r.pts) := by simpa [TNode.pts_fork] using hqV
  rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hqU)) with hql | hqr
  · have hqL : q ∈ vertexFinset l.pts := visible_in_child subset_union_left hql hqU
    have heq := hv.handleOf_eq hqV (Finset.mem_union_left _ (TNode.handleOf_mem hql))
    simp only [TNode.liveAt] at hl ⊢
    rw [← heq]; exact hl q hqL
  · have hqR : q ∈ vertexFinset r.pts := visible_in_child subset_union_right hqr hqU
    have heq := hv.handleOf_eq hqV (Finset.mem_union_right _ (TNode.handleOf_mem hqr))
    simp only [TNode.liveAt] at hr ⊢
    rw [← heq]; exact hr q hqR

private theorem join_phi_bound {M : PhysMerger} {live live1 live2 : ℕ → Bool}
    {t1 t2 : TNode M} {w1 w2 phi1 phi2 dirC phiC dirU phiU : ℕ}
    {locC locU : LocatorTable} {ownC ownU : Rows 10}
    (hphi1 : phi1 = t1.mergerPhi + unitWeight M * (t1.totalCredit live1).toNat)
    (hphi2 : phi2 = t2.mergerPhi + unitWeight M * (t2.totalCredit live2).toNat)
    (hl1 : ∀ b ∈ t1.addrs, live b = live1 b)
    (hl2 : ∀ b ∈ t2.addrs, live b = live2 b)
    (he1 : t1.elems.card ≤ w1) (he2 : t2.elems.card ≤ w2)
    (hvc : (TNode.fork t1 t2 dirC locC phiC ownC).Valid M)
    (hvu : (TNode.fork (.fork t1 t2 dirC locC phiC ownC) (.leaf []) dirU locU phiU ownU).Valid M)
    (hrl1 : t1.RootLive live) (hrl2 : t2.RootLive live) :
    let c0 : TNode M := .fork t1 t2 dirC locC phiC ownC
    let u0 : TNode M := .fork c0 (.leaf []) dirU locU phiU ownU
    treePhi M live u0 ≤ phi1 + phi2 + phiC + phiU + 64 * unitWeight M * (w1 + w2) := by
  intro c0 u0
  have hrlX : (TNode.leaf (M := M) []).RootLive live := fun q hq => by
    have := upperVertices_subset _ (mem_vertexFinset.mp hq); simp [TNode.pts_leaf] at this
  have hrlC := fork_rootLive hvc hrl1 hrl2
  have hrlU := fork_rootLive hvu hrlC hrlX
  have hlcC := levelCredit_le_of_rootLive hrlC
  have hlcU := levelCredit_le_of_rootLive hrlU
  have hcCard : (c0.liveElems live).card ≤ w1 + w2 := by
    have h1 : (c0.liveElems live).card ≤ c0.elems.card := Finset.card_filter_le ..
    have h2 : c0.elems.card ≤ t1.elems.card + t2.elems.card := Finset.card_union_le ..
    omega
  have huCard : (u0.liveElems live).card ≤ w1 + w2 := by
    have h1 : (u0.liveElems live).card ≤ u0.elems.card := Finset.card_filter_le ..
    have h2 : u0.elems.card ≤ t1.elems.card + t2.elems.card := by
      dsimp only [u0, c0]; rw [TNode.elems, TNode.elems, TNode.elems]; simp; exact Finset.card_union_le ..
    omega
  have htc1 : t1.totalCredit live = t1.totalCredit live1 := test_totalCredit live live1 t1 hl1
  have htc2 : t2.totalCredit live = t2.totalCredit live2 := test_totalCredit live live2 t2 hl2
  have htcX : (TNode.leaf (M := M) []).totalCredit live = 0 := by
    have hUempty : UpperChain (∅ : Finset Point) = [] := by
      simpa [TNode.pts_leaf] using upperChain_empty_leaf M
    simp [TNode.totalCredit, TNode.credit, TNode.internalCredit, TNode.levelCredit,
      TNode.leafCredit, TNode.liveElems, TNode.elems, TNode.pts_leaf, hUempty, liveCount, deadCount]
  have htcC : c0.totalCredit live = t1.totalCredit live + t2.totalCredit live + 4 * c0.levelCredit live := by
    simp only [c0, TNode.totalCredit, TNode.credit, TNode.internalCredit]; ring
  have htcU : u0.totalCredit live = c0.totalCredit live + 4 * u0.levelCredit live := by
    have h := TNode.forkAt_totalCredit (M := M) live false c0 (.leaf []) dirU locU phiU ownU
    dsimp only [TNode.forkAt] at h
    rw [htcX, add_zero] at h
    exact h
  have hnn1 := TNode.totalCredit_nonneg live1 t1
  have hnn2 := TNode.totalCredit_nonneg live2 t2
  have hnnU := TNode.totalCredit_nonneg live u0
  have htoNat : (u0.totalCredit live).toNat ≤ (t1.totalCredit live1).toNat + (t2.totalCredit live2).toNat + 64 * (w1 + w2) := by
    dsimp only [c0, u0] at hlcC hlcU hcCard huCard htcC htcU hnnU ⊢
    omega
  have hmPhi : u0.mergerPhi = t1.mergerPhi + t2.mergerPhi + phiC + phiU := by
    simp [u0, c0, TNode.mergerPhi]
  unfold treePhi
  rw [hmPhi, hphi1, hphi2]
  have hmul := Nat.mul_le_mul_left (unitWeight M) htoNat
  have hdist : unitWeight M * ((t1.totalCredit live1).toNat + (t2.totalCredit live2).toNat + 64 * (w1 + w2)) =
      unitWeight M * (t1.totalCredit live1).toNat + unitWeight M * (t2.totalCredit live2).toNat +
        64 * unitWeight M * (w1 + w2) := by ring
  omega

/-- Top-level binary join matching `PhysJoinDelete.join_runs` verbatim with `C := joinConst M`. -/
theorem join_runs (M : PhysMerger) (d : Directory) (r1 r2 : ℕ) (h1 h2 : Point → ℕ)
    (H1 S1 H2 S2 : Finset Point) (w1 w2 phi1 phi2 : ℕ)
    (s : Store (TopRegs M) 10) (own1 own2 frame : Rows 10)
    (hrep1 : BlockRep M d r1 h1 H1 S1 w1 phi1 own1)
    (hrep2 : BlockRep M d r2 h2 H2 S2 w2 phi2 own2)
    (hdisS : Disjoint S1 S2)
    (hheap : s.heap = own1 ∪ own2 ∪ frame)
    (hdis12 : own1.Disjoint own2) (hdis1F : own1.Disjoint frame) (hdis2F : own2.Disjoint frame)
    (hdir : DirStored10 d frame (H1 ∪ H2))
    (hr0 : s.reg ⟨0, by unfold TopRegs Regs; have := M.hregs; omega⟩ = .ptr r1)
    (hr1 : s.reg ⟨1, by unfold TopRegs Regs; have := M.hregs; omega⟩ = .ptr r2) :
    let handle' := fun p => if p ∈ S1 then h1 p else h2 p
    ∃ t owned root phi work,
      (joinCode M).Runs s t work (joinConst M * (1 + w1 + w2) + frame.keys.card) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg ⟨9, by unfold TopRegs Regs; have := M.hregs; omega⟩ = .ptr root ∧
      BlockRep M d root handle' (S1 ∪ S2) (S1 ∪ S2) (w1 + w2) phi owned ∧
      work + phi ≤ phi1 + phi2 + joinConst M * (1 + w1 + w2) := by
  rcases hrep1 with ⟨st1⟩
  rcases hrep2 with ⟨st2⟩
  intro handle'
  set P_cap := joinConst M * (1 + w1 + w2) + frame.keys.card
  let live := fun x => if x ∈ st1.baseRows then st1.live x else st2.live x
  let leaf12 := fun x => if x ∈ st1.tree.addrs then st1.leafMap x else st2.leafMap x
  let top12 := fun x => if x ∈ st1.tree.addrs then st1.topIn x else st2.topIn x
  -- Basic size & disjointness facts between `st1` and `st2`
  have hr0' : s.reg (topPub M 0) = .ptr r1 := hr0
  have hr1' : s.reg (topPub M 1) = .ptr r2 := hr1
  have hlive1Space := BlockRep.live_space ⟨st1⟩
  have hlive2Space := BlockRep.live_space ⟨st2⟩
  have htree1Le : st1.tree.elems.card ≤ w1 := block_tree_elems_le_weight st1
  have htree2Le : st2.tree.elems.card ≤ w2 := block_tree_elems_le_weight st2
  have hv1Le : (UpperChain st1.tree.pts).length ≤ w1 := by
    rw [chain_length]; exact (vertexFinset_card_le_elems st1.tree).trans htree1Le
  have hv2Le : (UpperChain st2.tree.pts).length ≤ w2 := by
    rw [chain_length]; exact (vertexFinset_card_le_elems st2.tree).trans htree2Le
  have hsSz : s.size ≤ jdConst M * (1 + w1) + jdConst M * (1 + w2) + frame.keys.card := by
    change s.heap.keys.card ≤ _
    rw [hheap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdis1F, hdis2F⟩), rows_union_card hdis12]
    omega
  have hjdLeJoin : 2 * jdConst M ≤ joinConst M := by unfold jdConst joinConst unitWeight; omega
  have hsSzP : s.size ≤ P_cap := by
    have h1 := Nat.mul_le_mul_right (1 + w1 + w2) hjdLeJoin
    have h2 : 2 * jdConst M * (1 + w1 + w2) = jdConst M * (1 + w1 + w2) + jdConst M * (1 + w1 + w2) := by ring
    have h3 : jdConst M * (1 + w1) ≤ jdConst M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    have h4 : jdConst M * (1 + w2) ≤ jdConst M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- Address & vertex disjointness between `st1.tree` and `st2.tree`
  have hdisB1B2 : st1.baseRows.Disjoint st2.baseRows := fun k a b =>
    hdis12 k (by rw [st1.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr a))))))
      (by rw [st2.hOwnedEq]; exact Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))
  have hsubAddr1 : ∀ b ∈ st1.tree.addrs, b ∈ st1.baseRows := fun b hb => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (st1.hTreeSubBs e he)))
  have hsubAddr2 : ∀ b ∈ st2.tree.addrs, b ∈ st2.baseRows := fun b hb => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact Finmap.mem_keys.mp (st2.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (st2.hTreeSubBs e he)))
  have hdisAddr12 : Disjoint st1.tree.addrs st2.tree.addrs := Finset.disjoint_left.mpr fun b h1 h2 =>
    hdisB1B2 b (hsubAddr1 b h1) (hsubAddr2 b h2)
  have hdisVert12 : Disjoint (vertexFinset st1.tree.pts) (vertexFinset st2.tree.pts) := by
    have hC1 : vertexFinset st1.tree.pts = vertexFinset S1 := by
      have := st1.hRootLive.chain_eq_livePts; rw [st1.hLivePts] at this
      ext q; simp only [mem_vertexFinset, ← mem_upperChain, this]
    have hC2 : vertexFinset st2.tree.pts = vertexFinset S2 := by
      have := st2.hRootLive.chain_eq_livePts; rw [st2.hLivePts] at this
      ext q; simp only [mem_vertexFinset, ← mem_upperChain, this]
    rw [hC1, hC2]
    exact Finset.disjoint_left.mpr fun q q1 q2 =>
      Finset.disjoint_left.mp hdisS (upperVertices_subset _ (mem_vertexFinset.mp q1))
        (upperVertices_subset _ (mem_vertexFinset.mp q2))
  have hl1Eq : ∀ b ∈ st1.tree.addrs, live b = st1.live b := fun b hb => by simp [live, hsubAddr1 b hb]
  have hl2Eq : ∀ b ∈ st2.tree.addrs, live b = st2.live b := fun b hb => by
    have hnot1 : b ∉ st1.baseRows := fun m => hdisB1B2 b m (hsubAddr2 b hb)
    simp [live, hnot1]
  -- Phase 1: `joinPrep_runs`
  obtain ⟨s1, newRoot, baseRows12, wPrep, qPrep, hwPrep, hs1Heap,
      hdisT1T2, hdisT1B12, hdisT2B12, hdisT1RF, hdisT2RF, hdisB12RF, hdisRootF,
      hb12Keys, hBT12, hs1S0, hs1S1, hs1S2, hs1SNil, hs1TNil⟩ :=
    joinPrep_runs M st1 st2 hdis12 hdis1F hdis2F hheap hr0' hr1'
  let rootRow0 := mkRow .nil .nil (.ptr st1.blHead) (.ptr st2.blTail) .nil .nil .nil .nil .nil .nil
  let rootH : Rows 10 := (∅ : Rows 10).insert newRoot rootRow0
  have hsb1_12 : SubBase live st1.tree (fun _ => none) st1.topIn st1.leafMap baseRows12 := by
    intro e he
    have he1 : e.1 ∈ st1.tree.addrs := mem_image_of_mem Prod.fst he
    have hlk := hBT12.2.2 e (List.mem_append_left _ (st1.hTreeSubBs e he))
    refine ⟨_, hlk, rfl, rfl, rfl, by simp [he1, baseRow, mkRow],
      by simp [he1, baseRow, mkRow], fun _ => by simp [he1, baseRow, mkRow]⟩
  have hsb2_12 : SubBase live st2.tree (fun _ => none) st2.topIn st2.leafMap baseRows12 := by
    intro e he
    have he2 : e.1 ∈ st2.tree.addrs := mem_image_of_mem Prod.fst he
    have hnot1 : e.1 ∉ st1.tree.addrs := fun m => Finset.disjoint_left.mp hdisAddr12 m he2
    have hlk := hBT12.2.2 e (List.mem_append_right _ (st2.hTreeSubBs e he))
    refine ⟨_, hlk, rfl, rfl, rfl, by simp [hnot1, baseRow, mkRow],
      by simp [hnot1, baseRow, mkRow], fun _ => by simp [hnot1, baseRow, mkRow]⟩
  -- Phase 2a: build ordinary fork `c0 = .fork st1.tree st2.tree`
  obtain ⟨s2, cNode, dirC, phiC, wC, locC, ownC, thC, baseRowsC, topC, headC,
      qC, hwC, hs2Heap, hdisThCB, hdisThCRF, hdisBCRF, hvc0, htrC, hsbC, hbCKeys, hkeepC, htopCNone,
      hs2S0, hs2S2, hs2SNil, hs2TNil⟩ :=
    joinMakeFork_runs M false st1.hValid st2.hValid hdisAddr12 hdisVert12
      st1.hTreeRep st2.hTreeRep hsb1_12 hsb2_12
      hdisT1T2 hdisT1B12 hdisT1RF hdisT2B12 hdisT2RF hdisB12RF
      hs1Heap hs1S0 hs1S1 hs1SNil hs1TNil
  let c0 : TNode M := .fork st1.tree st2.tree dirC locC phiC ownC
  let leafC := fun b => if b ∈ st1.tree.addrs then st1.leafMap b else st2.leafMap b
  have hBTC : BaseTable d live (fun _ => false) (fun _ => none) leafC topC (st1.bs ++ st2.bs) baseRowsC := by
    refine ⟨hBT12.1, hbCKeys.trans hBT12.2.1, fun e he => ?_⟩
    have hlk12 := hBT12.2.2 e he
    have hInC : e.1 ∈ baseRowsC := Finmap.mem_keys.mp (hbCKeys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk12))
    obtain ⟨rowC, lkC⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hInC)
    have hf := hkeepC e.1 _ rowC hlk12 lkC
    rw [lkC]; congr 1
    apply baseRow_eq_of_fields'
    · exact hf.1
    · exact hf.2.1
    · exact hf.2.2.1
    · exact hf.2.2.2.1
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.2.1
    · by_cases hm : e.1 ∈ c0.addrs
      · obtain ⟨e', he', hfst⟩ := mem_image.mp hm
        have heBs : e' ∈ st1.bs ++ st2.bs := by
          rcases Finset.mem_union.mp he' with h1 | h2
          · exact List.mem_append_left _ (st1.hTreeSubBs e' h1)
          · exact List.mem_append_right _ (st2.hTreeSubBs e' h2)
        have heEq : e' = e := nodup_fst_eq hBT12.1 heBs he hfst
        subst heEq
        obtain ⟨r', l', _, _, _, _, _, r8'⟩ := hsbC e' he'
        obtain rfl := Option.some.inj (lkC.symm.trans l'); exact r8' rfl
      · have hnl : e.1 ∉ st1.tree.addrs := fun m => by
          rcases Finset.mem_image.mp m with ⟨x, hx, hEq⟩
          exact hm (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, hEq⟩)
        have hnr : e.1 ∉ st2.tree.addrs := fun m => by
          rcases Finset.mem_image.mp m with ⟨x, hx, hEq⟩
          exact hm (Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, hEq⟩)
        have hnotU : e.1 ∉ (UpperChain (st1.tree.pts ∪ st2.tree.pts)).map (TNode.forkDir st1.tree st2.tree).base := by
          intro hmap
          obtain ⟨q, hqU, hqb⟩ := List.mem_map.mp hmap
          have hqV : q ∈ vertexFinset (st1.tree.pts ∪ st2.tree.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
          rcases mem_union.mp (upperVertices_subset _ (mem_vertexFinset.mp hqV)) with hl | hr
          · have hqL := visible_in_child subset_union_left hl hqV
            have : (TNode.forkDir st1.tree st2.tree).base q = st1.tree.handleOf q := by
              simp only [TNode.forkDir, eq_true hqL, ↓reduceIte]
            rw [this] at hqb
            exact hnl (hqb ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem hl))
          · have hqR := visible_in_child subset_union_right hr hqV
            have hnlq : q ∉ vertexFinset st1.tree.pts := fun m => Finset.disjoint_left.mp hdisVert12 m hqR
            have : (TNode.forkDir st1.tree st2.tree).base q = st2.tree.handleOf q := by
              simp only [TNode.forkDir, eq_false hnlq, ↓reduceIte]
            rw [this] at hqb
            exact hnr (hqb ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem hr))
        rw [hf.2.2.2.2.2.2.2.2.2 hnotU, htopCNone e.1 hnl hnr]
        have ht12 : top12 e.1 = none := by
          simp only [top12, eq_false hnl, ↓reduceIte]
          exact treeRep_topIn_none_of_notMem st2.hTreeRep hnr
        change optPtr (top12 e.1) = optPtr none
        rw [ht12]
    · exact hf.2.2.2.2.2.2.2.2.1
  -- Phase 2b: allocate empty leaf `TNode.leaf []` into `tS1`
  obtain ⟨s3, xNode, xh, qX, hs3Heap0, hdisXF, htrX, hs3S1, hs3S0, hs3S2, hs3SNil, hs3TNil⟩ :=
    joinAllocEmptyLeaf_runs M hs2Heap hs2SNil
  have hdisThCX : thC.Disjoint xh := fun k a b =>
    hdisXF k b (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl a))))
  have hdisXB : xh.Disjoint baseRowsC := fun k a b =>
    hdisXF k a (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))
  have hdisXRF : xh.Disjoint (rootH ∪ frame) := fun k a b =>
    hdisXF k a (Finmap.mem_union.mpr (.inr b))
  have hs3Heap : s3.heap = thC ∪ xh ∪ baseRowsC ∪ (rootH ∪ frame) := by
    rw [hs3Heap0]; apply Finmap.ext_lookup; intro k
    by_cases hX : k ∈ xh
    · have hnC : k ∉ thC := fun m => hdisThCX k m hX
      simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hX, hnC]
    · by_cases hC : k ∈ thC
      · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hX, hC]
      · by_cases hB : k ∈ baseRowsC
        · simp [Finmap.lookup_union_left, Finmap.lookup_union_right, hX, hC, hB]
        · have h1 : k ∉ thC ∪ baseRowsC := fun m => (Finmap.mem_union.mp m).elim hC hB
          have h2 : k ∉ thC ∪ xh := fun m => (Finmap.mem_union.mp m).elim hC hX
          have h3 : k ∉ thC ∪ xh ∪ baseRowsC := fun m => (Finmap.mem_union.mp m).elim h2 hB
          rw [Finmap.lookup_union_right hX, Finmap.lookup_union_right h1, Finmap.lookup_union_right h3]
  -- Phase 2c: build proper fork `u0 = .fork c0 (.leaf [])`
  have hvX : (TNode.leaf (M := M) []).Valid M := by
    have hUempty : UpperChain (∅ : Finset Point) = [] := by
      simpa [TNode.pts_leaf] using upperChain_empty_leaf M
    exact ⟨by simp [hUempty], List.nodup_nil⟩
  have hdisACX : Disjoint c0.addrs (TNode.leaf (M := M) []).addrs := by simp [TNode.addrs, TNode.elems]
  have hdisVCX : Disjoint (vertexFinset c0.pts) (vertexFinset (TNode.leaf (M := M) []).pts) := by
    simp [TNode.pts_leaf, vertexFinset, upperVertices]
  have hsbX : SubBase live (TNode.leaf (M := M) []) (fun _ => none) (fun _ => none) (fun _ => none) baseRowsC :=
    fun _ he => by simp [TNode.elems] at he
  obtain ⟨s4, uNode, dirU, phiU, wU, locU, ownU, thU0, baseRowsU0, topU0, headU0,
      qU, hwU, hs4Heap, hdisThUB, hdisThURF, hdisBURF, hvu0, htrU0, hsbU0, hbUKeys, hkeepU, htopUNone,
      hs4S0, hs4S2, hs4SNil, _⟩ :=
    joinMakeFork_runs M true hvc0 hvX hdisACX hdisVCX htrC htrX hsbC hsbX
      hdisThCX hdisThCB hdisThCRF hdisXB hdisXRF hdisBCRF
      hs3Heap (hs3S0.trans hs2S0) hs3S1 hs3SNil (hs3TNil.trans hs2TNil)
  let u0 : TNode M := .fork c0 (.leaf []) dirU locU phiU ownU
  let leafU0 := fun b => if b ∈ c0.addrs then leafC b else none
  have hleafU0Eq : ∀ b, leafU0 b = leafC b := fun b => by
    dsimp only [leafU0]; split_ifs with h
    · rfl
    · have hnl : b ∉ st1.tree.addrs := fun m => h (by simp [c0, TNode.addrs_fork, m])
      have hnr : b ∉ st2.tree.addrs := fun m => h (by simp [c0, TNode.addrs_fork, m])
      simp [leafC, hnl, treeRep_leafMap_none_of_notMem st2.hTreeRep hnr]
  have hBTU0 : BaseTable d live (fun _ => false) (fun _ => none) leafU0 topU0 (st1.bs ++ st2.bs) baseRowsU0 := by
    refine ⟨hBTC.1, hbUKeys.trans hBTC.2.1, fun e he => ?_⟩
    have hlkC := hBTC.2.2 e he
    have hInU : e.1 ∈ baseRowsU0 := Finmap.mem_keys.mp (hbUKeys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlkC))
    obtain ⟨rowU, lkU⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hInU)
    have hf := hkeepU e.1 _ rowU hlkC lkU
    rw [lkU]; congr 1
    apply baseRow_eq_of_fields'
    · exact hf.1
    · exact hf.2.1
    · exact hf.2.2.1
    · exact hf.2.2.2.1
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.1
    · rw [hleafU0Eq]; exact hf.2.2.2.2.2.2.1
    · rw [hleafU0Eq]; exact hf.2.2.2.2.2.2.2.1
    · by_cases hm : e.1 ∈ u0.addrs
      · obtain ⟨e', he', hfst⟩ := mem_image.mp hm
        have heBs : e' ∈ st1.bs ++ st2.bs := by
          have heC : e' ∈ c0.elems := by simpa [u0, TNode.elems] using he'
          rcases Finset.mem_union.mp heC with h1 | h2
          · exact List.mem_append_left _ (st1.hTreeSubBs e' h1)
          · exact List.mem_append_right _ (st2.hTreeSubBs e' h2)
        have heEq : e' = e := nodup_fst_eq hBTC.1 heBs he hfst
        subst heEq
        obtain ⟨r', l', _, _, _, _, _, r8'⟩ := hsbU0 e' he'
        obtain rfl := Option.some.inj (lkU.symm.trans l'); exact r8' rfl
      · have hnc : e.1 ∉ c0.addrs := fun m => by
          rcases Finset.mem_image.mp m with ⟨x, hx, hEq⟩
          exact hm (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, hEq⟩)
        have hnx : e.1 ∉ (TNode.leaf (M := M) []).addrs := by simp [TNode.addrs, TNode.elems]
        have hnotU : e.1 ∉ (UpperChain (c0.pts ∪ (TNode.leaf (M := M) []).pts)).map (TNode.forkDir c0 (.leaf [])).base := by
          intro hmap
          obtain ⟨q, hqU, hqb⟩ := List.mem_map.mp hmap
          have hqV : q ∈ vertexFinset c0.pts := by simpa [TNode.pts_leaf] using mem_vertexFinset.mpr (mem_upperChain.mp hqU)
          have : (TNode.forkDir c0 (.leaf [])).base q = c0.handleOf q := by
            simp only [TNode.forkDir, eq_true hqV, ↓reduceIte]
          rw [this] at hqb
          exact hnc (hqb ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqV))))
        rw [hf.2.2.2.2.2.2.2.2.2 hnotU, htopUNone e.1 hnc hnx,
          treeRep_topIn_none_of_notMem htrC hnc]
        rfl
    · exact hf.2.2.2.2.2.2.2.2.1
  -- Invariants for `u0`: `Fits`, `TreeClean`, `LiveInj`, `RootLive`, `livePts`, `hTreeSubBs`
  have hrl1Live : st1.tree.RootLive live := fun q hq => by
    have h1 := st1.hRootLive q hq
    simp only [TNode.liveAt] at h1 ⊢
    rwa [hl1Eq _ (mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hq))))]
  have hrl2Live : st2.tree.RootLive live := fun q hq => by
    have h2 := st2.hRootLive q hq
    simp only [TNode.liveAt] at h2 ⊢
    rwa [hl2Eq _ (mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hq))))]
  have hrlC0 : c0.RootLive live := fork_rootLive hvc0 hrl1Live hrl2Live
  have hrlX0 : (TNode.leaf (M := M) []).RootLive live := fun q hq => by
    have := upperVertices_subset _ (mem_vertexFinset.mp hq); simp [TNode.pts_leaf] at this
  have hrlU0 : u0.RootLive live := fork_rootLive hvu0 hrlC0 hrlX0
  have hlp1 : st1.tree.livePts live = S1 := by
    rw [test_livePts live st1.live st1.tree (fun e he => hl1Eq e.1 (mem_image_of_mem Prod.fst he))]; exact st1.hLivePts
  have hlp2 : st2.tree.livePts live = S2 := by
    rw [test_livePts live st2.live st2.tree (fun e he => hl2Eq e.1 (mem_image_of_mem Prod.fst he))]; exact st2.hLivePts
  have hlpC : c0.livePts live = S1 ∪ S2 := by
    simp only [c0, TNode.livePts, TNode.liveElems, TNode.elems, Finset.filter_union, Finset.image_union]
    exact congrArg₂ (· ∪ ·) hlp1 hlp2
  have hlpU0 : u0.livePts live = S1 ∪ S2 := by
    simp only [u0, TNode.livePts, TNode.liveElems, TNode.elems, Finset.filter_union, Finset.image_union]
    simpa [TNode.livePts, TNode.liveElems, TNode.elems] using hlpC
  have hcleanC0 : TreeClean live c0 := by
    refine ⟨test_treeClean st1.live live st1.tree (fun b hb => (hl1Eq b hb).symm) st1.hClean,
      test_treeClean st2.live live st2.tree (fun b hb => (hl2Eq b hb).symm) st2.hClean, ?_, ?_⟩
    · rw [hlp2]; exact Finset.disjoint_left.mpr fun q q1 q2 => by
        have hqL : q ∈ S1 := by
          have hrl := st1.hRootLive q q1
          exact st1.hLivePts ▸ Finset.mem_image.mpr ⟨(st1.tree.handleOf q, q),
            mem_filter.mpr ⟨TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp q1)), hrl⟩, rfl⟩
        exact Finset.disjoint_left.mp hdisS hqL q2
    · rw [hlp1]; exact Finset.disjoint_left.mpr fun q q2 q1 => by
        have hqR : q ∈ S2 := by
          have := st2.hRootLive q q2
          exact st2.hLivePts ▸ Finset.mem_image.mpr ⟨(st2.tree.handleOf q, q),
            mem_filter.mpr ⟨TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp q2)), this⟩, rfl⟩
        exact Finset.disjoint_left.mp hdisS q1 hqR
  have hcleanU0 : TreeClean live u0 :=
    ⟨hcleanC0, trivial, by simp [TNode.livePts, TNode.liveElems, TNode.elems],
      by simp [TNode.pts_leaf, vertexFinset, upperVertices]⟩
  have hlinjU0 : LiveInj live u0 := by
    intro e1 he1 e2 he2 hpt
    simp only [TNode.liveElems, mem_filter] at he1 he2
    have h1 : e1 ∈ c0.elems := by simpa [u0, TNode.elems] using he1.1
    have h2 : e2 ∈ c0.elems := by simpa [u0, TNode.elems] using he2.1
    rcases Finset.mem_union.mp h1 with h1L | h1R <;> rcases Finset.mem_union.mp h2 with h2L | h2R
    · have hl1' : st1.live e1.1 = true := (hl1Eq _ (mem_image_of_mem Prod.fst h1L)).symm.trans he1.2
      have hl2' : st1.live e2.1 = true := (hl1Eq _ (mem_image_of_mem Prod.fst h2L)).symm.trans he2.2
      exact st1.hLiveInjPt e1 (mem_filter.mpr ⟨h1L, hl1'⟩) e2 (mem_filter.mpr ⟨h2L, hl2'⟩) hpt
    · exfalso
      have hl1' : st1.live e1.1 = true := (hl1Eq _ (mem_image_of_mem Prod.fst h1L)).symm.trans he1.2
      have hl2' : st2.live e2.1 = true := (hl2Eq _ (mem_image_of_mem Prod.fst h2R)).symm.trans he2.2
      have m1 : e1.2 ∈ S1 := st1.hLivePts ▸ mem_image_of_mem Prod.snd (mem_filter.mpr ⟨h1L, hl1'⟩)
      have m2 : e2.2 ∈ S2 := st2.hLivePts ▸ mem_image_of_mem Prod.snd (mem_filter.mpr ⟨h2R, hl2'⟩)
      exact Finset.disjoint_left.mp hdisS m1 (hpt ▸ m2)
    · exfalso
      have hl1' : st2.live e1.1 = true := (hl2Eq _ (mem_image_of_mem Prod.fst h1R)).symm.trans he1.2
      have hl2' : st1.live e2.1 = true := (hl1Eq _ (mem_image_of_mem Prod.fst h2L)).symm.trans he2.2
      have m1 : e1.2 ∈ S2 := st2.hLivePts ▸ mem_image_of_mem Prod.snd (mem_filter.mpr ⟨h1R, hl1'⟩)
      have m2 : e2.2 ∈ S1 := st1.hLivePts ▸ mem_image_of_mem Prod.snd (mem_filter.mpr ⟨h2L, hl2'⟩)
      exact Finset.disjoint_left.mp hdisS m2 (hpt.symm ▸ m1)
    · have hl1' : st2.live e1.1 = true := (hl2Eq _ (mem_image_of_mem Prod.fst h1R)).symm.trans he1.2
      have hl2' : st2.live e2.1 = true := (hl2Eq _ (mem_image_of_mem Prod.fst h2R)).symm.trans he2.2
      exact st2.hLiveInjPt e1 (mem_filter.mpr ⟨h1R, hl1'⟩) e2 (mem_filter.mpr ⟨h2R, hl2'⟩) hpt
  have hfitsU0 : TNode.Fits (.branch true (.branch false st1.form st2.form) .leaf) false u0 :=
    ⟨⟨st1.hFits, st2.hFits, fun h => by cases h⟩, trivial,
      fun _ => ⟨rfl, rfl, by simp [TNode.pts_leaf], fun h => by cases h⟩⟩
  have hTreeSubBsU0 : ∀ e ∈ u0.elems, e ∈ st1.bs ++ st2.bs := fun e he => by
    have heC : e ∈ c0.elems := by simpa [u0, TNode.elems] using he
    rcases Finset.mem_union.mp heC with h1 | h2
    · exact List.mem_append_left _ (st1.hTreeSubBs e h1)
    · exact List.mem_append_right _ (st2.hTreeSubBs e h2)
  -- Peak bounds across all 5 phases!
  have hs1Sz : s1.size ≤ s.size := by
    obtain ⟨_, _, tr⟩ := qPrep; exact trace_end_card_le tr
  have hs2Peak : s1.size + (M.C + 2) * (1 + (UpperChain st1.tree.pts).length + (UpperChain st2.tree.pts).length) + 5 ≤ P_cap := by
    have h1 := Nat.mul_le_mul_left (M.C + 2) (show 1 + (UpperChain st1.tree.pts).length + (UpperChain st2.tree.pts).length ≤ 1 + w1 + w2 by omega)
    have h2 : 2 * jdConst M + (M.C + 2) + 5 ≤ joinConst M := by unfold jdConst joinConst unitWeight; omega
    have h3 := Nat.mul_le_mul_right (1 + w1 + w2) h2
    have h4 : (2 * jdConst M + (M.C + 2) + 5) * (1 + w1 + w2) =
        jdConst M * (1 + w1 + w2) + jdConst M * (1 + w1 + w2) + (M.C + 2) * (1 + w1 + w2) + 5 * (1 + w1 + w2) := by ring
    have h5 : jdConst M * (1 + w1) ≤ jdConst M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    have h6 : jdConst M * (1 + w2) ≤ jdConst M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hs2Sz : s2.size ≤ P_cap := by
    obtain ⟨_, _, tr⟩ := qC; exact (trace_end_card_le tr).trans hs2Peak
  have hs3Cap : s2.size + 1 ≤ P_cap := by
    -- Re-bound `s2.size` cleanly via `thC` + `baseRowsC` + `rootH` + `frame`
    have hthCC : thC.keys.card ≤ 4 * pkC0 M * (w1 + w2) + 7 * pkC1 M * (w1 + w2) + (M.C + 1) * (1 + w1 + w2) := by
      rw [htrC.card_eq]
      have h1 := ord_card_bound st1.hGen st2.hGen hvc0 st1.hFits st2.hFits
      have h2 := Nat.mul_le_mul_left (7 * pkC1 M) (show st1.tree.elems.card + st2.tree.elems.card ≤ w1 + w2 by omega)
      have h3 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset st1.tree.pts).card + (vertexFinset st2.tree.pts).card ≤ 1 + w1 + w2 by
        have := vertexFinset_card_le_elems st1.tree; have := vertexFinset_card_le_elems st2.tree; omega)
      omega
    have hbC : baseRowsC.keys.card = w1 + w2 := by
      rw [hbCKeys, hb12Keys, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k a b =>
        hdisB1B2 k (Finmap.mem_keys.mp a) (Finmap.mem_keys.mp b)),
        st1.hBaseTable.card_eq, st2.hBaseTable.card_eq, st1.hBsLen, st2.hBsLen]
    have hrfC : (rootH ∪ frame).keys.card = 1 + frame.keys.card := by
      rw [rows_union_card hdisRootF]; simp [keys_insert_eq]
    have hs2Eq : s2.size = thC.keys.card + baseRowsC.keys.card + (rootH ∪ frame).keys.card := by
      change s2.heap.keys.card = _
      rw [hs2Heap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisThCRF, hdisBCRF⟩), rows_union_card hdisThCB]
    have hcoef : 4 * pkC0 M + 7 * pkC1 M + (M.C + 1) + 10 ≤ joinConst M := by
      unfold pkC0 pkC1 joinConst unitWeight; omega
    have hm1 := Nat.mul_le_mul_right (1 + w1 + w2) hcoef
    have hm2 : (4 * pkC0 M + 7 * pkC1 M + (M.C + 1) + 10) * (1 + w1 + w2) =
        4 * pkC0 M * (1 + w1 + w2) + 7 * pkC1 M * (1 + w1 + w2) + (M.C + 1) * (1 + w1 + w2) + 10 * (1 + w1 + w2) := by ring
    have hm3 : 4 * pkC0 M * (w1 + w2) ≤ 4 * pkC0 M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    have hm4 : 7 * pkC1 M * (w1 + w2) ≤ 7 * pkC1 M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hs3Sz : s3.size ≤ s2.size + 1 := by
    obtain ⟨_, _, tr⟩ := qX; exact trace_end_card_le tr
  have hvCLe : (UpperChain c0.pts).length ≤ w1 + w2 := by
    dsimp only [c0]; rw [TNode.pts_fork]
    have := upperChain_union_len_le (A := st1.tree.pts) (B := st2.tree.pts); omega
  have hvX0 : (UpperChain (TNode.leaf (M := M) []).pts).length = 0 := by
    rw [upperChain_empty_leaf]; rfl
  have hs4Peak : s3.size + (M.C + 2) * (1 + (UpperChain c0.pts).length + (UpperChain (TNode.leaf (M := M) []).pts).length) + 5 ≤ P_cap := by
    have hthCC : thC.keys.card ≤ 4 * pkC0 M * (w1 + w2) + 7 * pkC1 M * (w1 + w2) + (M.C + 1) * (1 + w1 + w2) := by
      rw [htrC.card_eq]
      have h1 := ord_card_bound st1.hGen st2.hGen hvc0 st1.hFits st2.hFits
      have h2 := Nat.mul_le_mul_left (7 * pkC1 M) (show st1.tree.elems.card + st2.tree.elems.card ≤ w1 + w2 by omega)
      have h3 := Nat.mul_le_mul_left (M.C + 1) (show 1 + (vertexFinset st1.tree.pts).card + (vertexFinset st2.tree.pts).card ≤ 1 + w1 + w2 by
        have := vertexFinset_card_le_elems st1.tree; have := vertexFinset_card_le_elems st2.tree; omega)
      omega
    have hbC : baseRowsC.keys.card = w1 + w2 := by
      rw [hbCKeys, hb12Keys, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k a b =>
        hdisB1B2 k (Finmap.mem_keys.mp a) (Finmap.mem_keys.mp b)),
        st1.hBaseTable.card_eq, st2.hBaseTable.card_eq, st1.hBsLen, st2.hBsLen]
    have hrfC : (rootH ∪ frame).keys.card = 1 + frame.keys.card := by
      rw [rows_union_card hdisRootF]; simp [keys_insert_eq]
    have hs2Eq : s2.size = thC.keys.card + baseRowsC.keys.card + (rootH ∪ frame).keys.card := by
      change s2.heap.keys.card = _
      rw [hs2Heap, rows_union_card (rows_disjoint_union_left.mpr ⟨hdisThCRF, hdisBCRF⟩), rows_union_card hdisThCB]
    have hmC2 := Nat.mul_le_mul_left (M.C + 2) (show 1 + (UpperChain c0.pts).length + (UpperChain (TNode.leaf (M := M) []).pts).length ≤ 1 + w1 + w2 by omega)
    have hcoef : 4 * pkC0 M + 7 * pkC1 M + (M.C + 1) + (M.C + 2) + 10 ≤ joinConst M := by
      unfold pkC0 pkC1 joinConst unitWeight; omega
    have hm1 := Nat.mul_le_mul_right (1 + w1 + w2) hcoef
    have hm2 : (4 * pkC0 M + 7 * pkC1 M + (M.C + 1) + (M.C + 2) + 10) * (1 + w1 + w2) =
        4 * pkC0 M * (1 + w1 + w2) + 7 * pkC1 M * (1 + w1 + w2) + (M.C + 1) * (1 + w1 + w2) +
          (M.C + 2) * (1 + w1 + w2) + 10 * (1 + w1 + w2) := by ring
    have hm3 : 4 * pkC0 M * (w1 + w2) ≤ 4 * pkC0 M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    have hm4 : 7 * pkC1 M * (w1 + w2) ≤ 7 * pkC1 M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hs4Sz : s4.size ≤ P_cap := by
    obtain ⟨_, _, tr⟩ := qU; exact (trace_end_card_le tr).trans hs4Peak
  have hbU0Card : baseRowsU0.keys.card = w1 + w2 := by
    rw [hbUKeys, hbCKeys, hb12Keys, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k a b =>
      hdisB1B2 k (Finmap.mem_keys.mp a) (Finmap.mem_keys.mp b)),
      st1.hBaseTable.card_eq, st2.hBaseTable.card_eq, st1.hBsLen, st2.hBsLen]
  have hCapJoin : pkK M * (w1 + w2) + pkL M * (st1.tree.elems.card + st2.tree.elems.card) +
      baseRowsU0.keys.card + (1 + frame.keys.card) ≤ P_cap ∧
      11 * (M.C + 1) * (w1 + w2) + baseRowsU0.keys.card + 1 + frame.keys.card + (w1 + w2) ≤ P_cap := by
    have hpkKL : pkK M + pkL M ≤ 47 * M.C + 152 := by unfold pkK pkL pkAlpha pkBeta pkC0 pkC1 pkC3; omega
    have hcoef1 : 47 * M.C + 160 ≤ joinConst M := by unfold joinConst unitWeight; omega
    have hcoef2 : 11 * (M.C + 1) + 10 ≤ joinConst M := by unfold joinConst unitWeight; omega
    have hmL := Nat.mul_le_mul_left (pkL M) (show st1.tree.elems.card + st2.tree.elems.card ≤ w1 + w2 by omega)
    have hmKL1 : pkK M * (w1 + w2) + pkL M * (w1 + w2) = (pkK M + pkL M) * (w1 + w2) := by ring
    have hmKL2 := Nat.mul_le_mul_right (w1 + w2) hpkKL
    have hmJ1 := Nat.mul_le_mul_right (1 + w1 + w2) hcoef1
    have hmJ1e : (47 * M.C + 160) * (1 + w1 + w2) = (47 * M.C + 152) * (1 + w1 + w2) + 8 * (1 + w1 + w2) := by ring
    have hmJ1w : (47 * M.C + 152) * (w1 + w2) ≤ (47 * M.C + 152) * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    have hmJ2 := Nat.mul_le_mul_right (1 + w1 + w2) hcoef2
    have hmJ2e : (11 * (M.C + 1) + 10) * (1 + w1 + w2) = 11 * (M.C + 1) * (1 + w1 + w2) + 10 * (1 + w1 + w2) := by ring
    have hmJ2w : 11 * (M.C + 1) * (w1 + w2) ≤ 11 * (M.C + 1) * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    exact ⟨by omega, by omega⟩
  -- Phase 3: `joinCheckAndFinish_runs`
  obtain ⟨t, u', th', rcRows, baseRows4, topU', leafU', headU', rcHead, rcCells', wCF,
      qCF, hwCF, htHeap, hdisOwnF, hdisThB4, hdisThRc, hdisB4Rc, hnewNotOwn,
      hvu', hfits', hclean', hrlU', hlpU', hsubU', hlivePres', htrU',
      hrcMatch', hrcDll', hBT4, htR9⟩ :=
    joinCheckAndFinish_runs M (S := S1 ∪ S2) (P_cap := P_cap) st1.hGen st2.hGen
      hvu0 hfitsU0 hcleanU0 hlinjU0 hrlU0 hlpU0 hTreeSubBsU0 htrU0 hsbU0 hBTU0
      hdisThUB hdisThURF hdisBURF hdisRootF hCapJoin (by omega)
      hs4Heap hs4S0 (hs4S2.trans (hs3S2.trans (hs2S2.trans hs1S2))) hs4SNil hs4Sz
  -- Reconstruct `BlockRep M d newRoot handle' (S1 ∪ S2) (S1 ∪ S2) (w1 + w2) (treePhi M live u') owned'`!
  let owned' := (rcRows ∪ baseRows4 ∪ th').insert newRoot (headerRow rcHead uNode st1.blHead st2.blTail)
  have hliveElemsU' : u'.liveElems live = st1.tree.liveElems st1.live ∪ st2.tree.liveElems st2.live := by
    ext e; simp only [TNode.liveElems, mem_union, mem_filter]
    constructor
    · rintro ⟨he, hl⟩
      have heC : e ∈ c0.elems := by
        have h := hsubU' he
        simp only [TNode.elems, List.toFinset_nil, Finset.union_empty] at h
        exact h
      rcases Finset.mem_union.mp heC with h1 | h2
      · exact .inl ⟨h1, (hl1Eq _ (mem_image_of_mem Prod.fst h1)).symm.trans hl⟩
      · exact .inr ⟨h2, (hl2Eq _ (mem_image_of_mem Prod.fst h2)).symm.trans hl⟩
    · rintro (⟨h1, hl⟩ | ⟨h2, hl⟩)
      · have he0 : e ∈ u0.elems := by simp [u0, c0, TNode.elems, h1]
        have hlv : live e.1 = true := (hl1Eq _ (mem_image_of_mem Prod.fst h1)).trans hl
        exact ⟨hlivePres' e he0 hlv, hlv⟩
      · have he0 : e ∈ u0.elems := by simp [u0, c0, TNode.elems, h2]
        have hlv : live e.1 = true := (hl2Eq _ (mem_image_of_mem Prod.fst h2)).trans hl
        exact ⟨hlivePres' e he0 hlv, hlv⟩
  have hBsLiveMatch' : ∀ e ∈ st1.bs ++ st2.bs, live e.1 = true ↔ e ∈ u'.liveElems live := by
    intro e he
    rw [hliveElemsU', mem_union]
    rcases List.mem_append.mp he with h1 | h2
    · have hIn1 : e.1 ∈ st1.baseRows := Finmap.mem_keys.mp (st1.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem h1))
      have hnot2 : e ∉ st2.tree.liveElems st2.live := fun m =>
        hdisB1B2 e.1 hIn1 (hsubAddr2 e.1 (mem_image_of_mem Prod.fst (mem_filter.mp m).1))
      simp only [live, eq_true hIn1, ↓reduceIte, hnot2, or_false]
      exact st1.hBsLiveMatch e h1
    · have hIn2 : e.1 ∈ st2.baseRows := Finmap.mem_keys.mp (st2.hBaseTable.2.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem h2))
      have hnot1 : e.1 ∉ st1.baseRows := fun m => hdisB1B2 e.1 m hIn2
      have hnot1E : e ∉ st1.tree.liveElems st1.live := fun m =>
        hnot1 (hsubAddr1 e.1 (mem_image_of_mem Prod.fst (mem_filter.mp m).1))
      simp only [live, eq_false hnot1, ↓reduceIte, hnot1E, false_or]
      exact st2.hBsLiveMatch e h2
  have hHandleSpec' : ∀ q ∈ S1 ∪ S2, (handle' q, q) ∈ u'.liveElems live := by
    intro q hq
    rw [hliveElemsU', mem_union]
    rcases Finset.mem_union.mp hq with h1 | h2
    · simp only [handle', eq_true h1, ↓reduceIte]; exact .inl (st1.hHandleSpec q h1)
    · have hnot1 : q ∉ S1 := fun m => Finset.disjoint_left.mp hdisS m h2
      simp only [handle', eq_false hnot1, ↓reduceIte]; exact .inr (st2.hHandleSpec q h2)
  have hLiveInjPt' : LiveInj live u' := fun e1 h1 e2 h2 hp =>
    hlinjU0 e1 (mem_filter.mpr ⟨hsubU' (mem_filter.mp h1).1, (mem_filter.mp h1).2⟩)
      e2 (mem_filter.mpr ⟨hsubU' (mem_filter.mp h2).1, (mem_filter.mp h2).2⟩) hp
  have hSsubH : S1 ∪ S2 ⊆ H1 ∪ H2 := Finset.union_subset_union
    (st1.hH ▸ Finset.Subset.rfl) (st2.hH ▸ Finset.Subset.rfl)
  have hBaseDisj' : ∀ q ∈ S1 ∪ S2, d.base q ∉ owned'.keys := fun q hq m => by
    obtain ⟨_, lk, _⟩ := hdir.1 q (hSsubH hq)
    exact hdisOwnF (d.base q) (Finmap.mem_keys.mp m) (Finmap.mem_of_lookup_eq_some lk)
  have hBaseInj' : Set.InjOn d.base (↑(S1 ∪ S2) : Set Point) :=
    hdir.2.mono (Finset.coe_subset.mpr hSsubH)
  have hBsNe' : st1.bs ++ st2.bs ≠ [] := List.append_ne_nil_of_left_ne_nil st1.hBsNe _
  have hst' : BlockRep M d newRoot handle' (S1 ∪ S2) (S1 ∪ S2) (w1 + w2) (treePhi M live u') owned' := ⟨{
    form := st1.form.join st2.form, tree := u', live := live, treeRoot := uNode,
    headOpt := headU', topIn := topU', leafMap := leafU', treeHeap := th',
    bs := st1.bs ++ st2.bs, blHead := st1.blHead, blTail := st2.blTail, baseRows := baseRows4,
    rcHead := rcHead, rcCells := rcCells', rcRows := rcRows,
    hH := rfl, hGen := Generated.join st1.hGen st2.hGen,
    hValid := hvu', hClean := hclean', hFits := hfits',
    hRootLive := hrlU', hLivePts := hlpU',
    hBsLen := by rw [List.length_append, st1.hBsLen, st2.hBsLen],
    hBsNe := hBsNe',
    hBlHead := by rw [List.head_append_of_ne_nil st1.hBsNe]; exact st1.hBlHead,
    hBlTail := by rw [List.getLast_append_of_ne_nil _ st2.hBsNe]; exact st2.hBlTail,
    hTreeSubBs := fun e he => hTreeSubBsU0 e (hsubU' he),
    hBsLiveMatch := hBsLiveMatch',
    hHandleSpec := hHandleSpec',
    hLiveInjPt := hLiveInjPt',
    hBaseDisj := hBaseDisj',
    hBaseInj := hBaseInj',
    hTreeRep := htrU',
    hRcMatch := hrcMatch',
    hRcDll := hrcDll',
    hBaseTable := hBT4,
    hDisTB := hdisThB4, hDisTR := hdisThRc, hDisBR := hdisB4Rc,
    hRootNotIn := hnewNotOwn, hOwnedEq := rfl, hPhi := rfl
  }⟩
  -- Compose all 5 phases & prove total work + phi' bound!
  have hRun :=
    seqList_cons_le (sNil M) (qPrep.mono le_rfl hsSzP)
    (seqList_cons_le (sNil M) (qC.mono le_rfl hs2Peak)
    (seqList_cons_le (sNil M) (qX.mono le_rfl hs3Cap)
    (seqList_pair_le (sNil M) (qU.mono le_rfl hs4Peak) qCF)))
  have hPhiU0 := join_phi_bound st1.hPhi st2.hPhi hl1Eq hl2Eq htree1Le htree2Le hvc0 hvu0 hrl1Live hrl2Live
  have hWorkBound : (wPrep + 1 + (wC + 1 + (9 + 1 + (wU + 1 + wCF)))) + treePhi M live u' ≤
      phi1 + phi2 + joinConst M * (1 + w1 + w2) := by
    have hvC : (UpperChain (st1.tree.pts ∪ st2.tree.pts)).length ≤ w1 + w2 := by
      have := upperChain_union_len_le (A := st1.tree.pts) (B := st2.tree.pts); omega
    have hvU : (UpperChain (c0.pts ∪ (TNode.leaf (M := M) []).pts)).length ≤ w1 + w2 := by
      have := upperChain_union_len_le (A := c0.pts) (B := (TNode.leaf (M := M) []).pts); omega
    have hmC1 := Nat.mul_le_mul_left M.C (show 1 + (UpperChain st1.tree.pts).length + (UpperChain st2.tree.pts).length ≤ 1 + w1 + w2 by omega)
    have hmC2 := Nat.mul_le_mul_left M.C (show 1 + (UpperChain c0.pts).length + (UpperChain (TNode.leaf (M := M) []).pts).length ≤ 1 + w1 + w2 by omega)
    have hcoef : 64 * unitWeight M + 2 * M.C + 500 ≤ joinConst M := by unfold joinConst unitWeight; omega
    have hmJ := Nat.mul_le_mul_right (1 + w1 + w2) hcoef
    have hmJe : (64 * unitWeight M + 2 * M.C + 500) * (1 + w1 + w2) =
        64 * unitWeight M * (1 + w1 + w2) + M.C * (1 + w1 + w2) + M.C * (1 + w1 + w2) + 500 * (1 + w1 + w2) := by ring
    have hmU : 64 * unitWeight M * (w1 + w2) ≤ 64 * unitWeight M * (1 + w1 + w2) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [c0, u0] at hvC hvU hwU hwCF hPhiU0 hmC2 ⊢
    omega
  exact ⟨t, owned', newRoot, treePhi M live u', _, hRun, htHeap, hdisOwnF, htR9, hst', hWorkBound⟩

end DCH.Unified.JoinDelete
