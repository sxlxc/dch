module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Detach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

/-- Specialization of the bottom deletion proof to a retained maximum item.
The detached record is transferred into the frame before any underflow repair. -/
theorem detach_leaf_exec {H : ℕ} {tree : NTree H} {ctx : NPath 0 H} {leaf : NTree 0}
    {preI sufI lIts rIts : List Item} {tgt : Item} {owned frame : Rows} {s : Store24}
    (hplug : ctx.plug leaf = tree) (hleaf : leaf.items = lIts ++ [tgt] ++ rIts)
    (hinOrder : tree.inOrder = preI ++ [tgt] ++ sufI)
    (hndTree : tree.allAddrs.Nodup)
    (hsorted : List.Pairwise (· < ·) ((preI ++ [tgt] ++ sufI).map Item.key))
    (hkeys : owned.keys = tree.allAddrs.toFinset)
    (hnodes : tree.NodesStored owned tree.rootAddr)
    (hdllI : DLLAt owned ((preI ++ [tgt] ++ sufI).map Item.addr))
    (hdllN : ∀ d ≤ H, DLLAt owned (tree.levelAt d))
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr tree.rootAddr) (hregItem : s.reg rItem = .ptr tgt.addr)
    (hsuf0 : sufI = []) :
    ∃ u c, detachStep.exec s = some u ∧ c.Disjoint frame ∧
      c.keys = {tgt.addr} ∧ ItemStored c leaf.addr tgt ∧
      BottomDeletePost ctx leaf (preI ++ sufI) u (c ∪ frame) := by
  cases s with | mk reg hp =>
  dsimp only at hheap hregRoot hregItem; subst hp
  have hnodesP : (ctx.plug leaf).NodesStored owned (ctx.rootOf leaf.rootAddr) := by
    have hr := ctx.plug_rootAddr leaf; rw [← hr, hplug]; exact hnodes
  obtain ⟨hctxSt, ⟨⟨rL, hlL, hpL, hc0L, hc1L, hc2L, hc3L, hi0L, hi1L, hi2L⟩, hleafIts⟩⟩ :=
    (NPath.NodesStored_plug owned ctx leaf).mp hnodesP
  obtain ⟨rT, hlT, hpT, _⟩ := hleafIts tgt (by rw [hleaf]; simp)
  have htreeIn : (ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder) = preI ++ [tgt] ++ sufI := by
    rw [← hinOrder, ← hplug, ctx.plug_inOrder leaf]; simp [NTree.inOrder, hleaf, List.append_assoc]
  have hndIn : ((ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder)).Nodup := by
    have h2 := List.Nodup.of_map Item.addr (List.nodup_append.mp hndTree).1
    rw [hinOrder, ← htreeIn] at h2; exact h2
  obtain ⟨hpreEq, hsufEq⟩ := nodup_append_mid_inj hndIn htreeIn
  have hitems' : ctx.leftInOrder ++ (lIts ++ rIts) ++ ctx.rightInOrder = preI ++ sufI := by
    rw [← hpreEq, ← hsufEq]; simp [List.append_assoc]
  have hsorted' : List.Pairwise (· < ·) ((preI ++ sufI).map Item.key) := by
    rw [List.map_append]; exact pairwise_delete_mid (by simpa [List.map_append] using hsorted)
  have hpermAll : tree.allAddrs.Perm ((ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) ++ [tgt.addr]) := by
    rw [← hplug]
    refine (ctx.ctxAddrs_plug_perm leaf).trans ?_
    have hlP := NTree.allAddrs_leaf_perm leaf
    rw [List.perm_iff_count]; intro x
    have hlx := List.perm_iff_count.mp hlP x
    rw [hleaf] at hlx
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at hlx ⊢; omega
  have hndSplit : ((ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) ++ [tgt.addr]).Nodup :=
    (hpermAll.nodup_iff).mp hndTree
  have hndRem : (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr).Nodup :=
    (List.nodup_append.mp hndSplit).1
  have htgtNotRem : tgt.addr ∉ (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) :=
    fun hm => nodup_ne_of_mem_lr hndSplit hm (by simp) rfl
  let reg1 := Function.update reg rNull .nil
  let reg2 := Function.update reg1 reg5 (.ptr leaf.addr)
  let reg3 := Function.update reg2 reg19 .nil
  have hst1 : (Step.clear rNull).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    simp [Step.exec, Store.put, reg1]
  have hst2 : (Step.read rItem parentField reg5).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read rItem parentField reg5 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd; exact hregItem) (lookup_union_owned hlT)
    rw [Store.put, hpT] at h; exact h
  have hst3 : (Step.read reg5 child0Field reg19).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg2, owned ∪ frame⟩)
      (by dsimp only [reg2]; eval_upd) (lookup_union_owned hlL)
    rw [Store.put, hc0L] at h; exact h
  have hdllIMap : DLLAt owned (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr) := by
    simpa [List.map_append] using hdllI
  have hndIMap : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr).Nodup := by
    have h1 : (tree.inOrder.map Item.addr).Nodup := (List.nodup_append.mp hndTree).1
    rw [hinOrder] at h1; simpa [List.map_append] using h1
  obtain ⟨oFree, hstUnlink, hdFree, hkFree, hdllIFree, hagFree, hlkFree⟩ :=
    dllUnlinkFreeStep_exec (rD := rItem) (rP := reg19) (rN := reg20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨reg3, owned ∪ frame⟩ owned frame (preI.map Item.addr) (sufI.map Item.addr) tgt.addr
      rfl hdisj (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregItem)
      (by dsimp only [reg3, reg2, reg1]; eval_upd) hdllIMap hndIMap
  have hn : rT nextField = .nil := by
    have last : preI.length < (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr).length := by simp
    obtain ⟨rt, ht, _, hn⟩ := hdllIMap preI.length last
    have atT : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr)[preI.length]'last = tgt.addr := by
      simp [hsuf0]
    rw [atT] at ht
    obtain rfl := Option.some.inj (ht.symm.trans hlT)
    rw [hn, List.getElem?_eq_none (by simp [hsuf0])]
    rfl
  have he := hstUnlink
  rw [hsuf0] at he
  obtain ⟨un, df, dc⟩ := end_unlink (g := reg3) (pr :=
    optPtr (if preI.map Item.addr = [] then some tgt.addr else (preI.map Item.addr).getLast?))
    (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregItem)
    (by dsimp only [reg3, reg2, reg1]; eval_upd) hlT hn hdisj hdFree hkFree he
  let c := cell tgt.addr rT
  let more := c ∪ frame
  let reg4' := Function.update (Function.update reg3 reg19
    (optPtr (if preI.map Item.addr = [] then some tgt.addr else (preI.map Item.addr).getLast?)))
    reg20 (optPtr (sufI.map Item.addr).head?)
  let reg5' := Function.update reg4' reg6 (.ptr tgt.addr)
  have un' : unlinkEnd.exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', oFree ∪ more⟩ := by
    dsimp only [reg4']; rw [hsuf0]; exact un
  have hstCp : (Step.copy rItem reg6).exec ⟨reg4', oFree ∪ more⟩ = some ⟨reg5', oFree ∪ more⟩ := by
    have hI : reg4' rItem = .ptr tgt.addr := by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hregItem
    simp [Step.exec, Store.put, hI, reg5']
  have hkFreeEq : oFree.keys = (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr).toFinset := by
    rw [hkFree, hkeys]; ext x; simp only [Finset.mem_erase, List.mem_toFinset]
    rw [hpermAll.mem_iff, List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ => h.resolve_right hne, fun h => ⟨fun e => htgtNotRem (e ▸ h), .inl h⟩⟩
  have hleafRowFree : ∃ rL', oFree.lookup leaf.addr = some rL' ∧
      rL' parentField = .ptr (ctx.parentOf leaf.addr) ∧
      rL' child0Field = .nil ∧ rL' child1Field = .nil ∧ rL' child2Field = .nil ∧ rL' child3Field = .nil ∧
      rL' item0Field = optPtr (leaf.items[0]?.map Item.addr) ∧
      rL' item1Field = optPtr (leaf.items[1]?.map Item.addr) ∧
      rL' item2Field = optPtr (leaf.items[2]?.map Item.addr) := by
    have hne : leaf.addr ≠ tgt.addr := fun e => htgtNotRem (e ▸ by simp)
    obtain ⟨rL', hlL', hf⟩ := hagFree leaf.addr hne rL hlL
    exact ⟨rL', hlL', (hf parentField (by decide)).trans hpL, (hf child0Field (by decide)).trans hc0L,
      (hf child1Field (by decide)).trans hc1L, (hf child2Field (by decide)).trans hc2L, (hf child3Field (by decide)).trans hc3L,
      (hf item0Field (by decide)).trans hi0L, (hf item1Field (by decide)).trans hi1L, (hf item2Field (by decide)).trans hi2L⟩
  have hdllNFree : ∀ d ≤ H, DLLAt oFree (if d = 0 then ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 else ctx.upperLevel d) := by
    intro d hd
    have hlevEq : tree.levelAt d = if d = 0 then ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 else ctx.upperLevel d := by
      rw [← hplug]
      by_cases hd0 : d = 0
      · subst hd0; rw [ctx.plug_levelAt_le leaf le_rfl]; rfl
      · simp only [hd0, ↓reduceIte]; exact ctx.plug_levelAt_gt leaf (by omega)
    rw [← hlevEq]
    refine dllAt_of_lookup_eq_on (hdllN d hd) (fun a ha => ?_)
    have haNode : a ∈ tree.allNodeAddrs := (tree.mem_allNodeAddrs_iff a).mpr ⟨d, hd, ha⟩
    have haNotIt : a ∉ (preI ++ [tgt] ++ sufI).map Item.addr := fun hm =>
      nodup_ne_of_mem_lr hndTree (by change a ∈ tree.inOrder.map Item.addr; rw [hinOrder]; exact hm) haNode rfl
    exact hlkFree a (fun e => haNotIt (e ▸ by simp))
      (fun p ps hp e => haNotIt (by simp [List.map_append, hp, e]))
      (fun s0 ss hs e => haNotIt (by simp [List.map_append, hs, e]))
  have hdy : BottomDeleteReady ctx leaf lIts rIts tgt.addr (preI ++ sufI) oFree ⟨reg5', oFree ∪ more⟩ more :=
    ⟨rfl, df,
      by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregRoot, ← hplug, ctx.plug_rootAddr leaf]; rfl,
      by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd,
      by dsimp only [reg5', reg4', reg3, reg2]; eval_upd,
      by dsimp only [reg5']; eval_upd,
      by rw [hleaf]; simp,
      by have h1 : (leaf.items.map Item.addr).Perm (lIts.map Item.addr ++ rIts.map Item.addr ++ [tgt.addr]) := by
           rw [hleaf]; rw [List.perm_iff_count]; intro x; simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega
         exact (h1.nodup_iff).mpr (by
           have hsub : (lIts.map Item.addr ++ rIts.map Item.addr ++ [tgt.addr]).Sublist
               ((ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) ++ [tgt.addr]) := by
             simp only [List.append_assoc]; exact List.Sublist.trans (by simp) (List.sublist_append_right _ _)
           exact hndSplit.sublist hsub),
      hitems', hndRem, hsorted', hkFreeEq,
      hctxSt.congr_ctxAddrs (fun a ha => hagFree a (fun e => htgtNotRem (e ▸ by simp [ha]))),
      hleafRowFree,
      by
        intro it hit
        rcases List.mem_append.mp hit with hL | hR
        · exact (hleafIts it (by rw [hleaf]; simp [hL])).congr
            (hagFree it.addr (fun e => htgtNotRem (e ▸ by simp [List.mem_map.mpr ⟨it, hL, rfl⟩])))
        · exact (hleafIts it (by rw [hleaf]; simp [hR])).congr
            (hagFree it.addr (fun e => htgtNotRem (e ▸ by simp [List.mem_map.mpr ⟨it, hR, rfl⟩]))),
      by simpa [List.map_append] using hdllIFree, hdllNFree⟩
  obtain ⟨u, huExec, huSz, huPost⟩ := removeFromLeafStep_exec hdy
  have ch : ItemStored c leaf.addr tgt := by
    have orig := hleafIts tgt (by rw [hleaf]; simp)
    apply orig.congr
    intro rr hr
    obtain rfl := Option.some.inj (hr.symm.trans hlT)
    exact ⟨_, Finmap.lookup_singleton_eq, fun _ _ => rfl⟩
  refine ⟨u, c, ?_, dc, ?_, ch, huPost⟩
  · exact Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3
      (Step.exec_seq (Step.exec_seq un' hstCp) huExec)))
  · ext i; simp only [Finmap.mem_keys, c, cell_mem, Finset.mem_singleton]
