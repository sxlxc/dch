module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Pop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Only unlink the end item. Its node may subsequently be released by repair. -/
def unlinkFirst : Step R 10 :=
  Step.seqList [.read rItem prevField reg19, .read rItem nextField reg20,
    .ifEq reg20 rNull .skip (.write reg20 prevField reg20)]

def detachFirstStep : Step R 10 :=
  .seq (.clear rNull) (.seq (.read rItem parentField reg5) (.seq (.read reg5 child0Field reg19)
    (.seq (.seq unlinkFirst (.copy rItem reg6)) removeFromLeafStep)))

theorem first_unlink {g : Reg} {x : ℕ} {a f b : Rows} {r : Record} {pr : Word}
    (gx : g rItem = .ptr x)
    (hl : a.lookup x = some r) (hn : r prevField = .ptr x) (hne : r nextField ≠ .ptr x)
    (hd : a.Disjoint f) (db : b.Disjoint f) (hk : b.keys = a.keys.erase x)
    (ex : (dllUnlinkFreeStep rItem reg19 reg20).exec ⟨g, a ∪ f⟩ =
      some ⟨Function.update (Function.update g reg19 (.ptr x)) reg20 pr, b ∪ f⟩) :
    let c := cell x r
    unlinkFirst.exec ⟨g, a ∪ f⟩ =
      some ⟨Function.update (Function.update g reg19 (.ptr x)) reg20 pr, b ∪ (c ∪ f)⟩ ∧
    b.Disjoint (c ∪ f) ∧ c.Disjoint f := by
  let c := cell x r
  have dc : c.Disjoint f := by
    intro i hi
    rw [cell_mem] at hi
    subst i
    exact hd x (Finmap.mem_of_lookup_eq_some hl)
  have dbc : b.Disjoint c := by
    intro i hi hi'
    rw [cell_mem] at hi'
    subst i
    have hm := Finmap.mem_keys.mpr hi
    rw [hk] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  refine ⟨?_, (Finmap.disjoint_union_right ..).mpr ⟨dbc, db⟩, dc⟩
  let g1 := Function.update g reg19 (r prevField)
  let g2 := Function.update g1 reg20 (r nextField)
  have h1 : (Step.read rItem prevField reg19).exec ⟨g, a ∪ f⟩ = some ⟨g1, a ∪ f⟩ :=
    Step.exec_read _ _ _ gx (lookup_union_owned hl)
  have h2 : (Step.read rItem nextField reg20).exec ⟨g1, a ∪ f⟩ = some ⟨g2, a ∪ f⟩ := by
    have e := Step.exec_read rItem nextField reg20 (s := ⟨g1, a ∪ f⟩)
      (by change g1 rItem = _; unfold g1; rw [Function.update_of_ne (by decide)]; exact gx)
      (lookup_union_owned hl)
    exact e
  have hp : g2 rItem = .ptr x := by
    unfold g2 g1; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), gx]
  have hz : g2 reg19 = g2 rItem := by
    rw [hp]; unfold g2 g1; rw [Function.update_of_ne (by decide), Function.update_self, hn]
  let act : Step R 10 := .ifEq reg20 rNull .skip (.write reg20 prevField reg20)
  have exec : (Step.seq act (.free rItem)).exec ⟨g2, a ∪ f⟩ =
      some ⟨Function.update (Function.update g reg19 (.ptr x)) reg20 pr, b ∪ f⟩ := by
    unfold dllUnlinkFreeStep at ex
    simp only [Step.seqList] at ex
    rw [Step.exec, h1, Option.bind_some, Step.exec, h2, Option.bind_some] at ex
    simp only [act, Step.exec, hz, ↓reduceIte] at ex ⊢
    exact ex
  have actOk : ∃ d : Rows, act.exec ⟨g2, a ∪ f⟩ = some ⟨g2, d⟩ ∧ d.lookup x = some r := by
    by_cases eq : g2 reg20 = g2 rNull
    · exact ⟨_, Step.exec_ifEq_true eq rfl, lookup_union_owned hl⟩
    simp only [Step.exec, act, eq, ↓reduceIte] at exec
    cases hreg : g2 reg20 <;> simp [hreg] at exec
    rename_i y
    cases hy : (a ∪ f).lookup y <;> simp [hy] at exec
    rename_i row
    have ne : x ≠ y := by
      intro e; apply hne
      unfold g2 at hreg
      rw [Function.update_self] at hreg
      rw [hreg, e]
    exact ⟨_, Step.exec_ifEq_false eq (Step.exec_write _ _ _ hreg hy),
      (Finmap.lookup_insert_of_ne _ ne).trans (lookup_union_owned hl)⟩
  obtain ⟨d, ha, hx⟩ := actOk
  have hf := Step.exec_free rItem (s := ⟨g2, d⟩) hp (Finmap.mem_of_lookup_eq_some hx)
  have he := Option.some.inj ((Step.exec_seq ha hf).symm.trans exec)
  have rg := congrArg Store.reg he
  have dh : d.erase x = b ∪ f := congrArg Store.heap he
  have hh : d = b ∪ (c ∪ f) := by
    rw [Finmap.union_comm_of_disjoint dc, ← Finmap.union_assoc, ← dh]
    exact (Finmap.erase_union_singleton _ _ _ hx).symm
  have endEx := Step.exec_seq h1 (Step.exec_seq h2 ha)
  change g2 = _ at rg
  rw [hh, rg] at endEx
  exact endEx
local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

/-- Specialization of the bottom deletion proof to a retained minimum item.
The detached record is transferred into the frame before any underflow repair. -/
theorem detach_first_leaf_exec {H : ℕ} {tree : NTree H} {ctx : NPath 0 H} {leaf : NTree 0}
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
    (hpre0 : preI = []) :
    ∃ u c, detachFirstStep.exec s = some u ∧ c.Disjoint frame ∧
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
  have front : DLLAt owned (tgt.addr :: sufI.map Item.addr) := by simpa [hpre0] using hdllIMap
  obtain ⟨rt, ht, hp, hn⟩ := front 0 (by simp)
  change owned.lookup tgt.addr = some rt at ht
  have eqr := Option.some.inj (ht.symm.trans hlT)
  subst rt
  have he := hstUnlink
  rw [hpre0] at he
  have hne : rT nextField ≠ .ptr tgt.addr := by
    have ns : (tgt.addr :: sufI.map Item.addr).Nodup := by simpa [hpre0] using hndIMap
    rw [hn]
    cases hst : sufI.map Item.addr with
    | nil => simp [optPtr]
    | cons x xs =>
      rw [hst] at ns
      have n : x ≠ tgt.addr := fun e => (List.nodup_cons.mp ns).1 (by simp [e])
      simpa [optPtr] using n
  obtain ⟨un, df, dc⟩ := first_unlink (g := reg3) (pr := optPtr (sufI.map Item.addr).head?)
    (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregItem)
    hlT hp hne hdisj hdFree hkFree he
  let c := cell tgt.addr rT
  let more := c ∪ frame
  let reg4' := Function.update (Function.update reg3 reg19
    (optPtr (if preI.map Item.addr = [] then some tgt.addr else (preI.map Item.addr).getLast?)))
    reg20 (optPtr (sufI.map Item.addr).head?)
  let reg5' := Function.update reg4' reg6 (.ptr tgt.addr)
  have un' : unlinkFirst.exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', oFree ∪ more⟩ := by
    dsimp only [reg4']; rw [hpre0]; exact un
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
def popFirstRoutine : Prog24 := Routine.seq rGuard (detachFirstStep.toRoutine rGuard) repairLoopRoutine
def popFirstCost := detachFirstStep.cost + 4 * K_del + 3

theorem popFirstRoutine_runs {root phi : ℕ} {xs : List Item} {m : Item} {a f : Rows} {s : Store24}
    (hm : Tree24Model root (m :: xs) phi a) (hh : s.heap = a ∪ f) (hd : a.Disjoint f)
    (hr : s.reg rRoot = .ptr root) (hi : s.reg rItem = .ptr m.addr) :
    ∃ t b c host phi' k,
      popFirstRoutine.Runs s t k s.size ∧ t.size ≤ s.size ∧ Saved s t ∧ t.reg rNull = .nil ∧
      t.heap = b ∪ (c ∪ f) ∧ b.Disjoint (c ∪ f) ∧ c.Disjoint f ∧
      c.keys = {m.addr} ∧ ItemStored c host m ∧ Model (t.reg rRoot) xs phi' b ∧
      k + K_del * phi' ≤ K_del * phi + popFirstCost := by
  obtain ⟨H, tree, rfl, order, nd, sorted, keys, stored, dl, levels, rfl⟩ := hm
  obtain ⟨e, x, pre, leaf, ord⟩ := edge_first tree
  rw [order] at ord
  have eq : m = x := by exact (List.cons.inj ord).1
  subst x
  obtain ⟨u, c, ex, dc, kc, ic, post⟩ := detach_first_leaf_exec
    (preI := []) (sufI := xs) (lIts := []) (rIts := pre) (tgt := m)
    e.plug leaf order nd sorted keys stored (by rw [order] at dl; exact dl) levels hh hd hr hi rfl
  rw [List.nil_append] at post
  obtain ⟨start, size⟩ := detachFirstStep.sound rGuard ex
  have az : detachFirstStep.allocs = 0 := rfl
  rw [az, Nat.add_zero] at start size
  have keep := saved_step (q := detachFirstStep) (by decide) ex
  have cr : tree.credit = e.ctx.credit + e.sub.credit := by
    rw [← e.ctx.plug_credit, e.plug]
  rcases post with ⟨emp, hu, ru, nu, gu⟩ |
      ⟨b, p, q, _, hu, db, ru, nu, gu, hm', hq⟩ | ⟨b, inv, hq⟩
  · have stop : repairLoopRoutine.Runs u u 1 u.size := whileNeq_done (gu.trans nu.symm)
    have run := Routine.seq_runs rGuard start stop
    exact ⟨u, ∅, c, e.sub.addr, 0, _, run.mono le_rfl (by omega), size, keep, nu,
      by simpa using hu, Finmap.disjoint_empty _, dc, kc, ic, .inl ⟨ru, emp, rfl, rfl⟩, by simp [popFirstCost]; omega⟩
  · have stop : repairLoopRoutine.Runs u u 1 u.size := whileNeq_done (gu.trans nu.symm)
    have run := Routine.seq_runs rGuard start stop
    refine ⟨u, b, c, _, q, _, run.mono le_rfl (by omega), size, keep, nu,
      hu, db, dc, kc, ic, .inr ⟨p, ru, hm'⟩, ?_⟩
    rw [← cr] at hq
    have bound := Nat.mul_le_mul_left K_del hq
    rw [Nat.mul_succ] at bound
    unfold popFirstCost
    omega
  · obtain ⟨t, b', p, q, k, run, saved, sz, ht, db, rt, nt, model, cost⟩ :=
      repair_saved_runs _ rfl inv
    have full := Routine.seq_runs rGuard start run
    refine ⟨t, b', c, _, q, _, full.mono le_rfl (by omega), sz.trans size, keep.trans saved, nt,
      ht, db, dc, kc, ic, .inr ⟨p, rt, model⟩, ?_⟩
    rw [← cr] at hq
    have bound := Nat.mul_le_mul_left K_del hq
    unfold popFirstCost
    omega
