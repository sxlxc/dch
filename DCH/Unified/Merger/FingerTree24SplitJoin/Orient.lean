module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Climb
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


variable {A B h : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows} {g : Reg}

/-- At a left-edge insertion, replace the old first child with the new left root.
The carry routine will insert the old first child back in slot one. -/
theorem replaceFirst {ctx : NPath h B} {x : ℕ} (lt : h < B)
    (edge : ctx.leftLevel h = []) (nd : ctx.ctxAddrs.Nodup)
    (hs : ctx.NodesStored a x) (y : ℕ) :
    ∃ row, a.lookup (ctx.parentOf x) = some row ∧ ctx.parentOf x ∈ ctx.ctxAddrs ∧
      ctx.rootOf y = ctx.rootOf x ∧ ctx.parentOf y = ctx.parentOf x ∧
      ctx.NodesStored (a.insert (ctx.parentOf x) (Function.update row child0Field (.ptr y))) y := by
  cases ctx with
  | top => omega
  | @up h H p li ri lc rc nl nr lo hi out =>
    simp only [NPath.leftLevel, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at edge
    have emp : lc = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun c hc => c.levelAt_nonempty le_rfl (edge.2 c hc))
    subst lc
    have emp : li = [] := List.eq_nil_of_length_eq_zero nl.symm
    subst li
    have perm := NPath.ctxAddrs_up_perm p [] ri [] rc nl nr lo hi out
    have nd' := perm.nodup_iff.mp nd
    simp only [List.map_nil, List.append_nil, List.flatMap_nil, List.append_assoc,
      List.singleton_append] at nd'
    have no := (List.nodup_append.mp nd').2.2
    have rest := (List.nodup_cons.mp (List.nodup_append.mp nd').2.1).1
    obtain ⟨⟨row, hl, hp, _, c1, c2, c3, i0, i1, i2⟩, its, _, ch, outer⟩ := hs
    refine ⟨row, hl, perm.mem_iff.mpr (by simp [NPath.parentOf]), rfl, rfl,
      ⟨_, Finmap.lookup_insert _, ?_, Function.update_self .., ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, by simp, ?_, ?_⟩
    · exact (Function.update_of_ne (by decide : parentField ≠ child0Field) _ _).trans hp
    · exact (Function.update_of_ne (by decide : child1Field ≠ child0Field) _ _).trans c1
    · exact (Function.update_of_ne (by decide : child2Field ≠ child0Field) _ _).trans c2
    · exact (Function.update_of_ne (by decide : child3Field ≠ child0Field) _ _).trans c3
    · exact (Function.update_of_ne (by decide : item0Field ≠ child0Field) _ _).trans i0
    · exact (Function.update_of_ne (by decide : item1Field ≠ child0Field) _ _).trans i1
    · exact (Function.update_of_ne (by decide : item2Field ≠ child0Field) _ _).trans i2
    · intro it hit
      exact (its it hit).congr (agreeStruct_insert_ne (fun eq =>
        rest (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, eq⟩))))
    · intro c hc
      exact (ch c hc).congr fun i hi => agreeStruct_insert_ne (fun eq =>
        rest (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, (show i = p from eq) ▸ hi⟩)))
    · exact outer.congr_ctxAddrs fun i hi => agreeStruct_insert_ne (no _ hi p (by simp))

def turnStep : Step R 10 :=
  Step.seqList [.read reg7 parentField reg8, .write reg8 child0Field reg5,
    .write reg5 parentField reg8, .write reg7 parentField reg7, .copy reg4 rRoot]

structure Ready {h H : ℕ} (ctx : NPath h H) (u v : NTree h) (m : Item)
    (a f : Rows) (g : Reg) : Prop where
  disj : a.Disjoint f
  root : g rRoot = .ptr (ctx.rootOf u.rootAddr)
  null : g rNull = .nil
  gl : g reg5 = .ptr u.rootAddr
  gm : g reg6 = .ptr m.addr
  gr : g reg7 = .ptr v.rootAddr
  outer : ctx.NodesStored a u.rootAddr
  left : u.NodesStored a (ctx.parentOf u.rootAddr)
  right : v.NodesStored a v.rootAddr
  item : ∃ p, ItemStored a p m

theorem turn_exec (lt : A < B) (U : Edge false r A)
    (j : Joining l m r (A+1) a f)
    (gl : g reg5 = .ptr l.rootAddr) (gr : g reg7 = .ptr U.sub.rootAddr)
    (gm : g reg6 = .ptr m.addr) (gn : g rNull = .nil) (gro : g reg4 = .ptr r.rootAddr) :
    ∃ b g', turnStep.exec ⟨g, a ∪ f⟩ = some ⟨g', b ∪ f⟩ ∧
      Ready U.ctx l U.sub m b f g' ∧ b.keys = a.keys ∧
      ∀ xs, DLLAt a xs → DLLAt b xs := by
  obtain ⟨nl, nr, ml, mr, sep⟩ := j.parts
  have perm := U.ctx.ctxAddrs_plug_perm U.sub
  rw [U.plug] at perm
  obtain ⟨nc, nu, su⟩ := List.nodup_append.mp (perm.nodup_iff.mp nr)
  have outerMem {x} (hx : x ∈ U.ctx.ctxAddrs) := perm.mem_iff.mpr (List.mem_append_left _ hx)
  have innerMem {x} (hx : x ∈ U.sub.allAddrs) := perm.mem_iff.mpr (List.mem_append_right _ hx)
  obtain ⟨outer, sub⟩ := U.stored j.right
  obtain ⟨rp, hp, pm, root, par, newOuter⟩ := replaceFirst lt (U.levels A lt.le) nc outer l.rootAddr
  obtain ⟨ru, hu, pu, _⟩ := U.sub.node_row_stored sub
  obtain ⟨rl, hl, _⟩ := l.node_row_stored j.left
  let p := U.ctx.parentOf U.sub.rootAddr
  let a1 := a.insert p (Function.update rp child0Field (.ptr l.rootAddr))
  let a2 := a1.insert l.rootAddr (Function.update rl parentField (.ptr p))
  let a3 := a2.insert U.sub.rootAddr (Function.update ru parentField (.ptr U.sub.rootAddr))
  let g1 := Function.update g reg8 (.ptr p)
  have g8 : g1 reg8 = .ptr p := Function.update_self ..
  have g5 : g1 reg5 = .ptr l.rootAddr := (Function.update_of_ne (by decide : reg5 ≠ reg8) _ _).trans gl
  have g7 : g1 reg7 = .ptr U.sub.rootAddr := (Function.update_of_ne (by decide : reg7 ≠ reg8) _ _).trans gr
  have nlP := sep _ (root_mem l) _ (outerMem pm)
  have nuP := (su _ pm _ (root_mem U.sub)).symm
  have nlU := sep _ (root_mem l) _ (innerMem (root_mem U.sub))
  have hl1 : a1.lookup l.rootAddr = some rl := (Finmap.lookup_insert_of_ne _ nlP).trans hl
  have hu1 : a1.lookup U.sub.rootAddr = some ru := (Finmap.lookup_insert_of_ne _ nuP).trans hu
  have hu2 : a2.lookup U.sub.rootAddr = some ru := (Finmap.lookup_insert_of_ne _ nlU.symm).trans hu1
  have k1 : a1.keys = a.keys := keys_insert_of_lookup hp
  have k2 : a2.keys = a.keys := (keys_insert_of_lookup hl1).trans k1
  have k3 : a3.keys = a.keys := (keys_insert_of_lookup hu2).trans k2
  have ex1 : (Step.read reg7 parentField reg8).exec ⟨g, a ∪ f⟩ = some ⟨g1, a ∪ f⟩ := by
    have e := Step.exec_read reg7 parentField reg8 (s := ⟨g, a ∪ f⟩) gr (lookup_union_owned hu)
    rw [pu] at e
    exact e
  have ex2 := exec_write_owned (f := child0Field) (v := reg5) g8 hp j.disj
  have ex3 := exec_write_owned (f := parentField) (v := reg8) g5 hl1 (disj_of_keys j.disj k1)
  have ex4 := exec_write_owned (f := parentField) (v := reg7) g7 hu2 (disj_of_keys j.disj k2)
  rw [g5] at ex2
  rw [g8] at ex3
  rw [g7] at ex4
  have ex5 := Step.exec_copy reg4 rRoot (⟨g1, a3 ∪ f⟩ : Store24)
  refine ⟨a3, _, Step.exec_seq ex1 (Step.exec_seq ex2 (Step.exec_seq ex3 (Step.exec_seq ex4 ex5))),
    ⟨disj_of_keys j.disj k3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, k3, ?_⟩
  · rw [Function.update_self, root, ← U.ctx.plug_rootAddr, U.plug]
    exact (Function.update_of_ne (by decide : reg4 ≠ reg8) (.ptr p) g).trans gro
  · exact (Function.update_of_ne (by decide : rNull ≠ rRoot) _ _).trans
      ((Function.update_of_ne (by decide : rNull ≠ reg8) (.ptr p) g).trans gn)
  · exact (Function.update_of_ne (by decide : reg5 ≠ rRoot) _ _).trans g5
  · exact (Function.update_of_ne (by decide : reg6 ≠ rRoot) _ _).trans
      ((Function.update_of_ne (by decide : reg6 ≠ reg8) (.ptr p) g).trans gm)
  · exact (Function.update_of_ne (by decide : reg7 ≠ rRoot) _ _).trans g7
  · exact newOuter.congr_ctxAddrs fun i hi => agreeStruct_trans
      (agreeStruct_insert_ne (sep _ (root_mem l) _ (outerMem hi)).symm)
      (agreeStruct_insert_ne (su _ hi _ (root_mem U.sub)))
  · rw [par]
    have l1 : l.NodesStored a1 l.rootAddr :=
      j.left.congr fun i hi => agreeStruct_insert_ne (sep _ hi _ (outerMem pm))
    exact (l1.reparent (newPar := p) nl hl1).congr fun i hi =>
      agreeStruct_insert_ne (sep _ hi _ (innerMem (root_mem U.sub)))
  · have u2 : U.sub.NodesStored a2 p := sub.congr fun i hi => agreeStruct_trans
      (agreeStruct_insert_ne (su _ pm _ hi).symm)
      (agreeStruct_insert_ne (sep _ (root_mem l) _ (innerMem hi)).symm)
    exact u2.reparent nu hu2
  · obtain ⟨host, hs⟩ := j.mid
    refine ⟨host, hs.congr (agreeStruct_trans (agreeStruct_trans
      (agreeStruct_insert_ne ?_) (agreeStruct_insert_ne ?_)) (agreeStruct_insert_ne ?_))⟩
    · exact fun e => mr (e.symm ▸ outerMem pm)
    · exact fun e => ml (e.symm ▸ root_mem l)
    · exact fun e => mr (e.symm ▸ innerMem (root_mem U.sub))
  · intro xs hd
    exact ((hd.congr_insert_struct hp (by decide)).congr_insert_struct hl1 (by decide)
      ).congr_insert_struct hu2 (by decide)
