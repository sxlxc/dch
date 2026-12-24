module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Down
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def acrossStep (side : Bool) : Step R 10 :=
  if side then .seq (.read reg5 prevField reg7) (.ifEq reg7 reg5 .skip (sever reg7 reg5))
  else .seq (.read reg5 nextField reg7) (.ifEq reg7 rNull .skip (sever reg5 reg7))

structure LayerCut (a b f : Rows) (xs ys : List ℕ) : Prop where
  disj : b.Disjoint f
  keys : b.keys = a.keys
  fields : ∀ i, AgreeStruct a b i
  other : ∀ i, i ∉ xs ++ ys → b.lookup i = a.lookup i
  left : DLLAt b xs
  right : DLLAt b ys

theorem across_exec {a f : Rows} {g : Reg} {side : Bool} {x : ℕ} {xs ys : List ℕ}
    (cur : g reg5 = .ptr x) (gn : g rNull = .nil) (df : a.Disjoint f)
    (pos : (if side then ys.head? else xs.getLast?) = some x)
    (nd : (xs ++ ys).Nodup) (dl : DLLAt a (xs ++ ys)) :
    ∃ (b : Rows) (g' : Reg), (acrossStep side).exec ⟨g,a ∪ f⟩ = some ⟨g',b ∪ f⟩ ∧
      LayerCut a b f xs ys ∧ g' reg8 = g reg8 ∧ g' rNull = .nil ∧ g' reg4 = g reg4 := by
  have emp : DLLAt a [] := by intro k hk; simp at hk
  cases side
  · change xs.getLast? = some x at pos
    cases ys with
    | nil =>
      rw [List.append_nil] at dl
      have i := List.length_pos_of_mem (List.mem_of_getLast? pos)
      have le : xs.length-1 < xs.length := by omega
      obtain ⟨row,hl,_,hn⟩ := dl _ le
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem le] at pos
      rw [Option.some.inj pos] at hl
      rw [Nat.sub_add_cancel i,List.getElem?_eq_none le_rfl] at hn
      have rd := Step.exec_read reg5 nextField reg7 (s := ⟨g,a ∪ f⟩) cur (lookup_union_owned hl)
      refine ⟨a,_,Step.exec_seq rd (Step.exec_ifEq_true ?_ rfl),
        ⟨df,rfl,agreeStruct_refl _,fun _ _ => rfl,dl,emp⟩,rfl,gn,rfl⟩
      exact hn.trans gn.symm
    | cons y ys =>
      obtain ⟨row,hl,hn⟩ := (flank_links dl pos rfl).1
      let u := Function.update g reg7 (row nextField)
      have rd := Step.exec_read reg5 nextField reg7 (s := ⟨g,a ∪ f⟩) cur (lookup_union_owned hl)
      have ne : u reg7 ≠ u rNull := by change row nextField ≠ g rNull; rw [hn,gn]; simp
      obtain ⟨b,ex,d,ch,l,r⟩ := sever_exec (g := u) (l := reg5) (r := reg7) df cur hn gn pos rfl nd dl
      refine ⟨b,u,Step.exec_seq rd (Step.exec_ifEq_false ne ex),
        ⟨d,ch.keys,ch.structural,?_,l,r⟩,rfl,gn,rfl⟩
      intro i hi
      exact ch.other _ (fun e => hi (e.symm ▸ List.mem_append_left _ (List.mem_of_getLast? pos)))
        (fun e => hi (by simp [e]))
  · change ys.head? = some x at pos
    by_cases empty : xs = []
    · subst xs
      rw [List.nil_append] at dl
      obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_of_head? pos))
      obtain rfl : y = x := Option.some.inj pos
      obtain ⟨row,hl,hp,_⟩ := dl 0 (by simp)
      have rd := Step.exec_read reg5 prevField reg7 (s := ⟨g,a ∪ f⟩) cur (lookup_union_owned hl)
      refine ⟨a,_,Step.exec_seq rd (Step.exec_ifEq_true ?_ rfl),
        ⟨df,rfl,agreeStruct_refl _,fun _ _ => rfl,emp,dl⟩,rfl,gn,rfl⟩
      exact hp.trans cur.symm
    · have last := List.getLast?_eq_getLast_of_ne_nil empty
      obtain ⟨row,hl,hp⟩ := (flank_links dl last pos).2
      let u := Function.update g reg7 (row prevField)
      have rd := Step.exec_read reg5 prevField reg7 (s := ⟨g,a ∪ f⟩) cur (lookup_union_owned hl)
      have ne : u reg7 ≠ u reg5 := by
        change row prevField ≠ g reg5
        rw [hp,cur]
        exact fun e => nodup_ne_of_mem_lr nd (List.getLast_mem empty) (List.mem_of_head? pos) (Word.ptr.inj e)
      obtain ⟨b,ex,d,ch,l,r⟩ := sever_exec (g := u) (l := reg7) (r := reg5) df hp cur gn last pos nd dl
      refine ⟨b,u,Step.exec_seq rd (Step.exec_ifEq_false ne ex),
        ⟨d,ch.keys,ch.structural,?_,l,r⟩,rfl,gn,rfl⟩
      intro i hi
      exact ch.other _ (fun e => hi (e.symm ▸ List.mem_append_left _ (List.getLast_mem empty)))
        (fun e => hi (e.symm ▸ List.mem_append_right _ (List.mem_of_head? pos)))
