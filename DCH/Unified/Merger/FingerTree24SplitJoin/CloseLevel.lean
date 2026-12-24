module

public import DCH.Unified.Merger.FingerTree24SplitJoin.LayerOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def closeLevel : Step R 10 :=
  Step.seqList [.copy reg5 reg8,.copy rRoot reg5,acrossStep true,acrossStep false,.copy reg8 reg5]

structure ClosedLevel (a b f : Rows) (xs : List ℕ) (p : ℕ) (ys : List ℕ) : Prop where
  disj : b.Disjoint f
  keys : b.keys = a.keys
  structural : ∀ i, AgreeStruct a b i
  other : ∀ i, i ∉ xs ++ [p] ++ ys → b.lookup i = a.lookup i
  left : DLLAt b xs
  mid : DLLAt b [p]
  right : DLLAt b ys

theorem closeLevel_exec {a f : Rows} {g : Reg} {p : ℕ} {xs ys : List ℕ}
    (df : a.Disjoint f) (nd : (xs ++ [p] ++ ys).Nodup)
    (dl : DLLAt a (xs ++ [p] ++ ys)) (gp : g rRoot = .ptr p) (gn : g rNull = .nil) :
    ∃ b u, closeLevel.exec ⟨g,a ∪ f⟩ = some ⟨u,b ∪ f⟩ ∧ ClosedLevel a b f xs p ys ∧
      ∀ i, i ≠ reg7 → i ≠ reg8 → u i = g i := by
  rw [List.append_assoc] at nd dl
  let v := Function.update g reg8 (g reg5)
  let w := Function.update v reg5 (g rRoot)
  obtain ⟨b,x,ex,c,k,nil,_⟩ := across_exec (side := true) (g := w) gp gn df rfl nd dl
  have x5 : x reg5 = .ptr p := (saves_reg (i := reg5) (by decide) ex).trans gp
  obtain ⟨z,u,ey,d,k',_,_⟩ := across_exec (side := false) (g := x) x5 nil c.disj rfl
    (List.nodup_append.mp nd).2.1 c.right
  let t := Function.update u reg5 (u reg8)
  have run : closeLevel.exec ⟨g,a ∪ f⟩ = some ⟨t,z ∪ f⟩ :=
    Step.exec_seq (Step.exec_copy _ _ _) (Step.exec_seq (Step.exec_copy _ _ _)
      (Step.exec_seq ex (Step.exec_seq ey (Step.exec_copy _ _ _))))
  refine ⟨z,t,run,⟨d.disj,d.keys.trans c.keys,fun i => agreeStruct_trans (c.fields i) (d.fields i),
    ?_,?_,d.left,d.right⟩,?_⟩
  · intro i hi
    rw [List.append_assoc] at hi
    exact (d.other i fun e => hi (List.mem_append_right _ e)).trans (c.other i hi)
  · exact dllAt_of_lookup_eq_on c.left fun _ h =>
      d.other _ (fun hx => (List.nodup_append.mp nd).2.2 _ h _ hx rfl)
  · intro i h j
    by_cases e : i = reg5
    · subst i; exact k'.trans k
    have sv : saves i closeLevel = true := by simp [closeLevel,Step.seqList,acrossStep,sever,saves,h,j,e]
    exact saves_reg sv run

theorem Cursor.close {h : ℕ} {a f : Rows} {g : Reg} {m : Item} {l r : Wing} {v : NTree h}
    (sc : Scene h l v r m a) (io : Cursor l v r m g) (df : a.Disjoint f) :
    ∃ b u, closeLevel.exec ⟨g,a ∪ f⟩ = some ⟨u,b ∪ f⟩ ∧
      ClosedLevel a b f (l.level h) v.rootAddr (r.level h) ∧ Cursor l v r m u := by
  have eq : (forest h l v r).level h = l.level h ++ [v.rootAddr] ++ r.level h := by
    simp [forest,Band.tree,v.levelAt_self]
  obtain ⟨b,u,ex,cl,keep⟩ := closeLevel_exec df (eq ▸ (Band.regular sc.live.nd).nd h)
    (eq ▸ sc.live.levels h le_rfl) io.root io.nil
  exact ⟨b,u,ex,cl,(keep _ (by decide) (by decide)).trans io.root,
    (keep _ (by decide) (by decide)).trans io.pivot,(keep _ (by decide) (by decide)).trans io.left,
    (keep _ (by decide) (by decide)).trans io.lkey,(keep _ (by decide) (by decide)).trans io.right,
    (keep _ (by decide) (by decide)).trans io.rkey,(keep _ (by decide) (by decide)).trans io.nil⟩
