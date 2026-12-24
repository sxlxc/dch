module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Match
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def cutItems : Step R 10 :=
  .seq (.seq (.read rItem prevField reg21) (.read rItem nextField rPay))
    (.seq (sever reg21 rItem) (sever rItem rPay))

structure Fractured (xs ys : List ℕ) (m : ℕ) (a b f : Rows) : Prop where
  disj : b.Disjoint f
  keys : b.keys = a.keys
  fields : ∀ i, AgreeStruct a b i
  other : ∀ i, i ∉ xs ++ m :: ys → b.lookup i = a.lookup i
  left : DLLAt b xs
  right : DLLAt b ys

theorem cutItems_exec {xs ys : List ℕ} {m : ℕ} {a f : Rows} {g : Reg}
    (df : a.Disjoint f) (gm : g rItem = .ptr m) (gn : g rNull = .nil)
    (nx : xs ≠ []) (ny : ys ≠ []) (nd : (xs ++ m :: ys).Nodup)
    (di : DLLAt a (xs ++ m :: ys)) :
    ∃ b g', cutItems.exec ⟨g,a ∪ f⟩ = some ⟨g',b ∪ f⟩ ∧ Fractured xs ys m a b f ∧
      g' rPay = optPtr ys.head? ∧ g' reg21 = optPtr xs.getLast? ∧ ∀ i, i ≠ reg21 → i ≠ rPay → g' i = g i := by
  have lx := List.getLast?_eq_getLast_of_ne_nil nx
  have fy := List.head?_eq_some_head ny
  obtain ⟨u,hu,pr⟩ := (flank_links di lx (show (m :: ys).head? = some m from rfl)).2
  have di' : DLLAt a ((xs ++ [m]) ++ ys) := by simpa
  obtain ⟨v,hv,nx'⟩ := (flank_links di' (by simp : (xs ++ [m]).getLast? = some m) fy).1
  obtain rfl := Option.some.inj (hu.symm.trans hv)
  let g1 := Function.update g reg21 (u prevField)
  let g2 := Function.update g1 rPay (u nextField)
  have read := Step.exec_seq (Step.exec_read rItem prevField reg21 (s := ⟨g,a ∪ f⟩) gm
    (lookup_union_owned hu)) (Step.exec_read rItem nextField rPay (s := ⟨g1,a ∪ f⟩) gm
    (lookup_union_owned hu))
  obtain ⟨b,ex,db,ab,dx,dy⟩ := sever_exec (g := g2) (l := reg21) (r := rItem)
    df pr gm gn lx (show (m :: ys).head? = some m from rfl) nd di
  have n := List.nodup_append.mp nd
  obtain ⟨c,ey,dc,bc,_,dz⟩ := sever_exec (g := g2) (l := rItem) (r := rPay)
    db gm nx' gn (show [m].getLast? = some m from rfl) fy n.2.1 dy
  refine ⟨c,g2,Step.exec_seq read (Step.exec_seq ex ey),
    ⟨dc,bc.keys.trans ab.keys,fun i => agreeStruct_trans (ab.structural i) (bc.structural i),
      ?_,?_,dz⟩,by rw [fy]; exact nx',by rw [lx]; exact pr,?_⟩
  · intro i hi
    simp only [List.mem_append,List.mem_cons,not_or] at hi
    exact (bc.other i hi.2.1 (fun e => hi.2.2 (e.symm ▸ List.head_mem ny))).trans
      (ab.other i (fun e => hi.1 (e.symm ▸ List.getLast_mem nx)) hi.2.1)
  · exact dllAt_of_lookup_eq_on dx fun _ h => bc.other _ (n.2.2 _ h _ (by simp))
      (n.2.2 _ h _ (List.mem_cons_of_mem _ (List.head_mem ny)))
  · intro i h j; simp [g2,g1,h,j]
