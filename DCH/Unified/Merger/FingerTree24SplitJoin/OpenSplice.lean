module

public import DCH.Unified.Merger.FingerTree24SplitJoin.OpenOrient
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {A B h : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows} {g : Reg}

def Contact (a : Rows) (xs ys : List ℕ) : Prop :=
  ∀ x y, xs.getLast? = some x → ys.head? = some y →
    (∃ row, a.lookup x = some row ∧ row nextField = .ptr y) ∧
    (∃ row, a.lookup y = some row ∧ row prevField = .ptr x)

theorem contact_of_list {pre xs ys suf : List ℕ}
    (dl : DLLAt a (pre ++ (xs ++ ys) ++ suf)) : Contact a xs ys := by
  intro x y lx fy
  have dl' : DLLAt a ((pre ++ xs) ++ (ys ++ suf)) := by simpa [List.append_assoc] using dl
  apply flank_links dl'
  · have ne : xs ≠ [] := by rintro rfl; contradiction
    simpa [List.getLast?_append,ne] using lx
  · have ne : ys ≠ [] := by rintro rfl; contradiction
    simpa [List.head?_append,ne] using fy

theorem contactStep {shortLeft : Bool} (order : if shortLeft then A ≤ B else B ≤ A)
    (j : Adjacent l m r a f)
    (ct : Contact a (l.levelAt (min A B)) (r.levelAt (min A B)))
    (gl : g rRoot = .ptr l.rootAddr) (gr : g reg4 = .ptr r.rootAddr)
    (gm : g reg6 = .ptr m.addr) (gn : g rNull = .nil) :
    ∃ (g' : Reg) (L : Edge true l (min A B)) (U : Edge false r (min A B)),
      (matchStep shortLeft).exec ⟨g,a ∪ f⟩ = some ⟨g',a ∪ f⟩ ∧ Spines L U m g' := by
  obtain ⟨L⟩ := edge_at l true (min_le_left A B)
  obtain ⟨U⟩ := edge_at r false (min_le_right A B)
  obtain ⟨⟨u,hu,nu⟩,⟨v,hv,pv⟩⟩ := ct _ _ L.endpoint U.endpoint
  cases shortLeft
  · have eq : g reg4 = .ptr U.sub.rootAddr := by
      rw [gr,(U.root_iff j.parts.2.1).mpr (min_eq_right order)]
    let g1 := Function.update g reg7 (g reg4)
    have rd := Step.exec_read reg7 prevField reg5 (s := ⟨g1,a ∪ f⟩) eq (lookup_union_owned hv)
    rw [pv] at rd
    exact ⟨_,L,U,Step.exec_seq (Step.exec_copy reg4 reg7 _) rd,gl,gr,gm,gn,rfl,eq⟩
  · have eq : g rRoot = .ptr L.sub.rootAddr := by
      rw [gl,(L.root_iff j.parts.1).mpr (min_eq_left order)]
    let g1 := Function.update g reg5 (g rRoot)
    have rd := Step.exec_read reg5 nextField reg7 (s := ⟨g1,a ∪ f⟩) eq (lookup_union_owned hu)
    rw [nu] at rd
    exact ⟨_,L,U,Step.exec_seq (Step.exec_copy rRoot reg5 _) rd,gl,gr,gm,gn,eq,rfl⟩

def Pinned (i : Fin R) := i = rItem ∨ i = rKey ∨ i = rPay ∨ i = reg20 ∨ i = reg21 ∨ i = rNull

theorem openSplice_runs {shortLeft : Bool} (order : if shortLeft then A ≤ B else B ≤ A)
    (j : Adjacent l m r a f)
    (ct : Contact a (l.levelAt (min A B)) (r.levelAt (min A B)))
    (gl : g rRoot = .ptr l.rootAddr) (gr : g reg4 = .ptr r.rootAddr)
    (gm : g reg6 = .ptr m.addr) (gn : g rNull = .nil) :
    ∃ t owned root phi work,
      (spliceLinked shortLeft).Runs ⟨g,a ∪ f⟩ t work (t.size + 1) ∧
      t.heap = owned ∪ f ∧ owned.Disjoint f ∧ t.reg rRoot = .ptr root ∧
      OpenTree (seam a l r) (max A B) root (sequenceOf l m r) phi owned ∧
      work + C_pot_split * phi ≤ C_pot_split * (l.credit + r.credit) + spliceCost ∧
      (a ∪ f).keys.card ≤ t.size ∧ (∀ i, Pinned i → t.reg i = g i) := by
  obtain ⟨g',L,U,read,sp⟩ := contactStep (g := g) order j ct gl gr gm gn
  have orient : ∃ t, orientStep.exec ⟨g',a ∪ f⟩ = some t ∧ OpenOriented a l m r f t := by
    revert L U sp
    rcases le_or_gt B A with le | lt
    · rw [min_eq_right le]
      intro L U s'
      exact ⟨_,adjacent_right le L U j s'⟩
    · rw [min_eq_left lt.le]
      intro L U s'
      exact adjacent_left lt L U j s'
  obtain ⟨u,ex,h,H,ctx,v,w,c,inv,rfl,kc,cr⟩ := orient
  obtain ⟨t,owned,root,phi,k,tail,hh,hd,hr,_,_,_,hm,hw,_,bound,keep⟩ :=
    openLoop_runs _ _ _ _ _ _ _ _ inv
  rw [cr] at hw
  have mid := (orientStep.sound rGuard ex).1
  have init := ((matchStep shortLeft).sound rGuard read).1
  have size : (a ∪ f).keys.card ≤ t.size := by
    rw [kc.trans j.keys.symm] at bound
    rw [Store.size,hh,rows_union_card hd,rows_union_card j.disj]
    omega
  have co : (matchStep shortLeft).cost = 3 := by cases shortLeft <;> rfl
  rw [co] at init
  have full := Routine.seq_runs rGuard init (Routine.seq_runs rGuard mid tail)
  refine ⟨t,owned,root,phi,_,full.mono le_rfl ?_,hh,hd,hr,hm,splice_charge hw,size,?_⟩
  · have az : (matchStep shortLeft).allocs = 0 := by cases shortLeft <;> rfl
    have ao : orientStep.allocs = 0 := rfl
    simp only [az,ao,Store.size] at size ⊢
    omega

  · intro i hi
    have oks : saves i splitStep = true ∧ saves i orientStep = true ∧
        saves i (matchStep shortLeft) = true := by
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> cases shortLeft <;> decide
    exact (keep i oks.1).trans ((saves_reg oks.2.1 ex).trans (saves_reg oks.2.2 read))
