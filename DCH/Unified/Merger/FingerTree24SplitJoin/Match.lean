module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Unbridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- A linked pair already has the matching cursor one horizontal step from
the shorter root, regardless of the difference of the two heights. -/
theorem edge_at {H i : ℕ} (t : NTree H) (side : Bool) (le : i ≤ H) :
    Nonempty (Edge side t i) := by
  induction i with
  | zero =>
    cases side
    · obtain ⟨e,_⟩ := edge_first t
      exact ⟨e⟩
    · obtain ⟨e,_⟩ := edge_last t
      exact ⟨e⟩
  | succ i ih =>
    obtain ⟨e⟩ := ih (by omega)
    obtain ⟨u,_⟩ := e.ascend le
    exact ⟨u⟩

theorem flank_links {a : Rows} {xs ys : List ℕ} {x y : ℕ}
    (dl : DLLAt a (xs ++ ys)) (lx : xs.getLast? = some x) (fy : ys.head? = some y) :
    (∃ row, a.lookup x = some row ∧ row nextField = .ptr y) ∧
    (∃ row, a.lookup y = some row ∧ row prevField = .ptr x) := by
  have px := List.length_pos_of_mem (List.mem_of_getLast? lx)
  have py := List.length_pos_of_mem (List.mem_of_head? fy)
  have i : xs.length - 1 < xs.length := by omega
  have j : 0 < ys.length := py
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem i] at lx
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem j] at fy
  obtain rfl := Option.some.inj lx
  obtain rfl := Option.some.inj fy
  obtain ⟨u,hu,_,nu⟩ := dl (xs.length-1) (by simp; omega)
  obtain ⟨v,hv,pv,_⟩ := dl xs.length (by simp [py])
  rw [List.getElem_append_left i] at hu
  have get : (xs ++ ys)[xs.length]'(by simp [py]) = ys[0] := by
    rw [List.getElem_append_right le_rfl]; simp
  rw [get] at hv
  rw [Nat.sub_add_cancel px,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_eq_getElem j] at nu
  rw [List.getElem?_append_left i,List.getElem?_eq_getElem i] at pv
  exact ⟨⟨u,hu,nu⟩,v,hv,pv⟩

/-- The flag selects the short operand. The input registers are the two
roots, the retained separator and nil. No height counters are stored. -/
def matchStep (shortLeft : Bool) : Step R 10 :=
  if shortLeft then .seq (.copy rRoot reg5) (.read reg5 nextField reg7)
  else .seq (.copy reg4 reg7) (.read reg7 prevField reg5)

variable {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a f : Rows} {g : Reg}

theorem matchStep_exec {shortLeft : Bool} (order : if shortLeft then A ≤ B else B ≤ A)
    (j : Joining l m r (min A B + 1) a f)
    (gl : g rRoot = .ptr l.rootAddr) (gr : g reg4 = .ptr r.rootAddr)
    (gm : g reg6 = .ptr m.addr) (gn : g rNull = .nil) :
    ∃ (g' : Reg) (L : Edge true l (min A B)) (U : Edge false r (min A B)),
      (matchStep shortLeft).exec ⟨g,a ∪ f⟩ = some ⟨g',a ∪ f⟩ ∧ Spines L U m g' := by
  obtain ⟨L⟩ := edge_at l true (min_le_left A B)
  obtain ⟨U⟩ := edge_at r false (min_le_right A B)
  obtain ⟨⟨u,hu,nu⟩,⟨v,hv,pv⟩⟩ := flank_links (joined_dll j (min A B)) L.endpoint U.endpoint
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
