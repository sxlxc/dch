module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Race
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def initSide (back : Bool) : Step S 10 :=
  Step.seqList [if back then .read srcItem prevField stopReg else .copy srcItem stopReg,
    .copy (if back then accItem else accRoot) srcItem, .clear accRoot, .clear accItem]

def orderRoots (back : Bool) : Step S 10 :=
  if back then .skip else Step.seqList [.copy srcRoot flag, .copy accRoot srcRoot, .copy flag accRoot]

def divide (back : Bool) : Code :=
  Routine.seq gReg ((initSide back).toRoutine gReg)
    (Routine.seq gReg (peelLoop back) ((orderRoots back).toRoutine gReg))

structure Divided (xs ys : List Item) (phi : ℕ) (f : Rows) (s : Mem) : Prop where
  trees : ∃ a b p q, s.heap = a ∪ b ∪ f ∧ a.Disjoint b ∧ (a ∪ b).Disjoint f ∧
    Model (s.reg srcRoot) xs p a ∧ Model (s.reg accRoot) ys q b ∧ phi = p + q

theorem orderRoots_exec {back : Bool} {xs ys : List Item} {phi : ℕ} {f : Rows} {s : Mem}
    (h : Partition back xs ys phi f s) :
    ∃ t, (orderRoots back).exec s = some t ∧
      Divided (if back then xs else ys) (if back then ys else xs) phi f t := by
  obtain ⟨a,b,p,q,hh,da,db,ha,hb,rfl⟩ := h.trees
  obtain ⟨dab,daf⟩ := (Finmap.disjoint_union_right ..).mp da
  rw [← Finmap.union_assoc] at hh
  cases back
  · let t := ((s.put flag (s.reg srcRoot)).put srcRoot (s.reg accRoot)).put accRoot (s.reg srcRoot)
    rw [Finmap.union_comm_of_disjoint dab] at hh
    exact ⟨t,rfl,⟨b,a,q,p,hh,Finmap.Disjoint.symm _ _ dab,
      (Finmap.disjoint_union_left ..).mpr ⟨db,daf⟩,hb,ha,Nat.add_comm ..⟩⟩
  · exact ⟨s,rfl,⟨a,b,p,q,hh,dab,(Finmap.disjoint_union_left ..).mpr ⟨daf,db⟩,ha,hb,rfl⟩⟩

theorem initSide_exec {back : Bool} {xs : List Item} {p phi : ℕ} {a f : Rows} {s : Mem}
    {w : Word}
    (hm : Tree24Model p xs phi a) (hh : s.heap = a ∪ f) (hd : a.Disjoint f)
    (hr : s.reg srcRoot = .ptr p)
    (ge : s.reg (if back then accItem else accRoot) = endWord back xs)
    (gs : if back then ∃ x row, s.reg srcItem = .ptr x ∧ s.heap.lookup x = some row ∧
      row prevField = w else s.reg srcItem = w) :
    ∃ t, (initSide back).exec s = some t ∧ Partition back xs [] phi f t ∧ t.reg stopReg = w := by
  have ex : (if back then Step.read srcItem prevField stopReg else Step.copy srcItem stopReg).exec s =
      some (s.put stopReg w) := by
    split
    · next e =>
      simp only [e, ↓reduceIte] at gs
      obtain ⟨x,row,gx,hx,rfl⟩ := gs
      exact Step.exec_read _ _ _ gx hx
    · next e =>
      simp only [e] at gs
      rw [← gs]; rfl
  let u := s.put stopReg w
  let i := if back then accItem else accRoot
  let v := u.put srcItem (u.reg i)
  let t := (v.put accRoot .nil).put accItem .nil
  have init : (initSide back).exec s = some t :=
    Step.exec_seq ex (Step.exec_seq (Step.exec_copy i srcItem u)
      (Step.exec_seq (Step.exec_clear accRoot v) (Step.exec_clear accItem (v.put accRoot .nil))))
  refine ⟨t,init,⟨?_,?_,a,∅,phi,0,by rw [Finmap.empty_union]; exact hh,
    by rw [Finmap.empty_union]; exact hd, Finmap.disjoint_empty _,.inr ⟨p,hr,hm⟩,
    .inl ⟨rfl,rfl,rfl,rfl⟩, rfl⟩, rfl⟩
  · cases back <;> exact ge
  · cases back <;> rfl

theorem divide_runs {back : Bool} {todo rest : List Item} {p phi : ℕ} {a f : Rows} {s : Mem}
    (hm : Tree24Model p (view back (todo ++ rest)) phi a) (ne : rest ≠ [])
    (hh : s.heap = a ∪ f) (hd : a.Disjoint f) (hr : s.reg srcRoot = .ptr p)
    (ge : s.reg (if back then accItem else accRoot) = endWord back (view back (todo ++ rest)))
    (gs : if back then ∃ x row, s.reg srcItem = .ptr x ∧ s.heap.lookup x = some row ∧
      row prevField = endWord back (view back rest) else s.reg srcItem = endWord back (view back rest)) :
    ∃ t q k, (divide back).Runs s t k (f.keys.card + 2 * (todo.length + rest.length) + 1) ∧
      Divided (if back then view back rest else view back todo)
        (if back then view back todo else view back rest) q f t ∧
      k + C_pot_join * q ≤ C_pot_join * phi + moveCost * todo.length + 16 := by
  obtain ⟨v, ex, initial, stop⟩ := initSide_exec hm hh hd hr ge gs
  have v0 : view back [] = [] := by cases back <;> rfl
  have part : Partition back (view back (todo ++ rest)) (view back []) phi f v := by
    rw [v0]; exact initial
  have nd : ((todo ++ rest).map Item.addr).Nodup ∧
      List.Pairwise (· < ·) ((view back ([] ++ todo)).map Item.key) := by
    obtain ⟨_, tree, _, horder, nd, sort, _⟩ := hm
    have n : (tree.inOrder.map Item.addr).Nodup := (List.nodup_append.mp nd).1
    rw [horder] at n
    cases back
    · exact ⟨n, (List.pairwise_append.mp (by simpa only [view, Bool.false_eq_true, ↓reduceIte,
        List.map_append] using sort : List.Pairwise (· < ·) (todo.map Item.key ++ rest.map Item.key))).1⟩
    · simp only [view, ↓reduceIte, List.reverse_append, List.map_append, List.nil_append] at sort ⊢
      refine ⟨?_, (List.pairwise_append.mp sort).2.1⟩
      change ((todo ++ rest).reverse.map Item.addr).Nodup at n
      rw [List.map_reverse, List.nodup_reverse, List.map_append] at n
      exact n
  obtain ⟨u,q,k,loop,fin,hw⟩ := peelLoop_runs [] todo rest ne part stop nd.1 nd.2
  rw [List.nil_append] at fin
  obtain ⟨t, post, res⟩ := orderRoots_exec fin
  have full := Routine.seq_runs gReg ((initSide back).sound gReg ex).1
    (Routine.seq_runs gReg loop ((orderRoots back).sound gReg post).1)
  refine ⟨t,q,_,full.mono le_rfl ?_,res,?_⟩
  · have ss : s.size ≤ f.keys.card + 2 * (todo.length + rest.length) := by
      rw [Store.size,hh,rows_union_card hd]
      have := hm.card_le; rw [view_length,List.length_append] at this; omega
    have us := fin.size
    rw [view_length,view_length] at us
    have az : (initSide back).allocs = 0 := by cases back <;> rfl
    have bz : (orderRoots back).allocs = 0 := by cases back <;> rfl
    rw [az,bz,List.length_nil]; omega
  · have ca : (initSide back).cost = 7 := by cases back <;> rfl
    have cb : (orderRoots back).cost ≤ 5 := by cases back <;> decide
    omega
