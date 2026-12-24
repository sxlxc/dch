module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Inside
public import DCH.Unified.Merger.FingerTree24SplitJoin.Reinsert
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- During the final join, register 25 holds the root of the unchanged output. -/
def prepareJoin (right : Bool) : Step S 10 :=
  Step.seqList [if right then Step.seqList [.copy accRoot 25,.copy srcRoot accRoot,.copy 24 srcRoot]
    else Step.seqList [.copy srcRoot 25,.copy accRoot srcRoot,.copy 24 accRoot],
    .copy 26 srcItem,.copy 27 accItem]

def afterJoin (right : Bool) : Step S 10 :=
  if right then .copy 25 accRoot else .seq (.copy srcRoot accRoot) (.copy 25 srcRoot)

def reconnect (right : Bool) : Code := Routine.seq gReg ((prepareJoin right).toRoutine gReg)
  (Routine.seq gReg (joinRoutine.bank 4) ((afterJoin right).toRoutine gReg))

variable {s : Mem} {a b c f : Rows} {xs ys zs : List Item} {p q r : ℕ}

theorem connect_runs {right : Bool}
    (hold : Model (if right then s.reg accRoot else s.reg srcRoot) zs r c)
    (ml : Model (if right then s.reg 24 else s.reg accRoot) xs p a)
    (mr : Model (if right then s.reg srcRoot else s.reg 24) ys q b)
    (hh : s.heap = a ∪ b ∪ (c ∪ f)) (dab : a.Disjoint b) (df : (a ∪ b).Disjoint (c ∪ f))
    (dc : c.Disjoint f) (gx : s.reg 26 = endWord true xs) (gy : s.reg 27 = endWord false ys)
    (sort : List.Pairwise (· < ·) ((xs ++ ys).map Item.key)) :
    ∃ t phi k, (reconnect right).Runs s t k (f.keys.card + 2*(xs.length+ys.length+zs.length) + 1) ∧
      Divided (if right then xs ++ ys else zs) (if right then zs else xs ++ ys) phi f t ∧
      k + C_pot_split * phi ≤ C_pot_split * (p+q+r) +
        C_join * (1 + Nat.log 2 (min xs.length ys.length + 1)) + 16 := by
  obtain ⟨u,init,hu,lu,ru,zu,xu,yu⟩ : ∃ u, (prepareJoin right).exec s = some u ∧ u.heap = s.heap ∧
      u.reg srcRoot = (if right then s.reg 24 else s.reg accRoot) ∧
      u.reg accRoot = (if right then s.reg srcRoot else s.reg 24) ∧
      u.reg 25 = (if right then s.reg accRoot else s.reg srcRoot) ∧
      u.reg srcItem = s.reg 26 ∧ u.reg accItem = s.reg 27 := by
    cases right <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [← lu] at ml; rw [← ru] at mr; rw [← zu] at hold
  rw [List.map_append,List.pairwise_append] at sort
  obtain ⟨v,z,n,k,run,hv,dz,mz,work,_,peak⟩ := joinRoutine_runs (s := u.base) ml mr (hu.trans hh) dab df
    (xu.trans gx) (yu.trans gy) (fun _ hx _ hy => sort.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy))
  obtain ⟨w,bank,hw,gw,save⟩ := bankRun run
  obtain ⟨t,post,ht,tl,tr⟩ : ∃ t, (afterJoin right).exec w = some t ∧ t.heap = w.heap ∧
      t.reg srcRoot = (if right then w.reg srcRoot else w.reg 25) ∧
      t.reg accRoot = (if right then w.reg 25 else w.reg srcRoot) := by
    cases right <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
  have full := Routine.seq_runs gReg ((prepareJoin right).sound gReg init).1
    (Routine.seq_runs gReg bank ((afterJoin right).sound gReg post).1)
  have he := ht.trans (hw.trans hv)
  obtain ⟨zc,zf⟩ := (Finmap.disjoint_union_right ..).mp dz
  have sep := (Finmap.disjoint_union_left ..).mpr ⟨zf,dc⟩
  rw [← Finmap.union_assoc] at he
  have root : w.reg srcRoot = v.reg rRoot := gw _
  rw [root,save 25 (by decide)] at tl tr
  refine ⟨t,n+r,_,full.mono le_rfl ?_,?_,?_⟩
  · have az : (prepareJoin right).allocs = 0 := by cases right <;> rfl
    have bz : (afterJoin right).allocs = 0 := by cases right <;> rfl
    have sz := hold.card_le
    have us : u.base.size = s.size := congrArg (fun a : Rows => a.keys.card) hu
    have vs : w.size = v.size := congrArg (fun a : Rows => a.keys.card) hw
    rw [rows_union_card dc] at peak
    rw [az,bz]; omega
  · cases right
    · rw [Finmap.union_comm_of_disjoint zc] at he sep
      exact ⟨c,z,r,n,he,Finmap.Disjoint.symm _ _ zc,sep,by rw [tl]; exact hold,
        by rw [tr]; exact mz,Nat.add_comm ..⟩
    · exact ⟨z,c,n,r,he,zc,sep,by rw [tl]; exact mz,by rw [tr]; exact hold,rfl⟩
  · have i : (prepareJoin right).cost = 9 := by cases right <;> rfl
    have j : (afterJoin right).cost ≤ 3 := by cases right <;> decide
    rw [i,C_pot_split,Nat.mul_add _ n,Nat.mul_add _ (p+q)]
    omega
