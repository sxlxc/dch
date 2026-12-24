module
public import DCH.Unified.Merger.ColumnRay.Race
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

def start : Splitter.Micro := .seqList [.copy 24 1,.copy 0 29,.read 28 0 2]
def other : Splitter.Micro := .seqList [.copy 5 26,.copy 25 1]
def initFinger := (searchInitStep.toRoutine rGuard).bank 8
def seek : Splitter.Code := .seq 23 (start.toRoutine 23) <|
  .seq 23 initFinger <| .seq 23 (other.toRoutine 23) <|
  .seq 23 initFinger <| .seq 23 race (descend.bank 8)
def searchFee := 2*searchInitStep.cost + 14 + 4*roundFee + 2*C_search

variable {s : Splitter.Mem} {H : ℕ} {tree : NTree H} {o f : Rows} {w : Loc}

theorem init_runs {i : ℕ} (ctx : SearchCtx tree o (key w)) (eq : s.heap = o ∪ f)
    (idx : i < tree.inOrder.length) (finger : s.reg 1 = .ptr (tree.inOrder[i]'idx).addr)
    (val : s.reg 2 = .scalar (key w)) :
    ∃ t a j, initFinger.Runs s t searchInitStep.cost s.size ∧ t.heap = s.heap ∧
      (∀ i : Fin 32, 24 ≤ i.val → t.reg i = s.reg i) ∧ Nat.dist a i ≤ 1 ∧
      AscendInv tree (key w) a 0 j (small t).reg := by
  obtain ⟨a,j,r,ex,dist,inv⟩ :=
    searchInitStep_exec (frame:=f) (reg:=(small s).reg) ctx idx finger val
  have call := (searchInitStep.sound rGuard ex).1
  rw [searchInitStep_allocs,Nat.add_zero] at call
  obtain ⟨t,go,ht,rt,k⟩ := bank eq call
  exact ⟨_,_,_,go,ht,k,dist,rt.symm ▸ inv⟩

theorem seek_runs {n : ℕ} (ctx : SearchCtx tree o (key w)) (eq : s.heap = o ∪ f)
    (ptr : s.reg 28 = .ptr w.cache) (cache : Shadow.Cache f w) (dis : o.Disjoint f)
    (ne : 0 < tree.inOrder.length)
    (l : s.reg 24 = .ptr (tree.inOrder[0]'ne).addr)
    (r : s.reg 25 = .ptr (tree.inOrder[tree.inOrder.length-1]'(by omega)).addr)
    (near : predIdx tree.inOrder (key w) + 1 ≤ n ∨
      Nat.dist (tree.inOrder.length-1) (predIdx tree.inOrder (key w)) + 1 ≤ n) :
    ∃ t, seek.Runs s t (searchFee*(1+Nat.log 2 n)) s.size ∧ t.heap = s.heap ∧
      t.reg 1 = predWord tree.inOrder (key w) ∧ t.reg 29 = s.reg 0 ∧
      t.reg 24 = s.reg 24 ∧ t.reg 25 = s.reg 25 ∧ t.reg 28 = s.reg 28 := by
  have lk : s.heap.lookup w.cache = some (cached w) := by
    rw [eq,Finmap.lookup_union_right (fun m => dis _ m (Finmap.mem_of_lookup_eq_some cache))]
    exact cache
  let u := ((s.put 1 (s.reg 24)).put 29 (s.reg 0)).put 2 (.scalar (key w))
  have prep : (start.toRoutine 23).Runs s u 5 s.size := by
    have c : cached w 0 = .scalar (key w) := rfl
    exact (Step.sound _ _ (by simp +decide [start,Step.seqList,Step.exec,u,Store.put,ptr,lk,c])).1
  obtain ⟨t,a,i,one,ht,kt,da,ia⟩ := init_runs (s:=u) ctx eq ne l rfl
  let y := (t.put 26 (t.reg 5)).put 1 (t.reg 25)
  have cp : (other.toRoutine 23).Runs t y 3 t.size :=
    (Step.sound _ _ (by simp +decide [other,Step.seqList,Step.exec,y,Store.put])).1
  obtain ⟨z,b,j,two,hz,kz,db,ib⟩ := init_runs (s:=y) (i:=tree.inOrder.length-1)
    ctx (ht.trans eq) (by omega) ((kt 25 (by decide)).trans r) ia.hkey
  have near' : Nat.dist b (predIdx tree.inOrder (key w)) ≤ n ∨
      Nat.dist a (predIdx tree.inOrder (key w)) ≤ n := by
    unfold Nat.dist at *;omega
  obtain ⟨q,h,j',go,hq,kq,br,lim⟩ := race_runs ctx (hz.trans (ht.trans eq)) ib ia
    (kz 26 (by decide)) (by unfold Limit;omega) (by unfold Limit;omega) (by omega) near'
  obtain ⟨fin,down,ans⟩ := descend_runs (frame:=f) ctx br
  obtain ⟨v,tail,hv,rv,kv⟩ := bank (s:=q) (hq.trans (hz.trans (ht.trans eq))) down
  have full := Routine.seq_runs 23 prep (Routine.seq_runs 23 one (Routine.seq_runs 23 cp
    (Routine.seq_runs 23 two (Routine.seq_runs 23 go tail))))
  have he : t.heap = s.heap := ht
  have hz' : z.heap = s.heap := hz.trans he
  have hq' := hq.trans hz'
  refine ⟨v,full.mono ?_ ?_,hv.trans hq',?_,?_,?_,?_,?_⟩
  · have le := Nat.mul_le_mul_left C_search lim
    simp only [searchFee,Nat.mul_add,Nat.add_mul,mul_one,zero_add,Nat.sub_zero,
      Nat.mul_assoc,Nat.mul_left_comm roundFee 2,Nat.mul_comm roundFee 4] at le ⊢
    omega
  · change max s.size (max s.size (max t.size (max t.size (max z.size q.size)))) ≤ s.size
    simp [Store.size,he,hz',hq']
  · change (small v).reg rItem = _
    rwa [rv]
  all_goals rw [kv _ (by decide),kq _ (by decide) (by decide) (by decide),kz _ (by decide)]
  all_goals simp +decide [y,Store.put,kt,u]

end DCH.Unified.Merger.ColumnRay
