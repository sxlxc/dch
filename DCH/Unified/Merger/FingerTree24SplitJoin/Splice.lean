module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Match
public import DCH.Unified.Merger.FingerTree24SplitJoin.PairFinish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {A B : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a f : Rows} {g : Reg}

/-- The double links of an uncut pair already satisfy the final climb
invariant. Above the shorter root at most one level is nonempty. -/
theorem Cutting.linked (j : Cutting l m r 0 a f) : Joining l m r (min A B + 1) a f := by
  refine ⟨j.disj,j.keys,j.nd,j.sorted,j.left,j.right,j.mid,j.items,fun i _ => j.todo i (Nat.zero_le _),?_⟩
  intro i hi
  have d := j.todo i (Nat.zero_le _)
  have emp : DLLAt a [] := by intro k hk; simp at hk
  rcases (show A < i ∨ B < i by omega) with h | h
  · rw [l.levelAt_gt h,List.nil_append] at d
    exact ⟨by rwa [l.levelAt_gt h],d⟩
  · rw [r.levelAt_gt h,List.append_nil] at d
    exact ⟨d,by rwa [r.levelAt_gt h]⟩

def spliceLinked (shortLeft : Bool) : Prog24 :=
  Routine.seq rGuard ((matchStep shortLeft).toRoutine rGuard)
    (Routine.seq rGuard (orientStep.toRoutine rGuard) splitLoopRoutine)

def spliceCost := K_del * (orientStep.cost + 3 * K_split + 6)

theorem splice_charge {p q w : ℕ} (hw : w + K_split * q ≤ K_split * p + (3 * K_split + 1)) :
    3 + 1 + (orientStep.cost + 1 + w) + C_pot_split * q ≤ C_pot_split * p + spliceCost := by
  have le := Nat.mul_le_mul_left K_del hw
  have dw : w ≤ K_del * w := Nat.le_mul_of_pos_left _ (by unfold K_del; omega)
  have dz : orientStep.cost + 5 ≤ K_del * (orientStep.cost + 5) :=
    Nat.le_mul_of_pos_left _ (by unfold K_del; omega)
  unfold C_pot_split C_pot_join spliceCost
  simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_one] at le dz ⊢
  omega

/-- Splice a retained separator using the existing lower links. The only
loop is the upward overflow repair, paid from the shared degree credits. -/
theorem spliceLinked_runs {shortLeft : Bool} (order : if shortLeft then A ≤ B else B ≤ A)
    (j : Cutting l m r 0 a f)
    (gl : g rRoot = .ptr l.rootAddr) (gr : g reg4 = .ptr r.rootAddr)
    (gm : g reg6 = .ptr m.addr) (gn : g rNull = .nil) :
    ∃ t owned root phi work,
      (spliceLinked shortLeft).Runs ⟨g,a ∪ f⟩ t work (t.size + 1) ∧
      t.heap = owned ∪ f ∧ owned.Disjoint f ∧ t.reg rRoot = .ptr root ∧
      Tree24Model root (sequenceOf l m r) phi owned ∧
      work + C_pot_split * phi ≤ C_pot_split * (l.credit + r.credit) + spliceCost ∧
      (a ∪ f).keys.card ≤ t.size := by
  have linked := j.linked
  obtain ⟨g',L,U,read,sp⟩ := matchStep_exec (g := g) order linked gl gr gm gn
  have orient : ∃ t, orientStep.exec ⟨g',a ∪ f⟩ = some t ∧ Oriented l m r f t := by
    revert L U linked sp
    rcases le_or_gt B A with le | lt
    · rw [min_eq_right le]
      intro j' L U s'
      exact ⟨_,orient_right le L U j' s'⟩
    · rw [min_eq_left lt.le]
      intro j' L U s'
      exact orient_left lt L U j' s'
  obtain ⟨u,ex,h,H,ctx,v,w,c,inv,kc,cr⟩ := orient
  obtain ⟨t,owned,root,phi,k,tail,hh,hd,hr,_,_,_,hm,hw,_,bound⟩ :=
    splitLoopRoutine_runs _ _ _ _ _ _ _ _ inv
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
  refine ⟨t,owned,root,phi,_,full.mono le_rfl ?_,hh,hd,hr,hm,splice_charge hw,size⟩
  have az : (matchStep shortLeft).allocs = 0 := by cases shortLeft <;> rfl
  have ao : orientStep.allocs = 0 := rfl
  simp only [az,ao,Store.size] at size ⊢
  omega
