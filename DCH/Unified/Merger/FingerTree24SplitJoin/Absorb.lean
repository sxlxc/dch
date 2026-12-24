module

public import DCH.Unified.Merger.FingerTree24SplitJoin.WingOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def absorb (side : Bool) := Routine.seq rGuard ((pack side).toRoutine rGuard)
  (Routine.seq rGuard (extendWing side) ((unpack side).toRoutine rGuard))

def absorbCost := spliceCost + 40 + 2*C_pot_split

variable {d : ℕ} {side : Bool} {l r : Wing} {m : Item} {a b f : Rows}
  {v : NTree (d+1)} {g : Reg}

theorem absorb_runs (e : RootParts side v) (sc : Scene d l v r m a) (ok : Selects v m side)
    (df : b.Disjoint f) (live : (l.band d false ++ e.band ++ r.band d true).Live b)
    (io : Parked l r m g) (gl : g rRoot = .ptr e.leftAddr)
    (gr : g rKey = .ptr e.rightAddr) (gm : g rItem = .ptr e.sep.addr) (gn : g rNull = .nil) :
    ∃ l' r' c u k, (absorb side).Runs ⟨g,b ∪ f⟩ ⟨u,c ∪ f⟩ k ((c ∪ f).keys.card + 1) ∧
      c.Disjoint f ∧ Scene d l' e.rest r' m c ∧ Cursor l' e.rest r' m u ∧
      contents l' e.rest r' = contents l v r ∧
      k + C_pot_split * credits l' e.rest r' ≤ C_pot_split * credits l v r + absorbCost := by
  obtain ⟨w,ex,p,wl,wr,wk⟩ := pack_exec (a := b ∪ f) e io gl gr gm gn
  rw [e.reassoc] at live
  have tall : (chosen side l r).tall d := by cases side; exact sc.left; exact sc.right
  have wl' : w rRoot = if side then .ptr e.piece.rootAddr else (chosen side l r).root := by
    cases side <;> exact wl
  have wr' : w reg4 = if side then (chosen side l r).root else .ptr e.piece.rootAddr := by
    cases side <;> exact wr
  have wk' : w reg6 = (chosen side l r).key := by cases side <;> exact wk
  obtain ⟨H,t,c,y,k,run,dc,lc,ord,le,rt,keep,cost⟩ :=
    extendWing_runs df live tall wl' wr' wk' p.nil
  have py := p.keep e keep ((keep _ (by simp [Pinned])).trans p.nil)
  obtain ⟨u,ret,cur⟩ := unpack_exec (a := c ∪ f) e py rt
  rw [e.regroup] at lc
  have full := Routine.seq_runs rGuard ((pack side).sound rGuard ex).1
    (Routine.seq_runs rGuard run ((unpack side).sound rGuard ret).1)
  have eq := e.progress ord
  have bounds := e.bounds ord sc ok
  refine ⟨e.newL l t,e.newR r t,c,u,_,full.mono le_rfl ?_,dc,
    ⟨lc,?_,?_,bounds.1,bounds.2,by rw [eq]; exact sc.pivot⟩,cur,eq,?_⟩
  · have az : (pack side).allocs = 0 ∧ (unpack side).allocs = 0 := by cases side <;> exact ⟨rfl,rfl⟩
    have sz := run.input_size
    simp only [az.1,az.2,Store.size] at sz ⊢
    omega
  · cases side; exact le; exact sc.left
  · cases side; exact sc.right; exact le
  · have co : (pack side).cost + (unpack side).cost ≤ 34 := by cases side <;> decide
    have cr := Nat.mul_le_mul_left C_pot_split e.credit
    unfold absorbCost credits
    cases side <;> simp only [RootParts.newL,RootParts.newR,chosen,Bool.false_eq_true,↓reduceIte,
      Wing.credit,Nat.mul_add,Nat.mul_comm 2 C_pot_split] at cost cr ⊢ <;> omega
