module

public import DCH.Unified.Merger.FingerTree24SplitJoin.ChooseSide
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def install (side : Bool) := choose reg6
    (Routine.seq rGuard (absorb side) (closeLevel.toRoutine rGuard)) (absorb side)

def peelRound (side : Bool) := Routine.seq rGuard
  ((Step.seq park (peelRoot side)).toRoutine rGuard) (install side)

def roundCost := absorbCost + closeLevel.cost + park.cost +
  (peelRoot true).cost + (peelRoot false).cost + 8

def remaining {h : ℕ} (v : NTree h) := 3*h + slots v

theorem slots_le {h : ℕ} (v : NTree h) : slots v ≤ 3 := by cases h <;> exact v.hhi

theorem RootParts.less {h : ℕ} {v : NTree (h+1)} {side : Bool} (e : RootParts side v) :
    remaining e.rest < remaining v := by
  have := slots_le e.rest
  have := v.hlo
  unfold remaining
  change _ < 3*(h+1) + v.items.length
  rcases e.shape with h|⟨h,r⟩ <;> omega

variable {d : ℕ} {side : Bool} {l r : Wing} {m : Item} {a b f : Rows}
  {v : NTree (d+1)} {g : Reg}

theorem install_runs (e : RootParts side v) (sc : Scene d l v r m a) (ok : Selects v m side)
    (df : b.Disjoint f) (live : (l.band d false ++ e.band ++ r.band d true).Live b)
    (io : Parked l r m g) (gl : g rRoot = .ptr e.leftAddr)
    (gr : g rKey = .ptr e.rightAddr) (gm : g rItem = .ptr e.sep.addr) (gn : g rNull = .nil)
    (test : g reg6 = .nil ↔ e.height = d) :
    ∃ l' r' c u k, (install side).Runs ⟨g,b ∪ f⟩ ⟨u,c ∪ f⟩ k ((c ∪ f).keys.card + 1) ∧
      c.Disjoint f ∧ Active l' e.rest r' m c ∧ Cursor l' e.rest r' m u ∧
      contents l' e.rest r' = contents l v r ∧
      k + C_pot_split * credits l' e.rest r' ≤
        C_pot_split * credits l v r + absorbCost + closeLevel.cost + 2 := by
  obtain ⟨l',r',c,u,k,run,dc,next,cur,eq,cost⟩ :=
    absorb_runs e sc ok df live io gl gr gm gn
  have sz := run.input_size
  rcases e.shape with low|⟨high,_⟩
  · have same (H : ℕ) (t : NTree H) (et : H = d)
        (step : Scene d l' t r' m c) (cu : Cursor l' t r' m u) :
        ∃ z w, closeLevel.exec ⟨u,c ∪ f⟩ = some ⟨w,z ∪ f⟩ ∧ z.Disjoint f ∧ z.keys = c.keys ∧
          Active l' t r' m z ∧ Cursor l' t r' m w := by
      subst H
      obtain ⟨z,w,ex,cl,cu'⟩ := cu.close step dc
      exact ⟨z,w,ex,cl.disj,cl.keys,step.descend cl,cu'⟩
    obtain ⟨z,w,ex,dz,kz,act,cur'⟩ := same _ e.rest low next cur
    have tail := Routine.seq_runs rGuard run (closeLevel.sound rGuard ex).1
    have br := choose_yes (i := reg6) (absorb side) ((test.mpr low).trans gn.symm) tail
    refine ⟨l',r',z,w,_,br.mono le_rfl ?_,dz,act,cur',eq,by omega⟩
    have az : closeLevel.allocs = 0 := rfl
    simp only [Store.size,Finmap.keys_union,kz,az] at sz ⊢
    omega
  · have act : Active l' e.rest r' m c := by
      generalize e.rest = t at next ⊢
      generalize e.height = k at high t
      subst k
      exact next
    have ne : g reg6 ≠ g rNull := by rw [gn]; exact mt test.mp (by omega)
    have br := choose_no (i := reg6) (Routine.seq rGuard (absorb side) (closeLevel.toRoutine rGuard)) ne run
    exact ⟨l',r',c,u,_,br.mono le_rfl (max_le sz le_rfl),dc,act,cur,eq,by omega⟩

theorem peelRound_runs (side : Bool) (sc : Scene d l v r m a) (ok : Selects v m side)
    (df : a.Disjoint f) (io : Cursor l v r m g) :
    ∃ (H : ℕ) (t : NTree H) (l' r' : Wing) (c : Rows) (u : Reg) (k : ℕ),
      (peelRound side).Runs ⟨g,a ∪ f⟩ ⟨u,c ∪ f⟩ k (max (a ∪ f).keys.card ((c ∪ f).keys.card + 1)) ∧
      c.Disjoint f ∧ Active l' t r' m c ∧ Cursor l' t r' m u ∧
      contents l' t r' = contents l v r ∧ remaining t < remaining v ∧
      k + C_pot_split * credits l' t r' ≤ C_pot_split * credits l v r + roundCost := by
  obtain ⟨u,ex,sv,rt⟩ := park_exec (a := a ∪ f) io
  obtain ⟨e,b,w,peel,db,live,gl,gr,gm,gn,test⟩ := Band.peel side sc.live df rt
  obtain ⟨l',r',c,y,k,run,dc,act,cur,eq,cost⟩ :=
    install_runs e sc ok db live (sv.keep peel) gl gr gm gn test
  have full := Routine.seq_runs rGuard ((Step.seq park (peelRoot side)).sound rGuard
    (Step.exec_seq ex peel)).1 run
  refine ⟨_,e.rest,l',r',c,y,_,full.mono le_rfl ?_,dc,act,cur,eq,e.less,?_⟩
  · have az : (Step.seq park (peelRoot side)).allocs = 0 := by cases side <;> rfl
    simp [az,Store.size]
  · have le : (peelRoot side).cost ≤ (peelRoot true).cost + (peelRoot false).cost := by cases side <;> omega
    rw [Step.cost]; unfold roundCost; omega
