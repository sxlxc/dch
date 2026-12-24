module

public import DCH.Unified.Merger.FingerTree24SplitJoin.PeelRound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def checkChild : Step R 10 := .read rRoot child0Field reg10
def pickRound := Routine.branch (.less reg11 reg12) (peelRound false) (peelRound true)
def innerRound := Routine.seq rGuard (compareFirst.toRoutine rGuard)
  (Routine.seq rGuard pickRound (checkChild.toRoutine rGuard))

def splitPeak (xs : List Item) (f : Rows) := f.keys.card + 2*xs.length + 1

variable {h d : ℕ} {v : NTree h} {l r : Wing} {m : Item} {a f : Rows} {g : Reg}

theorem Active.card (act : Active l v r m a) (df : a.Disjoint f) :
    (a ∪ f).keys.card + 1 ≤ splitPeak (contents l v r) f := by
  have sz : a.keys.card ≤ 2 * (contents l v r).length := by
    cases h with
    | zero =>
      change Bottom l v r m a at act
      rw [act.owned.keys,List.toFinset_card_of_nodup act.owned.nd]
      simpa only [forest_items] using (forest 0 l v r).size
    | succ h =>
      change Scene h l v r m a at act
      simpa only [forest_items] using act.live.card
  rw [rows_union_card df,splitPeak]; omega

theorem Active.check (act : Active l v r m a) (io : Cursor l v r m g) :
    ∃ u, checkChild.exec ⟨g,a ∪ f⟩ = some ⟨u,a ∪ f⟩ ∧ Cursor l v r m u ∧
      (u reg10 = u rNull ↔ h = 0) := by
  have ns : v.NodesStored a v.rootAddr := by
    cases h with
    | zero => exact (show Bottom l v r m a from act).owned.stored.1.2.1
    | succ h => exact (show Scene h l v r m a from act).live.stored.1.2.1
  have child : ∃ row, a.lookup v.rootAddr = some row ∧ (row child0Field = .nil ↔ h = 0) := by
    cases h with
    | zero =>
      obtain ⟨⟨row,hl,_,c0,_⟩,_⟩ := ns
      exact ⟨row,hl,iff_of_true c0 rfl⟩
    | succ h =>
      obtain ⟨⟨row,hl,_,c0,_⟩,_⟩ := ns
      have pos : 0 < v.children.length := by rw [v.hlen]; omega
      exact ⟨row,hl,by simp [c0,List.getElem?_eq_getElem pos,optPtr]⟩
  obtain ⟨row,hl,eq⟩ := child
  refine ⟨_,Step.exec_read rRoot child0Field reg10 (s := ⟨g,a ∪ f⟩) io.root (lookup_union_owned hl),
    ⟨io.root,io.pivot,io.left,io.lkey,io.right,io.rkey,io.nil⟩,?_⟩
  change row child0Field = g rNull ↔ _
  rw [io.nil,eq]

def innerCost := roundCost + 16

theorem innerRound_runs {v : NTree (d+1)} (sc : Scene d l v r m a)
    (df : a.Disjoint f) (io : Cursor l v r m g) :
    ∃ (H : ℕ) (t : NTree H) (l' r' : Wing) (b : Rows) (u : Reg) (k : ℕ),
      innerRound.Runs ⟨g,a ∪ f⟩ ⟨u,b ∪ f⟩ k (splitPeak (contents l v r) f) ∧
      b.Disjoint f ∧ Active l' t r' m b ∧ Cursor l' t r' m u ∧ (u reg10 = u rNull ↔ H = 0) ∧
      contents l' t r' = contents l v r ∧ remaining t < remaining v ∧
      k + 2 + C_pot_split * credits l' t r' ≤ C_pot_split * credits l v r + innerCost := by
  obtain ⟨z,side,ex,cur,ok,test⟩ := compareFirst_exec (f := f) sc io
  obtain ⟨H,t,l',r',b,w,k,run,db,act,cw,order,le,cost⟩ := peelRound_runs side sc ok df cur
  have br := Routine.branch_runs (P := peelRound false) (Q := peelRound true) test
    (show (if !side then peelRound false else peelRound true).Runs ⟨z,a ∪ f⟩ ⟨w,b ∪ f⟩ k
      (max (a ∪ f).keys.card ((b ∪ f).keys.card + 1)) from by
        rw [show (if !side then peelRound false else peelRound true) = peelRound side by cases side <;> rfl]
        exact run)
  obtain ⟨u,check,cu,flag⟩ := act.check (f := f) cw
  have full := Routine.seq_runs rGuard (compareFirst.sound rGuard ex).1
    (Routine.seq_runs rGuard br (checkChild.sound rGuard check).1)
  refine ⟨H,t,l',r',b,u,_,full.mono le_rfl ?_,db,act,cu,flag,order,le,?_⟩
  · have si := Active.card (v := v) (l := l) (r := r) (m := m) sc df
    have so := act.card db
    rw [order] at so
    have az : compareFirst.allocs = 0 := rfl
    have al : checkChild.allocs = 0 := rfl
    simp only [Store.size,az,al]; omega
  · have co : compareFirst.cost = 5 := rfl
    have ct : checkChild.cost = 1 := rfl
    rw [co,ct,innerCost]; omega
