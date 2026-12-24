module

public import DCH.Incremental.PublishEndpoints
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Commit the cut by publishing the pivot and relinking both surviving
endpoints, with a uniform logarithmic allowance for all three edits. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine RBTree RBNode Columns.TreeMachine
open scoped Classical

def heightLimit (n : ℕ) := 2*(n+4).log2+1

theorem height_limit {read : Word → Nbr} {t : NativeTree} {n : ℕ} (wf : (contents read t).WF order)
    (cap : (contents read t).size≤n+3) : t.depth+1≤heightLimit n := by
  have d := wf.depth_bound
  rw [WriteMachine.contents_depth] at d
  have lg := (Nat.le_log2 (show n+4≠0 by omega)).mpr ((Nat.log2_self_le (show (contents read t).size+1≠0 by omega)).trans
    (show (contents read t).size+1≤n+4 by omega))
  unfold heightLimit;omega

theorem single_write_bound (t : Incremental.Tree) (wf : t.WF order) (v : Nbr) :
    (write t v).1.WF order ∧ (write t v).1.size≤t.size+1 := by
  have ok := (write_spec wf v).1
  refine ⟨ok,?_⟩
  rw [←card_keys ok,write_keys wf,←card_keys wf];exact Finset.card_insert_le ..

def applyPatches : Routine 26 4 := .seq 0 putPivot (.seq 0 (putEnd true) (putEnd false))
def patchRate := 3*insertionRate+136

theorem applyPatches_runs {ids read t} (s : Work) (p : Point) (l r : Option Nbr) (sep : disjointEnds l r)
    (chain : Chain s.heap ids read t) (wf : (contents read t).WF order) (n : ℕ) (cap : (contents read t).size≤n)
    (root_ : s.reg 20=root t) (x : s.reg 24=.scalar p.1) (y : s.reg 25=.scalar p.2)
    (left : Handle ids read (s.reg 21) l) (right : Handle ids read (s.reg 22) r) :
    ∃ u w js g,applyPatches.Runs s u (patchRate*heightLimit n) (s.size+6) ∧
      u.reg 20=root w ∧ Change s.heap ids read t u.heap js g w ∧ contents g w=(writeMany (patches p l r) (contents read t)).1 ∧
      js.card ≤ ids.card+3 := by
  obtain ⟨b,t₁,i₁,g₁,r₁,ptr₁,c₁,v₁,n₁,k₁,p₁⟩ := putPivot_runs s p l r chain root_ x y left right
  have left₁ : Handle i₁ g₁ (b.reg 21) l := (k₁ 21 (by decide) (by decide)) ▸ c₁.handle left
  obtain ⟨d,t₂,i₂,g₂,r₂,ptr₂,c₂,v₂,n₂,k₂⟩ := putEnd_runs b p true l c₁.chain ptr₁ left₁ p₁.link
  have kept : d.reg 22=s.reg 22 := (k₂ 22 (by decide)).trans (k₁ 22 (by decide) (by decide))
  have right₂ : Handle i₂ g₂ (d.reg 22) r := kept ▸ (c₁.trans c₂).handle right
  have pv : Handle i₂ g₂ (d.reg 23) (some (pivot p l r)) := (k₂ 23 (by decide)) ▸ c₂.handle p₁
  obtain ⟨u,w,js,g,r₃,root',c₃,v₃,n₃,_⟩ := putEnd_runs d p false r c₂.chain ptr₂ right₂ pv.link
  have whole := Routine.seq_runs 0 r₁ (Routine.seq_runs 0 r₂ r₃)
  obtain ⟨wf₁,sz₁⟩ := single_write_bound _ wf (pivot p l r)
  rw [←v₁] at wf₁ sz₁
  obtain ⟨wf₂,sz₂⟩ := patchTree_bound _ p true l wf₁
  rw [←v₂] at wf₂ sz₂
  have h := Nat.mul_le_mul_left insertionRate (height_limit wf (show (contents read t).size≤n+3 by omega))
  have h₁ := Nat.mul_le_mul_left insertionRate (height_limit wf₁ (show (contents g₁ t₁).size≤n+3 by omega))
  have h₂ := Nat.mul_le_mul_left insertionRate (height_limit wf₂ (show (contents g₂ t₂).size≤n+3 by omega))
  have pos : 1≤heightLimit n := by unfold heightLimit;omega
  have sb := r₁.output_size
  have sd := r₂.output_size
  refine ⟨u,w,js,g,whole.mono ?_ ?_,root',(c₁.trans c₂).trans c₃,?_,by omega⟩
  · unfold patchRate;nlinarith
  · omega
  · rw [v₃,v₂,v₁,patch_sequence _ _ _ _ sep]

end DCH.Incremental.NeighborPayload
