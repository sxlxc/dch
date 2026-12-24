module

public import DCH.Unified.Merger.FingerTree24SplitJoin.WingRegs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def startWing (side : Bool) : Step R 10 := if side then .skip else .copy reg4 rRoot

def extendWing (side : Bool) := choose (if side then reg4 else rRoot)
  ((startWing side).toRoutine rGuard) (spliceLinked side)

def beside {α : Type} [Append α] (side : Bool) (near far : α) := if side then far ++ near else near ++ far

variable {side : Bool} {d : ℕ} {a f : Rows} {g : Reg} {far : Band d} {p : NTree d} {w : Wing}

theorem extendWing_runs (df : a.Disjoint f)
    (live : (beside side (beside side (w.band d side) (Band.tree d p)) far).Live a)
    (tall : w.tall d) (gl : g rRoot = if side then .ptr p.rootAddr else w.root)
    (gr : g reg4 = if side then w.root else .ptr p.rootAddr) (gm : g reg6 = w.key)
    (gn : g rNull = .nil) :
    ∃ (H : ℕ) (t : NTree H) (b : Rows) (u : Reg) (k : ℕ),
      (extendWing side).Runs ⟨g,a ∪ f⟩ ⟨u,b ∪ f⟩ k ((b ∪ f).keys.card + 1) ∧
      b.Disjoint f ∧ (beside side (Band.tree d t) far).Live b ∧
      t.inOrder = beside side (w.items side) p.inOrder ∧ d ≤ H ∧
      u rRoot = .ptr t.rootAddr ∧ (∀ i, Pinned i → u i = g i) ∧
      k + C_pot_split * t.credit ≤ C_pot_split * (w.credit + p.credit) + spliceCost + 2 := by
  cases w with
  | empty =>
    have ex : ∃ u, (startWing side).exec ⟨g,a ∪ f⟩ = some ⟨u,a ∪ f⟩ ∧ u rRoot = .ptr p.rootAddr := by
      cases side
      · exact ⟨_,rfl,gr⟩
      · exact ⟨_,rfl,gl⟩
    obtain ⟨u,ex,rt⟩ := ex
    have eq : g (if side then reg4 else rRoot) = g rNull := by
      cases side
      · exact gl.trans gn.symm
      · exact gr.trans gn.symm
    have run := choose_yes (i := if side then reg4 else rRoot) (spliceLinked side)
      eq ((startWing side).sound rGuard ex).1
    refine ⟨d,p,a,u,_,run.mono le_rfl ?_,df,?_,?_,le_rfl,rt,?_,?_⟩
    · have az : (startWing side).allocs = 0 := by cases side <;> rfl
      simp [az,Store.size]
    · cases side <;> simpa [beside,Wing.band] using live
    · cases side <;> simp [beside,Wing.items]
    · intro i hi
      have ok : saves i (startWing side) = true := by
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> cases side <;> decide
      exact saves_reg ok ex
    · have co : (startWing side).cost ≤ 1 := by cases side <;> decide
      simp only [Wing.credit,Nat.zero_add]; omega
  | @full h v m =>
    change d ≤ h at tall
    cases side
    · have lv : (Band.empty d ++ Band.triple d v m p ++ far).Live a := by
        simpa [Band.triple,beside,Wing.band] using live
      obtain ⟨H,t,b,u,k,run,db,l,ord,lo,_,rt,keep,cost⟩ :=
        Band.splice (side := false) lv df (min_eq_right tall) tall gl gr gm gn
      have ne : g rRoot ≠ g rNull := by simp [gl,Wing.root,gn]
      have full := choose_no (i := rRoot) ((startWing false).toRoutine rGuard) ne run
      refine ⟨H,t,b,u,_,full.mono le_rfl (max_le run.input_size le_rfl),db,?_,ord,by omega,rt,keep,?_⟩
      · simpa [beside] using l
      · simp only [Wing.credit]; omega
    · have lv : (far ++ Band.triple d p m v ++ Band.empty d).Live a := by
        simpa [Band.triple,beside,Wing.band,Band.assoc] using live
      obtain ⟨H,t,b,u,k,run,db,l,ord,lo,_,rt,keep,cost⟩ :=
        Band.splice (side := true) lv df (min_eq_left tall) tall gl gr gm gn
      have ne : g reg4 ≠ g rNull := by simp [gr,Wing.root,gn]
      have full := choose_no (i := reg4) ((startWing true).toRoutine rGuard) ne run
      refine ⟨H,t,b,u,_,full.mono le_rfl (max_le run.input_size le_rfl),db,?_,?_,by omega,rt,keep,?_⟩
      · simpa [beside] using l
      · simpa [beside,Wing.items,atEnd,sequenceOf] using ord
      · rw [Wing.credit,Nat.add_comm v.credit]; omega
