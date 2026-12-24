module
public import DCH.Unified.Merger.DisjointCoreWindow.DetectCache
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

def detectCache : Routine R_win 10 := (detect.toRoutine 8).bank spare

theorem detectCache_runs {k : Heap}
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (marked : EarlyOwners x a lo hi xs s y) (part : Split y.heap w k)
    (nil : y.reg (win 8) = .nil)
    (model : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi t)
    (edit : PerturbedEdit I K b p xs J G false) :
    ∃ z, detectCache.Runs y z 17 y.size ∧ z.heap = y.heap ∧
      (∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → z.reg (win i) = y.reg (win i)) ∧
      (z.reg (win 6) = .nil ↔ ¬ Uses x a) ∧
      z.reg (markBank centerAliveReg) = y.reg (markBank centerAliveReg) := by
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  obtain ⟨τ,⟨_,tst,_⟩,step,_⟩ := ((splice_geometry model edit).and edit.geometry).exists
  obtain ⟨u,data,back⟩ := st.stage.readback.2
  have same (j : Fin 89) : (detailBank y).reg j = u.reg j :=
    (marked.keep (Fin.natAdd 35 j) (by simp;omega) (by simp [Fin.ext_iff];omega)).trans
      ((st.regs (Fin.natAdd 35 j) (by simp;omega)).trans (congrFun back j))
  have get (q) (m : q ∈ [lo,a.pivot,hi]) (i : Fin 124) (port : y.reg (win i) = optPtr q.shortcut) :
      EndRead (windowBank y) x q i := by
    refine ⟨port,?_⟩
    intro c e
    have mem : c ∈ x.cuts b := by
      rw [← lane_side live.graph (tst.lane m)];exact List.mem_of_find?_eq_some e
    have ct : Scrubbing.tag x tab c.addr = some true := by simp [Scrubbing.tag,inCuts mem]
    obtain ⟨_,off⟩ := tag_index_off live log (ct.trans_ne (by simp))
    obtain ⟨⟨_,_,_,post⟩,_⟩ := idx.shortcut b c mem
    exact ⟨_,part.read ((det.same _ (fun e => off (.inl e)) (fun e => off (.inr e))).trans post),
      rfl,rfl⟩
  have left := get lo (by simp) 45 ((same 10).trans data.neighborhood.left.1)
  have right := get hi (by simp) 47 ((same 12).trans data.neighborhood.right.1)
  obtain ⟨z,ev,hp,keep,iff⟩ := detect_exec live.graph st.pivot.1 part
    ((marked.keep 16 (by decide) (by decide)).trans st.nodes.1) nil
    (inAll (tst.lane (by simp))) (inAll (tst.lane (by simp))) left right
    (uses_iff tst live.graph step.legal)
  have run := (detect.toRoutine 8).bank_runs (y.extra (R:=124) (K:=spare))
    (FingerTree24Mut.Step.sound _ _ ev).1
  rw [show (windowBank y).extend (y.extra (R:=124) (K:=spare)) = y from Store.extend_base _] at run
  refine ⟨_,run,hp,?_,?_,?_⟩
  · intro i m;simp only [Store.extend,win,Fin.addCases_left];exact keep i m
  · simpa [Store.extend,win] using iff
  change (z.extend (y.extra (R:=124) (K:=spare))).reg (Fin.natAdd 124 (Fin.castLE mark_room centerAliveReg)) = _
  simp only [Store.extend,Fin.addCases_right]
  rfl

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
