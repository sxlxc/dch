module
public import DCH.Unified.Merger.DisjointCoreWindow.EarlyPacket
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

theorem early_stored
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (idx : Indexed D xs a.pivot.side s.heap (mainBank t))
    (keep : ∀ j : Fin 124, 16 ≤ j.val → j ≠ 34 → t.reg (win j) = s.reg (win j)) :
    CandStored t.heap (t.reg (win 45)) (choiceOf x lo) ∧
    CandStored t.heap (t.reg (win 46)) (choiceOf x a.pivot) ∧
    CandStored t.heap (t.reg (win 47)) (choiceOf x hi) := by
  obtain ⟨_,_,_,_,_,_,_,live,log,scrub,det,_⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,rows,_,index⟩ := idx
  obtain ⟨base,sp,_⟩ := index.frame rows
  have read {i} {row : Row} (lk : w.lookup i = some row) : t.heap.lookup i = some row := by
    change (mainBank t).heap.lookup i = _
    have e : (mainBank t).heap = base ∪ s.heap := sp.eq
    rw [e];exact TieBookWrapper.rightRead sp.sep (st.heap.read lk)
  have at_ (z) (m : z ∈ [lo,a.pivot,hi]) (key : Word) (port : key = optPtr z.shortcut) :
      CandStored t.heap key (choiceOf x z) := by
    have mz := anchor_lane prep.near m
    rw [port,← choice_word live.graph (inAll mz)]
    unfold choiceOf
    cases e : linkedCut x z with
    | none => rfl
    | some c =>
      have mem : c ∈ x.cuts b := by
        rw [← lane_side live.graph mz];exact List.mem_of_find?_eq_some e
      have cache {u : Loc} (e : u = c.left ∨ u = c.right) : TaggedPointRow t.heap u.cache u.point := by
        obtain ⟨row,off,_⟩ := detached_point live log scrub det mem e
        exact Cut.tagged (read row)
      have ct : Scrubbing.tag x tab c.addr = some true := by simp [Scrubbing.tag,inCuts mem]
      obtain ⟨_,off⟩ := tag_index_off live log (ct.trans_ne (by simp))
      obtain ⟨⟨_,_,_,post⟩,_⟩ := scrub.shortcut b c mem
      have lk := (det.same _ (fun e => off (.inl e)) (fun e => off (.inr e))).trans post
      exact ⟨rfl,_,_,_,_,_,read lk,rfl,rfl,rfl,rfl,cache (.inl rfl),cache (.inr rfl)⟩
  obtain ⟨z,data,back⟩ := st.stage.readback.2
  have same (j : Fin 89) : (detailBank s).reg j = z.reg j :=
    (st.regs (Fin.natAdd 35 j) (by simp;omega)).trans (congrFun back j)
  exact ⟨at_ _ (by simp) _ ((keep 45 (by decide) (by decide)).trans
      ((same 10).trans data.neighborhood.left.1)),
    at_ _ (by simp) _ ((keep 46 (by decide) (by decide)).trans
      ((same 11).trans data.neighborhood.center.1)),
    at_ _ (by simp) _ ((keep 47 (by decide) (by decide)).trans
      ((same 12).trans data.neighborhood.right.1))⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
