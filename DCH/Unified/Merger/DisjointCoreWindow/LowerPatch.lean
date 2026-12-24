module
public import DCH.Unified.Merger.DisjointCoreWindow.EarlyCandidates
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

open FingerTree24Mut (Step)

/-- Temporarily expose the pivot node as a one-element marking packet. The
original links are saved in registers 0 and 1. Definition caches stay intact. -/
def isolatePivot : Step 124 10 := .seqList [
  .copy 16 34,.read 16 3 0,.read 16 4 1,.const 2 2,.clear 3,.write 16 2 2,.write 16 4 3]

def isolatedRow (q : Row) := Function.update (lowerNode q) 4 .nil

def singlePatch (a : Anchors) : MarkList := [(a.pivot.node,(lowerLoc a.pivot).point)]

theorem isolatePivot_runs {q : Row} (ptr : s.reg (win 16) = .ptr a.pivot.node)
    (rd : s.heap.lookup a.pivot.node = some q) (px : q 0 = .scalar a.pivot.point.pt.1)
    (py : q 1 = .scalar a.pivot.point.pt.2) :
    ∃ t, ((isolatePivot.toRoutine 8).bank spare).Runs s t 13 s.size ∧
      t.heap = s.heap.insert a.pivot.node (isolatedRow q) ∧
      t.reg (win 0) = q 3 ∧ t.reg (win 1) = q 4 ∧
      (∀ i : Fin 124, 5 ≤ i.val → i ≠ 34 → t.reg (win i) = s.reg (win i)) ∧
      t.reg (win 34) = patchNextWord (singlePatch a) ∧
      PatchListRows t.heap (patchNextWord (singlePatch a)) (singlePatch a) := by
  let m := windowBank s
  let u := ((((m.put 34 (.ptr a.pivot.node)).put 0 (q 3)).put 1 (q 4)).put 2 (.scalar 2)).put 3 .nil
  let v : State := ⟨u.reg,s.heap.insert a.pivot.node (isolatedRow q)⟩
  have pos : m.reg 16 = .ptr a.pivot.node := ptr
  have heap : m.heap = s.heap := rfl
  have ev : isolatePivot.exec m = some v := by
    simp +decide [isolatePivot,Step.seqList,Step.exec,v,u,Store.put,pos,heap,rd,
      isolatedRow,lowerNode,Finmap.insert_insert]
  have run := (isolatePivot.toRoutine 8).bank_runs (s.extra (R:=124) (K:=spare))
    (Step.sound _ _ ev).1
  rw [show m.extend (s.extra (R:=124) (K:=spare)) = s from Store.extend_base _] at run
  refine ⟨_,run,rfl,rfl,rfl,?_,rfl,rfl,isolatedRow q,Finmap.lookup_insert _,px,py,rfl,rfl,
    trivial,by simp⟩
  intro i hi ne
  simp [Store.extend,win,v,u,Store.put,ne,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,show i ≠ 3 by omega,m,windowBank,Store.base]

theorem isolated_candidates {q : Row}
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (hp : t.heap = s.heap.insert a.pivot.node q)
    (keep : ∀ i : Fin 124, 5 ≤ i.val → i ≠ 34 → t.reg (win i) = s.reg (win i)) :
    CandStored t.heap (t.reg (win 45)) (choiceOf x lo) ∧
    CandStored t.heap (t.reg (win 46)) (choiceOf x a.pivot) ∧
    CandStored t.heap (t.reg (win 47)) (choiceOf x hi) := by
  obtain ⟨_,_,_,_,_,_,_,live,log,scrub,det,_⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have read {i} {row : Row} (ne : i ≠ a.pivot.node) (lk : w.lookup i = some row) :
      t.heap.lookup i = some row := by
    rw [hp,Finmap.lookup_insert_of_ne _ ne];exact st.heap.read lk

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
        exact Cut.tagged (read (fun e => off (e.symm ▸ node_key mp)) row)
      have ct : Scrubbing.tag x tab c.addr = some true := by simp [Scrubbing.tag,inCuts mem]
      obtain ⟨lane,off⟩ := tag_index_off live log (ct.trans_ne (by simp))
      obtain ⟨⟨_,_,_,post⟩,_⟩ := scrub.shortcut b c mem
      have lk := (det.same _ (fun e => off (.inl e)) (fun e => off (.inr e))).trans post
      exact ⟨rfl,_,_,_,_,_,read (fun e => lane (e.symm ▸ node_key mp)) lk,rfl,rfl,rfl,rfl,cache (.inl rfl),cache (.inr rfl)⟩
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
