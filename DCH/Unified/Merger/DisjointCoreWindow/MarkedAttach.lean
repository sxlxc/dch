module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedReplacement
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

open TaggedLane SymbolicApply
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {xs : List Point} {s t : Store R_win 10} {x : Data}
  {h f : Heap} {lo hi : Loc} {a : Anchors} {u : IncidentRec} {old : InitLane.Wide}

def markAndLink : Routine R_win 10 := .seq (win 8) markLocators (finishLaneRoutine false)

structure MarkedLink (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (s t : Store R_win 10) (u : IncidentRec) (h f : Heap) : Prop where
  keys : t.heap.keys = s.heap.keys
  keep : ∀ i : Fin 124, 8 ≤ i.val → t.reg (win i) = s.reg (win i)
  result : ∃ k, ∃ vs : List Loc, ∃ e,
    let marked := vs.map (assigned x lo a.pivot hi)
    Joined h (stripped a u h) k (remaining x a.pivot) marked lo hi e ∧
    marked.map Loc.point = packet false a.pivot.side xs ∧
    Split t.heap (linked (k ∪ stripped a u h) (pins lo) (pins hi) e) f ∧
    t.reg (markBank centerAliveReg) = .scalar (if flag x a lo hi (payload marked) then 1 else 0)

structure LinkReady (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (t : Store R_win 10) (f : Heap) : Prop where
  result : ∃ k, ∃ vs : List Loc, ∃ e, let marked := vs.map (assigned x lo a.pivot hi)
    Split t.heap k f ∧ marked.map Loc.point = packet false a.pivot.side xs ∧
    Tagged k marked (fun _ _ => none) ∧ Assets k marked ∧
    (∀ v ∈ marked, ∀ w ∈ marked, v.node ≠ w.addr) ∧
    Ends (mainBank t) k (marked.map Loc.addr) (marked.map Loc.node) e ∧
    (mainBank t).reg 8 = .nil ∧
    t.reg (markBank centerAliveReg) = .scalar (if flag x a lo hi (payload marked) then 1 else 0)

theorem linkMarked_runs (mark : LinkReady x a lo hi xs t (stripped a u h ∪ f))
    (prior : Remnant h (stripped a u h) (remaining x a.pivot))
    (dis : (stripped a u h).Disjoint f)
    (ml : lo ∈ remaining x a.pivot) (mr : hi ∈ remaining x a.pivot)
    (src : (pins lo).atPorts (mainBank t) 22 17) (dst : (pins hi).atPorts (mainBank t) 23 18) :
    ∃ z, (finishLaneRoutine false).Runs t z 20 t.size ∧ MarkedLink x a lo hi xs t z u h f := by
  obtain ⟨k,vs,e,sp,pts,path,assets,apart,ends,nil,flag⟩ := mark.result
  let ys := vs.map (assigned x lo a.pivot hi)
  have joined : Joined h (stripped a u h) k (remaining x a.pivot) ys lo hi e :=
    ⟨prior,assets,path,apart,(rows_disjoint_union_right.mp sp.sep).1,ml,mr,caps ends⟩
  have frame : Split (mainBank t).heap (k ∪ stripped a u h) f :=
    ⟨sp.eq.trans Finmap.union_assoc.symm,
      rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp sp.sep).2,dis⟩⟩
  have inc {p : Pair} (m : p.live (stripped a u h)) : p.live (k ∪ stripped a u h) :=
    ⟨Finmap.mem_union.mpr (.inr m.1),Finmap.mem_union.mpr (.inr m.2)⟩
  obtain ⟨z,run,out,keep⟩ := linkPacket_runs frame (fun _ m => Finmap.mem_union.mpr (.inl m))
    ends nil (inc (joined.old_pins ml)) (inc (joined.old_pins mr))
    src dst
  let extra := (detailBank t).reg
  have first := (finishLane false).bank_runs extra run
  rw [show (mainBank t).extend extra = windowBank t from Store.extend_base (R:=35) (K:=89) _] at first
  let ext := t.extra (R:=124) (K:=spare)
  have call := ((finishLane false).bank 89).bank_runs ext first
  rw [show (windowBank t).extend ext = t from Store.extend_base _] at call
  refine ⟨_,call,?_,?_,k,vs,e,joined,pts,out,?_⟩
  · change z.heap.keys = _
    have eq : (mainBank t).heap.keys = t.heap.keys := rfl
    rw [← eq,frame.eq,out.eq]
    simp only [Finmap.keys_union,linked_keys]
  · intro i hi
    change ((z.extend extra).extend ext).reg (Fin.castAdd spare i) = (windowBank t).reg i
    simp only [Store.extend,Fin.addCases_left]
    induction i using Fin.addCases (m:=35) (n:=89) with
    | left i =>
      rw [Fin.addCases_left]
      exact keep i (by simp at hi;omega) (by simp at hi;omega)
    | right i => rw [Fin.addCases_right];rfl
  change ((z.extend extra).extend ext).reg (Fin.natAdd 124 (Fin.castLE mark_room centerAliveReg)) = _
  simp only [Store.extend,Fin.addCases_right]
  exact flag

theorem markAndLink_runs (made : Replaced D xs a u h f old (mainBank s))
    (prior : Remnant h (stripped a u h) (remaining x a.pivot))
    (dis : (stripped a u h).Disjoint f)
    (ml : lo ∈ remaining x a.pivot) (mr : hi ∈ remaining x a.pivot)
    (src : (pins lo).atPorts (mainBank s) 22 17) (dst : (pins hi).atPorts (mainBank s) 23 18)
    (left : CandStored s.heap (s.reg (win 45)) (choiceOf x lo))
    (mid : CandStored s.heap (s.reg (win 46)) (choiceOf x a.pivot))
    (right : CandStored s.heap (s.reg (win 47)) (choiceOf x hi)) :
    ∃ z, markAndLink.Runs s z (56 + xs.length * (112 + 3 * predClock polyOrient)) s.size ∧
      MarkedLink x a lo hi xs s z u h f := by
  obtain ⟨t,one,mark⟩ := markReplacement_runs made left mid right
  obtain ⟨k,vs,e,sp,_,_,ok⟩ := mark.result
  obtain ⟨z,two,out⟩ := linkMarked_runs (t:=t) (xs:=xs) ⟨k,vs,e,sp,ok⟩ prior dis ml mr
    ⟨(mark.keep 22 (by decide)).trans src.1,(mark.keep 17 (by decide)).trans src.2⟩
    ⟨(mark.keep 23 (by decide)).trans dst.1,(mark.keep 18 (by decide)).trans dst.2⟩
  exact ⟨z,(Routine.seq_runs (win 8) one two).mono (by omega)
    (max_le le_rfl one.output_size),out.keys.trans mark.keys,
    fun i hi => (out.keep i hi).trans (mark.keep i (.inr (by omega))),out.result⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
