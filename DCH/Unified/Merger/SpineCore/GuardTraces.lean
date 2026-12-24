module
public import DCH.Unified.Merger.SpineCore.GuardWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}

variable {seg pre post : List SiteData} {rows : List (Bool × SiteData)}

theorem tiles_of (ord : Ordered x c) (sub : seg ⊆ spine x)
    (it : Interval c y bound seg) : Axis.Tiles c y bound seg := by
  induction it with
  | done => exact .nil
  | step start _ ih =>
    exact .cons start (start.symm.trans_lt (ord.width _ (sub List.mem_cons_self)))
      (ih fun _ m => sub (.tail _ m))

theorem from_pivot (m : Model τ A I x c) (one : S = Stu A (!b)) (two : V = Stu A b)
    (cut : spine x = pre ++ (seg ++ post)) (len : seg.length ≤ 24)
    (it : Interval c w.faces.p.point.1 w.faces.q.point.1 seg)
    (mark : ∀ u ∈ seg, Tests w A b c u) (mz : z ∈ spine x)
    (pos : v.old.1 ∈ Ico (c.lo z) (c.hi z)) :
    Trace x τ A b false false l 25 (.ptr z.addr) (head (seg ++ post)) ∧
    Trace x τ A b false true r 25 (.ptr z.addr) (head post) := by
  have mem : z ∈ seg := by
    by_contra bad
    have ext : z ∈ pre ++ post := by rw [cut] at mz;simpa [bad] using mz
    rcases it.exterior (w.faces.left.trans w.faces.right) m.shape.order cut ext with h|h
    · exact (w.faces.left.trans pos.2).not_ge h
    exact w.faces.right.not_ge (h.trans pos.1)
  have tiles := tiles_of m.shape.order (by intro i h;simp [cut,h]) it
  obtain ⟨us,vs,rfl⟩ := List.append_of_mem mem
  simp only [List.length_append,List.length_cons] at len
  have path : spine x = pre ++ ((us++[z]) ++ (vs ++ post)) := by simpa using cut
  have left := walk_left (w:=w) m one two path (by simp;omega)
    (fun u h => Cross.first_eq tiles u (by cases us <;> simpa using h))
    (fun u h => mark _ (by simpa using (List.mem_append_left vs h))) (by simp)
  rw [←List.append_assoc pre,back_single,List.append_assoc,List.singleton_append] at left
  have last (u) (h : u ∈ (z::vs).getLast?) : c.hi u = w.faces.q.point.1 :=
    Cross.last_eq tiles u (by simpa [List.getLast?_append] using h)
  have right := walk_right (w:=w) m one two (pre:=pre++us) (post:=post) (seg:=z::vs)
    (by simpa using cut) (by simp;omega) last
    (fun u h => mark _ (List.mem_append_right _ h)) (by simp)
  exact ⟨by simpa using left,right⟩

open PhysMergerStep
theorem both_traces (m : Model τ A I x c) (one : S = Stu A (!b)) (two : V = Stu A b)
    {win : History.Guarded τ S V T (x.family τ b) (x.family τ (!b))
      (History.plain x (!b)) (History.plain x b) v l r own}
    (sharp : Sharp win) (slab : Slab x b c win rows)
    (cut : spine x = pre ++ (rows.map Prod.snd ++ post))
    (mz : z ∈ spine x) (pos : v.old.1 ∈ Ico (c.lo z) (c.hi z)) :
    Trace x τ A b false false l 25 (.ptr z.addr) (head (rows.map Prod.snd ++ post)) ∧
    Trace x τ A b false true r 25 (.ptr z.addr) (head post) := by
  subst S V
  have bw := m.shape.bounds (!b)
  rw [Bool.not_not] at bw
  refine from_pivot (w:=win) m rfl rfl cut (by simpa using slab.size.2) slab.tiles
    (marks sharp rfl rfl (m.shape.bounds b) bw win.faces.part.live le_rfl le_rfl
      (List.Subset.refl _) ?_ ?_ slab.aligned) mz pos
  · obtain ⟨_,_,eq⟩ := slab.forward
    rw [eq];intro i h;simp [h]
  obtain ⟨_,_,eq⟩ := slab.backward
  rw [eq];intro i h;simp [h]

end Seek

end DCH.Unified.Merger.SpineCore
