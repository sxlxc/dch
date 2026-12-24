module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneAttempt
import Mathlib.Tactic

/-! Locator rows after committing the new shortcut tips and detaching the displaced hull point. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


open Stationary (Tried Assessed)
open Shorten (Place)
open Excursion (release)
open Slab (clearWord retiredMark)
variable {ls rs : Tip.Register} {k dst : Heap}

theorem release_both (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (mv : v ∈ job.data.lane d)
    (west : Assessed job false ls) (east : Assessed job true rs)
    (left : Tried job false g ⟨ls,k⟩) (right : Tried job true k ⟨rs,dst⟩)
    (rd : g.lookup v.addr = some row)
    (flag : row 7 = clearWord (toRetire b d ls rs) (optPtr v.shortcut) ∨ row 7 = .scalar 1) :
    ∃ s, dst.lookup v.addr = some s ∧ (∀ j, j ≠ 7 → s j = row j) ∧
      (s 7 = optPtr (DisjointCoreCreate.Relabel.loc (Excursion.tags ls rs) v).shortcut ∨ s 7 = .scalar 1) := by
  rcases Stationary.one_hit old west east with miss|miss
  · have same : k = g := left.2.2.1 miss
    have eq : toRetire b d ls rs = retire b d (rs 5) := by
      cases hv : rs 5 <;> simp [toRetire,retire,Tip.picked,hv,west.miss miss]
    rw [eq] at flag
    obtain ⟨_,lk,inv,h⟩ := release_word actual edit mv east right (same.symm ▸ rd) flag
    refine ⟨_,lk,inv,?_⟩
    have off : ¬release ls v := by simp [release,miss]
    simpa [DisjointCoreCreate.Relabel.loc,Excursion.tags,off,apply_ite optPtr] using h
  have same : dst = k := right.2.2.1 miss
  have eq : toRetire b d ls rs = retire b d (ls 5) := by
    cases hv : ls 5 <;> simp [toRetire,retire,Tip.picked,hv,east.miss miss]
  rw [eq] at flag
  obtain ⟨_,lk,inv,h⟩ := release_word actual edit mv west left rd flag
  refine ⟨_,same.symm ▸ lk,inv,?_⟩
  have off : ¬release rs v := by simp [release,miss]
  simpa [DisjointCoreCreate.Relabel.loc,Excursion.tags,off,apply_ite optPtr] using h

theorem base_locator (a' : Body q c)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.lane d) (rd : job.ext.lookup v.addr = some row)
    (mark : row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1) :
    ∃ m, a'.run.base.lookup v.addr = some m ∧ (∀ j, j ≠ 7 → m j = row j) ∧
      m 7 = row 7 := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  have n := inAll mv
  obtain ⟨m,lm,inv⟩ := ctx.batch.path_after actual edit wl er a'.run.rebuilt n _ rd
  obtain ⟨_,lk,h⟩ := ctx.batch.mark_after actual edit wl er a'.run.rebuilt
    q.selected.choice.west_ q.selected.choice.east_ mv rd mark
  cases Option.some.inj (lm.symm.trans lk)
  refine ⟨_,(a'.run.scrubbed.lanes actual edit n).1.trans lm,inv,?_⟩
  rw [h]
  have empty : toRetire b d q.selected.ls q.selected.rs = [] := by
    simp [toRetire,Tip.picked,q.selected.choice.lo.nil,q.selected.choice.hi.nil]
  cases val : row 7 <;> simp [empty,clearWord,retiredMark]

theorem Replayed.locator_clean (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b)
    (mv : v ∈ job.data.lane d) (rd : job.ext.lookup v.addr = some row)
    (mark : row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1) :
    ∃ s, a'.dst.lookup v.addr = some s ∧
      (∀ j, j ≠ 7 → s j = if (flip = true ∧ v.addr = u p) ∧ (j = 8 ∨ j = 9) then .nil else row j) ∧
      s 7 = row 7 := by
  obtain ⟨l,r,left,right,eq⟩ := a'.shorten_exact actual edit old
  obtain ⟨n,lm,inv,changed⟩ := a'.base_locator actual edit mv rd mark
  have le : l = a'.join.t.heap := left.same
  have re : r = l := right.same
  have ln := (replay.still actual edit (inAll mv) (.inl rfl)).trans lm
  rw [eq,re,le]
  generalize a'.join.t.heap = heap at ln ⊢
  by_cases h : flip = true ∧ v.addr = u p
  · have same := h.2
    refine ⟨Function.update (Function.update n 8 Word.nil) 9 Word.nil,?_,?_,by simpa +decide using changed⟩
    · rw [h.1,←same,detached_row ln]
    intro j ne
    by_cases one : j = 8
    · subst j;simp +decide [same,h.1]
    by_cases two : j = 9
    · subst j;simp [same,h.1]
    simp [one,two,inv j ne]
  rw [detached_off (fun fl eq => h ⟨fl,eq⟩)]
  exact ⟨_,ln,fun j ne => by rw [ite_eq_right (fun f => h f.1)];exact inv j ne,
    changed⟩

theorem Replayed.locator_tag (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b)
    (mv : v ∈ job.data.lane d) (rd : job.ext.lookup v.addr = some row)
    (mark : row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1) :
    ∃ s, a'.dst.lookup v.addr = some s ∧ s 7 = row 7 := by
  obtain ⟨s,lk,_,eq⟩ := replay.locator_clean actual edit old mv rd mark
  exact ⟨s,lk,eq⟩

theorem Replayed.locator (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b)
    (mv : v ∈ job.data.lane d) (rd : job.ext.lookup v.addr = some row)
    (mark : row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1) :
    ∃ s, a'.dst.lookup v.addr = some s ∧
      (∀ j, j ≠ 7 → s j = if (flip = true ∧ v.addr = u p) ∧ (j = 8 ∨ j = 9) then .nil else row j) ∧
      (s 7 = optPtr (DisjointCoreCreate.Relabel.loc (Excursion.tags q.selected.ls q.selected.rs) v).shortcut ∨ s 7 = .scalar 1) := by
  obtain ⟨s,lk,inv,eq⟩ := replay.locator_clean actual edit old mv rd mark
  refine ⟨s,lk,inv,?_⟩
  rw [eq,Excursion.keep q.selected.choice.lo q.selected.choice.hi]
  exact mark

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
