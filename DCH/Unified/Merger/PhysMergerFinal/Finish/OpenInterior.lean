module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSplice
import Mathlib.Tactic

/-! The four possible combinations of open boundaries consume two old cells on each active side. -/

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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {S T U : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {l r : ℝ} {bs : List (SiteBand S T H)}
local notation "B" => SiteBand S T H

def Interior (U : Finset Point) (bs : List B) (p q : Option Point) : Prop :=
  (p = none ∧ q = none ∧ bs = []) ∨
    ∃ a b, p = some a ∧ q = some b ∧ SiteBand.Tiling U a.1 b.1 bs

private theorem closed_first (x : B) (p : Point) (no : x.leftCut = false) :
    bandTip false p (some x) = some p := by
  cases x with
  | ordinary => rfl
  | reversed a b => cases a <;> cases b <;> first | rfl | contradiction

private theorem closed_last (x : B) (p : Point) (no : x.rightCut = false) :
    bandTip true p (some x) = some p := by
  cases x with
  | ordinary => rfl
  | reversed a b => cases a <;> cases b <;> first | rfl | contradiction

private theorem tiling_next {x : B} (t : SiteBand.Tiling U l r (x :: bs)) :
    l = x.lo ∧ x.Sound U ∧ x.lo < x.hi ∧ SiteBand.Tiling U x.hi r bs := by
  cases t
  exact ⟨rfl,by assumption,by assumption,by assumption⟩

private theorem drop_right (q : Point) (t : SiteBand.Tiling U l q.1 bs)
    (closed : ∀ b ∈ bs, b.leftCut = false ∧ (b.rightCut = true → b.hi = q.1)) :
    ∃ z, bandTip true q bs.getLast? = some z ∧
      SiteBand.Tiling U l z.1 (bs.filter fun a => !a.fringe) := by
  induction bs generalizing l with
  | nil =>
    have rev : l = q.1 := by cases t; rfl
    rw [rev]
    exact ⟨q,rfl,.nil _⟩
  | cons x xs ih =>
    obtain ⟨rfl,ok,w,rest⟩ := tiling_next t
    obtain ⟨no,end_⟩ := closed _ List.mem_cons_self
    cases xs with
    | nil =>
      by_cases c : x.rightCut = true
      · cases x with
        | ordinary => contradiction
        | reversed a b =>
          cases a with
          | cut => contradiction
          | equality e =>
            cases b with
            | equality => contradiction
            | cut => exact ⟨e.point,rfl,.nil _⟩
      refine ⟨q,closed_last _ _ (Bool.eq_false_iff.mpr c),?_⟩
      rw [List.filter_cons,ite_eq_left (by simp [SiteBand.fringe,no,c])]
      exact t
    | cons y ys =>
      obtain ⟨z,last,now⟩ := ih rest (fun _ m => closed _ (.tail _ m))
      obtain ⟨_,le,mid,hi⟩ := rest.restrictions y List.mem_cons_self
      have c : x.rightCut ≠ true := fun h => (le.trans_lt mid).ne (le_antisymm
        (le.trans mid.le) (hi.trans_eq (end_ h).symm))
      refine ⟨z,?_,?_⟩
      · exact last
      rw [List.filter_cons,ite_eq_left (by simp [SiteBand.fringe,no,c])]
      exact .cons x ok w now

theorem interior (p q : Point) (clean : SiteBand.Fused U p.1 q.1 bs) :
    Interior U (bs.filter fun a => !a.fringe) (bandTip false p bs.head?) (bandTip true q bs.getLast?) := by
  cases bs with
  | nil => exact .inr ⟨p,q,rfl,rfl,clean.tiling⟩
  | cons x xs =>
    obtain ⟨first,ok,w,rest⟩ := tiling_next clean.tiling
    have tail : ∀ b ∈ xs, b.leftCut = false ∧ (b.rightCut = true → b.hi = q.1) := by
      intro b mb
      have h := clean.ends _ (.tail _ mb)
      have le := (rest.restrictions _ mb).2.1
      exact ⟨Bool.eq_false_iff.mpr (fun c => (w.trans_le le).ne (first.symm.trans (h.1 c).symm)),h.2⟩
    cases c : x.leftCut with
    | false =>
      obtain ⟨z,e,t⟩ := drop_right q clean.tiling (List.forall_mem_cons.mpr
        ⟨⟨c,(clean.ends _ List.mem_cons_self).2⟩,tail⟩)
      exact .inr ⟨p,z,closed_first _ _ c,e,t⟩
    | true =>
      cases x with
      | ordinary => contradiction
      | reversed a b =>
        cases a with
        | equality => contradiction
        | cut =>
          cases b with
          | cut =>
            have eq := (clean.ends _ List.mem_cons_self).2 rfl
            have nil : xs = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro y m
              obtain ⟨_,le,mid,hi⟩ := rest.restrictions _ m
              exact (le.trans_lt mid).not_ge (hi.trans_eq eq.symm)
            subst xs
            exact .inl ⟨rfl,rfl,rfl⟩
          | equality e =>
            obtain ⟨z,last,t⟩ := drop_right q rest tail
            refine .inr ⟨e.point,z,rfl,?_,?_⟩
            · cases xs <;> exact last
            exact t

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
