module

public import DCH.Merger.SearchSpineCover
import Mathlib.Tactic

/-! Each pair of consecutive cells shares the same signal. Thus
retaining a prefix or suffix of cells also retains the signal seen at
its boundary, even if an adjacent cell is replaced. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing

inductive Track : Signal → Signal → Tape → Prop
  | nil (α : Signal) : Track α α []
  | cons (x : Slot) {β : Signal} {xs : Tape} (tail : Track x.2.2.2.2 β xs) :
      Track x.2.2.2.1 β (x::xs)

variable {α β γ : Signal}

theorem Track.append (p : Track α β xs) (q : Track β γ ys) : Track α γ (xs++ys) := by
  induction p with
  | nil => exact q
  | cons x _ ih => exact .cons x (ih q)

theorem Track.split (p : Track α γ (xs++ys)) : ∃β, Track α β xs ∧ Track β γ ys := by
  induction xs generalizing α with
  | nil => exact ⟨α,.nil _,p⟩
  | cons x xs ih =>
    cases p with
    | cons _ tail =>
      obtain ⟨β,one,two⟩ := ih tail
      exact ⟨β,.cons x one,two⟩

theorem Track.starts (p : Track α γ xs) (q : Track β γ xs) : α=β := by
  cases p <;> cases q <;> rfl

theorem Track.ends (p : Track α β xs) (q : Track α γ xs) : β=γ := by
  induction p with
  | nil => cases q; rfl
  | cons x _ ih =>
    generalize x.2.2.2.1 = α at q
    cases q with | cons _ tail => exact ih tail

theorem held_track (s : HeldSites tab p q) :
    Track (signal p) (signal q) ((tokens s).map ready) := by
  induction s with
  | done => exact .nil _
  | @step i j k cell _ ih =>
    exact Track.cons (ready (i.point,j.point,token cell,signal i,signal j)) ih

theorem tracked (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    ∃xs,Cover path other xs ∧ Track (signal u) (signal w) xs := by
  induction path with
  | done => cases other; exact ⟨[],⟨.nil _,List.Perm.refl _⟩,.nil _⟩
  | @step i j k cell tail ih =>
    cases cell with
    | forward i j arc data width =>
      cases other with
      | forward _ _ more =>
        obtain ⟨xs,⟨line,valid⟩,labels⟩ := ih more
        let x : Slot := (i.point,j.point,numericToken arc.saved,signal i,signal j)
        exact ⟨x::xs,⟨.cons x width line,valid.cons x⟩,.cons x labels⟩
    | reverse e f width neg =>
      cases other with
      | reverse _ _ i j low high cells more =>
        obtain ⟨xs,⟨line,valid⟩,labels⟩ := ih more
        have leading : Line e.point f.point ((tokens cells).map ready) := by
          rw [←low,←high]
          exact held_line cells
        have both : Track (signal (.equality e)) (signal (.equality f)) ((tokens cells).map ready) := by
          simpa only [signal,low,high] using held_track cells
        refine ⟨_,⟨leading.append line,?_⟩,both.append labels⟩
        simp only [Sites.slots,Cell.save,held,Opposite.blocks,flat_cons,List.map_append]
        exact (valid.append_left _).trans (List.perm_append_comm_assoc _ _ _)

theorem Cover.track (cv : Cover ss rev xs) : Track (signal u) (signal w) xs := by
  obtain ⟨ys,ok,labels⟩ := tracked ss rev
  exact cv.unique ok ▸ labels

theorem Line.starts (p : Line a c xs) (q : Line b c xs) : a=b := by
  cases p <;> cases q <;> rfl

theorem Line.ends (p : Line a b xs) (q : Line a c xs) : b=c := by
  induction p with
  | nil => cases q; rfl
  | cons x _ _ ih =>
    generalize x.1 = a at q
    cases q with | cons _ _ tail => exact ih tail

theorem Line.same_start (line : Line a b xs) (one : x∈xs) (two : y∈xs)
    (same : x.1=y.1) : x=y := by
  induction line with
  | nil => cases one
  | cons s width tail ih =>
    rcases List.mem_cons.mp one with h|m <;> rcases List.mem_cons.mp two with eq|t
    · exact h.trans eq.symm
    · subst x
      exact (width.not_ge ((tail.bounds t).1.trans_eq (congrArg Prod.fst same.symm))).elim
    · subst y
      exact (width.not_ge ((tail.bounds m).1.trans_eq (congrArg Prod.fst same))).elim
    · exact ih m t

theorem Line.same_end (line : Line a b xs) (one : x∈xs) (two : y∈xs)
    (same : x.2.1=y.2.1) : x=y := by
  induction line with
  | nil => cases one
  | cons s _ tail ih =>
    rcases List.mem_cons.mp one with h|m <;> rcases List.mem_cons.mp two with eq|t
    · exact h.trans eq.symm
    · subst x
      obtain ⟨lo,lt,_⟩ := tail.bounds t
      exact ((lo.trans_lt lt).ne (congrArg Prod.fst same)).elim
    · subst y
      obtain ⟨lo,lt,_⟩ := tail.bounds m
      exact ((lo.trans_lt lt).ne (congrArg Prod.fst same.symm)).elim
    · exact ih m t

end Spine
end DCH.Merger.ReversePatch
