module

public import DCH.Merger.SearchSpineLine
import Mathlib.Tactic

/-! The two archives tile one continuous line. Exchanging their roles preserves the ordered cell list, including the cursors of suspended joins. -/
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

theorem held_line (s : HeldSites tab p q) :
    Line p.point q.point ((tokens s).map ready) := by
  induction s with
  | done => exact .nil _
  | @step i j k cell _ ih =>
    exact Line.cons (ready (i.point,j.point,token cell,signal i,signal j)) cell.order.1 ih

def Cover (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) (xs : Tape) :=
  Line u.point w.point xs ∧ xs.Perm (path.slots++held other)

theorem cover (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    ∃xs,Cover path other xs := by
  induction path with
  | done => cases other; exact ⟨[],.nil _,List.Perm.refl _⟩
  | @step i j k cell tail ih =>
    cases cell with
    | forward i j arc data width =>
      cases other with
      | forward _ _ more =>
        obtain ⟨xs,line,valid⟩ := ih more
        let x : Slot := (i.point,j.point,numericToken arc.saved,signal i,signal j)
        exact ⟨x::xs,.cons x width line,valid.cons x⟩
    | reverse e f width neg =>
      cases other with
      | reverse _ _ i j low high cells more =>
        obtain ⟨xs,line,valid⟩ := ih more
        have leading : Line e.point f.point ((tokens cells).map ready) := by
          rw [←low,←high]
          exact held_line cells
        refine ⟨_,leading.append line,?_⟩
        simp only [Sites.slots,Cell.save,held,Opposite.blocks,flat_cons,List.map_append]
        exact (valid.append_left _).trans (List.perm_append_comm_assoc _ _ _)

theorem Cover.unique (one : Cover ss rev xs) (two : Cover ss rev ys) : xs=ys :=
  one.1.sorted.det two.1.sorted (one.2.trans two.2.symm)

theorem Cover.length (ok : Cover ss rev xs) : xs.length=count ss rev :=
  ok.2.length_eq.trans List.length_append

theorem Cover.swap {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (ok : Cover ss rev xs) (same : Exchange.Swapped ss rev next back) :
    Cover next back xs := by
  obtain ⟨ys,other⟩ := cover next back
  have perm := other.2
  rw [(swapped same).1,(swapped same).2] at perm
  have eq := ok.1.sorted.det other.1.sorted (ok.2.trans (List.perm_append_comm.trans perm.symm))
  exact eq.symm ▸ other

def Resident (g : Links.Store) (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :=
  ∃xs,Cover path other xs ∧ Links.Valid g xs

theorem Resident.turn {g : Links.Store} {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (resident : Resident g ss rev) (same : Exchange.Swapped ss rev next back) :
    Resident g next back := by
  obtain ⟨xs,line,thread⟩ := resident
  exact ⟨xs,line.swap same,thread⟩

end Spine
end DCH.Merger.ReversePatch
