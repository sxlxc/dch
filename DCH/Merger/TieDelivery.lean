module

public import DCH.Merger.TieReport
import Mathlib.Tactic

/-! Relate the visible locator at entry, the intermediate caller of the patch, and the locator published on return. Extra internal reports are singleton changes of owner at the pivot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

local notation "after_" => I.replace d p L
local notation "mid_" => prepare I H d p
local notation "last_" => retire (prepare I H d p) d p
local notation "before_" => Coding.paint C H I
local notation "during_" => Coding.paint C (prepare I H d p) I
local notation "return_" => Coding.paint C (retire (prepare I H d p) d p) (I.replace d p L)

theorem retain_leader (edit : LegalReplace I d p L) (shown : q∈I.visible) (ne : q≠p)
    (same : q∈K ↔ q∈H) : leader after_ K q=leader I H q := by
  have left : q∈(after_).left ↔ q∈I.left := holds edit shown ne false
  have right : q∈(after_).right ↔ q∈I.right := holds edit shown ne true
  simp only [leader,left,right,same]

theorem Coding.prepared (C : Coding R) (q : Point) (ne : q≠p) :
    C.top I mid_ q=C.top I H q := by
  simp only [top,Function.comp_apply,key,leader,mark,prepare_other ne]
  rfl

theorem Coding.returned (C : Coding R) (edit : LegalReplace I d p L)
    (q : Point) (shown : q∈I.visible) (ne : q≠p) :
    C.top after_ last_ q=C.top I mid_ q := by
  have eq := retain_leader edit shown ne (H:=mid_) (K:=last_) (retire_other ne)
  simp only [top,Function.comp_apply,key,eq,mark,retire_other ne]

theorem Coding.promotion (C : Coding R) (ok : Flags I H) (sub : I.points⊆R)
    (guard : Guarded I) (legal : LegalReplace I d p L) (diff : leader I H p≠d) :
    (C.paint H I).report (C.paint mid_ I)=[C.top I mid_ p] :=
  C.report_same sub sub guard guard legal.exposed rfl
    (by rw [ok.target legal.present];exact diff) (fun q _ ne => C.prepared q ne)

theorem Coding.delivery (C : Coding R) (ok : Flags I H) (valid : I.Legal)
    (sub : I.points⊆R) (guard : Guarded I) (legal : LegalReplace I d p L)
    (next : (after_).points⊆R) (other : Guarded after_) (gone : p∉L) :
    (C.paint mid_ I).report (C.paint last_ after_)=
      if p∈(after_).points then [C.top after_ last_ p]
      else (I.report after_).map (C.top after_ last_) := by
  split
  · rename_i remains
    have diff : leader I mid_ p≠leader after_ last_ p := by
      rw [ok.target legal.present]
      intro e
      have owner := leader_mem last_ remains
      rw [←e] at owner
      exact erased valid legal gone owner
    exact C.report_same sub next guard other legal.exposed (legal.retained_coordinate remains).2.1
      diff (C.returned (H:=H) legal)
  · rename_i absent
    exact C.report_gone sub next guard other (fun m => absent (visible_point m)) (C.returned (H:=H) legal)

theorem Coding.delivered_length (C : Coding R) (ok : Flags I H) (valid : I.Legal)
    (sub : I.points⊆R) (guard : Guarded I) (legal : LegalReplace I d p L)
    (next : (after_).points⊆R) (other : Guarded after_) (gone : p∉L) :
    ((C.paint mid_ I).report (C.paint last_ after_)).length≤1+(I.report after_).length := by
  rw [C.delivery ok valid sub guard legal next other gone]
  split <;> simp

end DCH.Merger.Tie
