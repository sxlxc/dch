module

public import DCH.Merger.TieRelease
import Mathlib.Tactic

/-! Derive the public result for the very list returned by the internal merger. This accounts for the single owner-change message when the pivot survives, including an empty public report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical

namespace Book

open Cslib.Algorithms.Lean
variable {w : Book} {name refs next : Point → ℕ} {U V : Set Point} {p q : Point}
  {i j : ℕ} {xs : List Point}

variable {I Y : Inputs} {d : Bool} {L : List Point} {get : ℕ → TimeM ℕ Point}
local notation "after_" => I.replace d p L
local notation "newly_" => Inputs.report I (I.replace d p L)
local notation "fresh_" => extend w.next name (Inputs.report I (I.replace d p L))

structure Released (w : Book) (name next : Point → ℕ) (I Y : Inputs)
    (out : TimeM ℕ (Book × List ℕ)) : Prop where
  valid : Issued out.ret.1 (scope Y) (extend w.next name (I.report Y)) next
  report : out.ret.2=(I.report Y).map (extend w.next name (I.report Y))
  counter : out.ret.1.next=w.next+(I.report Y).length
  time : out.time≤24*(I.report Y).length+23

theorem restore (ok : Issued w (scope I) name refs) (edit : LegalReplace I d p L)
    (kept : ∀q∈I.visible,q≠p → next q=refs q)
    (payload : ∀q∈(after_).visible,(get (next q)).ret=q ∧ (get (next q)).time=6)
    (m : p∈(after_).points) :
    Released w name next I after_ (release get w (name p) p [next p]) := by
  obtain ⟨_,same,report⟩ := edit.retained_coordinate m
  have pm := edit.exposed
  obtain ⟨val,t⟩ := payload p (same.symm ▸ pm)
  have sent := ok.redirect (mem_scope.mpr pm) (next:=next)
    (fun q h => kept q (mem_scope.mp h))
  have change : scope after_=scope I := by rw [scope,scope,same]
  constructor <;> simp only [release,test,TimeM.ret_bind,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick,
    TimeM.ret_pure,t,val,↓reduceIte,change,report,extend,List.map_nil,List.length_nil,Nat.add_zero]
  · exact sent
  · rfl
  · decide

theorem publish (ok : Issued w (scope I) name refs) (edit : LegalReplace I d p L)
    (kept : ∀q∈I.visible,q≠p → next q=refs q)
    (payload : ∀q∈(after_).visible,(get (next q)).ret=q ∧ (get (next q)).time=6)
    (gone : p∉(after_).points) :
    Released w name next I after_ (release get w (name p) p ((newly_).map next)) := by
  have listen (q) (m : q∈newly_) := payload q (List.mem_filter.mp m).1
  have no : p∉newly_ := fun m => gone (visible_point (List.mem_filter.mp m).1)
  obtain ⟨val,t⟩ := test_absent p no listen
  have sent := ok.erase (mem_scope.mpr edit.exposed) (next:=next)
    (fun q h => kept q (mem_scope.mp h))
  have clean (q : Point) (m : q∈newly_) : q∉scope I\{p} :=
    fun h => of_decide_eq_true (List.mem_filter.mp m).2 (mem_scope.mp h.1)
  obtain ⟨valid,order,count,work⟩ := emit_spec sent clean (report_nodup ..) listen
  rw [difference edit gone] at valid
  constructor <;> simp only [release,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,val]
  · exact valid
  · exact order
  · exact count
  · omega

theorem same_name (m : p∈I.visible) :
    extend w.next name (I.report Y) p=name p :=
  untouched (xs:=I.report Y) (p:=p) (fun h => of_decide_eq_true (List.mem_filter.mp h).2 m) _ _

end Book

end DCH.Merger.Tie
