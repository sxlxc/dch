module

public import DCH.Merger.Machine.ReplaceUniformReplay
public import DCH.Merger.Machine.ReplaceUniformProjection
import Mathlib.Tactic

/-! Creation and an arbitrary legal history, including repeated calls on either side. Any further eventual condition on the interpretation may be intersected with the replay statement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open Filter
open Specialized (Setting)
open PaperReplace.Extended (Request finish budget)
open scoped Classical

local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))

variable {I : Inputs} {M : Meter} {out : CallResult (State Online.scale)}
local notation "first_" => Tie.Book.first I
variable {cs : List Request} {z : State Online.scale} {last : LocatorTable} {es : List Entry}

def Actual (M : Meter) (s : Setting) (I : Inputs) (cs : List Request) (start : Entry)
    (es : List Entry) (z : Concrete s) (last : Point → ℕ) :=
  ∃r,(Specialized.ops s).create I.left I.right r ∧ Specialized.Created s I r ∧
    receipt M s 0 r 0=start ∧ Replay M s I r.state (Tie.Book.first I) cs z last es

theorem realization (legal : I.Legal) (build : (ops M).create I.left I.right out)
    (trace : Walk M I out.state (table out.state first_) cs z last es) :
    ∀ᶠ s in arena_, ∃m : s∈z.support, Actual M s I cs (record M 0 out) es
      (z.view s m) last.locate ∧ (z.view s m).phi+M.extra s (z.view s m)=potential M z := by
  filter_upwards [trace.replay,extra_eq M out.state,extra_eq M z] with s replay initial final
  obtain ⟨a,m,played⟩ := replay
  obtain ⟨_,before⟩ := initial
  obtain ⟨_,after⟩ := final
  obtain ⟨domain,call⟩ := build s a
  have first := receipt_eq (out:=out) 0 0 a before
  refine ⟨m,⟨_,call,Specialized.create_correct domain legal call,first,played⟩,?_⟩
  rw [after,(z.uniform s m).1]
  rfl

theorem sequence (M : Meter) (legal : I.Legal) (safe : Legal I cs) :
    ∃start z last es, (ops M).create I.left I.right start ∧
      start.output=I.visible.map first_ ∧ start.peak≤rate M*(1+I.left.length+I.right.length) ∧
      Walk M I start.state (table start.state first_) cs z last es ∧
      Rep z (finish I cs) last ∧ es.length=cs.length ∧
      start.time+ticks es+potential M z≤rate M*(1+I.left.length+I.right.length+budget I cs) ∧
      ∀ᶠ s in arena_, ∃m : s∈z.support, Actual M s I cs (record M 0 start) es
        (z.view s m) last.locate ∧ (z.view s m).phi+M.extra s (z.view s m)=potential M z := by
  obtain ⟨start,build⟩ := (spec M).create_total I legal
  obtain ⟨ok,order,paid,peak⟩ := create_correct legal build
  obtain ⟨z,last,es,trace⟩ := walk M ok safe
  obtain ⟨valid,extent,bound⟩ := trace.paid
  refine ⟨start,z,last,es,build,order,peak,trace,valid,extent,?_,realization legal build trace⟩
  rw [Nat.mul_add (rate M) (1+I.left.length+I.right.length)]
  omega

theorem finite_sequence (M : Meter) (legal : I.Legal) (safe : Legal I cs) :
    ∃s start es z last, Actual M s I cs start es z last ∧ es.length=cs.length ∧
      Specialized.rep s z (finish I cs) last ∧
      start.time+ticks es+(z.phi+M.extra s z)≤rate M*(1+I.left.length+I.right.length+budget I cs) := by
  obtain ⟨_,z,_,_,_,_,_,_,ok,extent,paid,each⟩ := sequence M legal safe
  obtain ⟨s,m,events,same⟩ := each.exists
  exact ⟨s,_,_,_,_,events,extent,(ok.members s m).2,same.symm ▸ paid⟩

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
