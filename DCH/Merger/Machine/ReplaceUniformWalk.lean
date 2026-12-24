module

public import DCH.Merger.Machine.ReplaceUniformSpec
import Mathlib.Tactic

/-! A mixed sequence of measured replacements. A receipt records the total work, including the additional measured part, and the combined potential after that very call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open PaperReplace.Extended (Request finish budget)
open scoped Classical

variable {I : Inputs} {w : State Online.scale} {loc : LocatorTable} {M : Meter}
variable {cs : List Request} {z : State Online.scale} {last : LocatorTable} {es : List Entry}

def record (M : Meter) (i : ℕ) (r : CallResult (State Online.scale)) : Entry :=
  ⟨i,r.output,r.time,r.peak,potential M r.state,r.state.volume⟩

inductive Walk (M : Meter) : Inputs → State Online.scale → LocatorTable → List Request →
    State Online.scale → LocatorTable → List Entry → Prop where
  | nil {I : Inputs} {w : State Online.scale} {loc : LocatorTable}
      (ready : Rep w I loc) : Walk M I w loc [] w loc []
  | cons {I : Inputs} {w : State Online.scale} {loc : LocatorTable} {c : Request}
      {r : CallResult (State Online.scale)} {cs : List Request} {z : State Online.scale}
      {last : LocatorTable} {es : List Entry}
      (ready : Rep w I loc) (edit : LegalReplace I c.side c.pivot c.fresh)
      (run : (ops M).replace w c.side (loc.locate c.pivot) c.fresh r)
      (tail : Walk M (c.apply I) r.state (successor w loc I (c.apply I) r.state) cs z last es) :
      Walk M I w loc (c::cs) z last (record M (loc.locate c.pivot) r::es)

theorem walk (M : Meter) (ready : Rep w I loc) (legal : Legal I cs) :
    ∃z last es,Walk M I w loc cs z last es := by
  induction cs generalizing I w loc with
  | nil => exact ⟨_,_,_,.nil ready⟩
  | cons c cs ih =>
    obtain ⟨edit,later⟩ := legal
    obtain ⟨r,run⟩ := replace_total M ready edit
    obtain ⟨_,_,_,tail⟩ := ih (replace_correct ready edit run).1 later
    exact ⟨_,_,_,.cons ready edit run tail⟩

theorem Walk.paid (trace : Walk M I w loc cs z last es) :
    Rep z (finish I cs) last ∧ es.length=cs.length ∧
      ticks es+potential M z≤potential M w+rate M*budget I cs := by
  induction trace with
  | nil ready => exact ⟨ready,rfl,by simp [ticks,budget]⟩
  | @cons I w loc c r cs z last es ready edit run _ ih =>
    obtain ⟨_,order,_,cost,_⟩ := replace_correct ready edit run
    rw [order,List.length_map] at cost
    refine ⟨ih.1,congrArg Nat.succ ih.2.1,?_⟩
    change r.time+ticks es+potential M z≤_
    rw [budget,Nat.mul_add,Request.size]
    have tail := ih.2.2
    change r.time+potential M r.state≤potential M w+
      rate M*(1+c.fresh.length+(I.report (c.apply I)).length) at cost
    omega

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
