module

public import DCH.Merger.Machine.ReplaceUniformSpec
import Mathlib.Tactic

/-! Recover the specialized Replace call underlying any admitted measured
execution at every setting in its returned support. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open Specialized (Setting)
open scoped Classical

/-- The specialized call starts at the actual prior view. Its manager, report
and peak are the projections of the result. Its clock plus the measured work
is the entire public charge. -/
structure Projected (M : Meter) (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (loc : LocatorTable) (w : State Online.scale) (out : CallResult (State Online.scale))
    (s : Setting) (a : s∈w.support) (b : s∈out.state.support)
    (r : CallResult (Concrete s)) (k : ℕ) : Prop where
  domain : I.points⊆s.domain
  fresh : L.toFinset⊆s.domain
  after : (I.replace d p L).points⊆s.domain
  valid : Specialized.rep s (w.view s a) I loc.locate
  read : (Specialized.ops s).read (w.view s a) (loc.locate p)=some p
  run : (Specialized.ops s).replace (w.view s a) d (loc.locate p) L r
  added : M.added s (w.view s a) d (loc.locate p) L r k
  post : Specialized.Returned s (w.view s a) I (I.replace d p L) loc.locate L r
  state : r.state=out.state.view s b
  output : r.output=out.output
  time : r.time+k=out.time
  peak : r.peak+k=out.peak
  paid : k+extra M out.state≤extra M w+M.rate*(1+L.length+r.output.length)
  work : r.time+k+potential M out.state≤potential M w+rate M*(1+L.length+r.output.length)

variable {M : Meter} {I : Inputs} {d : Bool} {p : Point} {L : List Point}
  {w : State Online.scale} {loc : LocatorTable} {out : CallResult (State Online.scale)}

/-- All interpretations of the call have the same additional clock. -/
theorem project_all (ready : Rep w I loc) (edit : LegalReplace I d p L)
    (run : (ops M).replace w d (loc.locate p) L out) :
    ∃k,∀s,∀b : s∈out.state.support,∃a : s∈w.support,∃r,
      Projected M I d p L loc w out s a b r k := by
  have work := (replace_correct ready edit run).2.2.2.1
  obtain ⟨raw,k,exec,rfl⟩ := run
  have cost := measured ready edit exec
  refine ⟨k,fun s b => ?_⟩
  obtain ⟨fresh,a,call,added⟩ := exec s b
  obtain ⟨domain,valid⟩ := ready.members s a
  have now := fits (d:=d) (p:=p) domain fresh
  have post := Specialized.replace_correct domain now ready.legal valid edit call
  exact ⟨a,project raw s b,domain,fresh,now,valid,(Specialized.read domain valid edit.exposed).1,
    call,added,post,rfl,rfl,rfl,rfl,cost,work⟩

theorem project_replace {s : Setting} (ready : Rep w I loc) (edit : LegalReplace I d p L)
    (run : (ops M).replace w d (loc.locate p) L out) (b : s∈out.state.support) :
    ∃a : s∈w.support,∃r k,Projected M I d p L loc w out s a b r k := by
  obtain ⟨k,all⟩ := project_all ready edit run
  obtain ⟨a,r,checked⟩ := all s b
  exact ⟨a,r,k,checked⟩

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
