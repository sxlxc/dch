module

public import DCH.Merger.Machine.ScanPivotDynamicSpec
import Mathlib.Tactic

/-! A single finite interpretation suffices for the whole client history. Each step consumes the previous manager and books and retains the same clock, output list and peak as the public call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic Filter
open Specialized (Setting)
variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k t : ℕ} {ans : CallResult (Concrete s)} {loc : LocatorTable}
  {r : CallResult (State Online.scale)}
local notation "J" => I.replace d p L
local notation "report_" => Inputs.report I (I.replace d p L)
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))
local notation "before_" => 1+I.left.length+I.right.length
local notation "during_" => 1+I.left.length+I.right.length+L.length
variable {w z : ResidentState} {out : CallResult ResidentState} {peak_ time added : ℕ}
local notation "newNames_" => Tie.Book.extend (State.serial w.base) (LocatorTable.locate loc)
  (Inputs.report I (I.replace d p L))
local notation "first_" => Tie.Book.first I

open PaperReplace.Extended (Request finish budget)
variable {cs : List Extended.Request} {rs : List (CallResult ResidentState)} {last : LocatorTable}

inductive History : Inputs → ResidentState → LocatorTable → List Extended.Request →
    List (CallResult ResidentState) → ResidentState → LocatorTable → Prop
  | nil {I : Inputs} {w : ResidentState} {loc : LocatorTable} (ok : represented w I loc) : History I w loc [] [] w loc
  | cons {I : Inputs} {w : ResidentState} {loc : LocatorTable} {c : Extended.Request} {r : CallResult ResidentState} {cs : List Extended.Request} {rs : List (CallResult ResidentState)}
      {z : ResidentState} {last : LocatorTable}
      (ok : represented w I loc) (edit : LegalReplace I c.side c.pivot c.fresh)
      (run : ops.replace w c.side (loc.locate c.pivot) c.fresh r)
      (tail : History (c.apply I) r.state (successor w.base loc I (c.apply I) r.state.base)
        cs rs z last) : History I w loc (c::cs) (r::rs) z last

theorem history (ready : represented w I loc) (legal : Symbolic.Legal I cs) :
    ∃rs z last,History I w loc cs rs z last := by
  induction cs generalizing I w loc with
  | nil => exact ⟨_,_,_,.nil ready⟩
  | cons c cs ih =>
    obtain ⟨edit,later⟩ := legal
    obtain ⟨r,run⟩ := replace_total ready edit
    obtain ⟨_,_,_,tail⟩ := ih (replace_correct ready edit run).1 later
    exact ⟨_,_,_,.cons ready edit run tail⟩

theorem History.paid (trace : History I w loc cs rs z last) :
    represented z (Extended.finish I cs) last ∧ rs.length=cs.length ∧
      (rs.map CallResult.time).sum+potential z≤potential w+rate*budget I cs := by
  induction trace with
  | nil ready => exact ⟨ready,rfl,by simp [budget]⟩
  | @cons I w loc c r cs rs z last ready edit run _ ih =>
    obtain ⟨_,order,_,cost,_⟩ := replace_correct ready edit run
    rw [order,List.length_map] at cost
    refine ⟨ih.1,congrArg Nat.succ ih.2.1,?_⟩
    rw [List.map_cons,List.sum_cons,budget,Nat.mul_add,Extended.Request.size]
    have tail := ih.2.2
    change r.time+potential r.state≤potential w+
      rate*(1+c.fresh.length+(I.report (c.apply I)).length) at cost
    omega

inductive Realized (s : Setting) : (w : ResidentState) → s∈w.base.support →
    List Extended.Request → List (CallResult ResidentState) → (z : ResidentState) → s∈z.base.support → Prop
  | nil {w : ResidentState} {m : s∈w.base.support} : Realized s w m [] [] w m
  | cons {w z : ResidentState} {a : s∈w.base.support} {n : s∈z.base.support}
      {c : Extended.Request} {r : CallResult ResidentState} {b : s∈r.state.base.support}
      {cs rs} {raw : CallResult (Concrete s)} {added k}
      {I : Inputs} {loc : LocatorTable}
      (ready : represented w I loc)
      (edit : LegalReplace I c.side c.pivot c.fresh)
      (run : Tracked s (w.base.view s a) (w.books s a) c.side (loc.locate c.pivot)
        c.fresh raw added (r.state.books s b) k)
      (same : raw.state=r.state.base.view s b) (order : raw.output=r.output)
      (work : raw.time+added+k=r.time) (peak : raw.peak+added+25*w.base.volume+64*k=r.peak)
      (valid : Specialized.Returned s (w.base.view s a) I (c.apply I) loc.locate c.fresh raw)
      (tail : Realized s r.state b cs rs z n) : Realized s w a (c::cs) (r::rs) z n

theorem History.project (trace : History I w loc cs rs z last) (n : s∈z.base.support) :
    ∃m,Realized s w m cs rs z n := by
  induction trace with
  | nil => exact ⟨n,.nil⟩
  | cons ready edit run _ ih =>
    obtain ⟨b,tail⟩ := ih n
    obtain ⟨_,_,_,_,exec,same,order,time,peak,valid,_⟩ := project_update ready edit run b
    exact ⟨_,.cons ready edit exec same order time peak valid tail⟩

theorem sequence (legal : I.Legal) (safe : Symbolic.Legal I cs) :
    ∃start rs z last,ops.create I.left I.right start ∧
      History I start.state (Symbolic.table start.state.base first_) cs rs z last ∧
      represented z (Extended.finish I cs) last ∧ rs.length=cs.length ∧
      start.time+(rs.map CallResult.time).sum+potential z≤rate*(1+I.left.length+I.right.length+budget I cs) ∧
      ∀s,∀n : s∈z.base.support,∃m,Realized s start.state m cs rs z n ∧
        ∃t p k,Built s I ⟨start.state.base.view s m,start.output,t,p⟩ (start.state.books s m) k ∧
          t+k=start.time ∧ p+25*start.state.base.volume+64*k=start.peak := by
  obtain ⟨start,run⟩ := create_total legal
  obtain ⟨rep,_,bill,_⟩ := create_correct legal run
  obtain ⟨rs,z,last,walk⟩ := history rep safe
  obtain ⟨done,count,cost⟩ := walk.paid
  refine ⟨start,rs,z,last,run,walk,done,count,?_,?_⟩
  · rw [Nat.mul_add rate (1+I.left.length+I.right.length)]
    omega
  · intro s n
    obtain ⟨m,path⟩ := walk.project n
    obtain ⟨_,_,_,all_,time,peak⟩ := run
    exact ⟨m,path,_,_,_,(all_ s m).2.1,time.symm,peak.symm⟩

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction
