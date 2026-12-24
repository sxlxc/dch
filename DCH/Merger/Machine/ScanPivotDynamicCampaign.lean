module

public import DCH.Merger.Machine.ScanPivotDynamicBorderCall
import Mathlib.Tactic

/-! Mixed histories using the same run witnesses throughout. Each edit consumes exactly the descriptor books left by its predecessor, including suspended searches in either direction. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Ordinary Rim Bordered Seeding
open PaperReplace.Extended (Request Safe targets budget Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {f : Rim.Frame}
  {R : Finset Point} {w : Bordered.State f} {loc : LocatorTable}
  {r : CallResult (Bordered.State f)}
local notation "J" => I.replace d p L


variable {h h' : Inventory} {work ticks : ℕ} {cs : List Extended.Request}
  {last : LocatorTable} {z : Bordered.State f}
local notation "final_" => PaperReplace.Extended.finish I cs

inductive Journey (f : Rim.Frame) : Inputs → Bordered.State f → LocatorTable → Inventory →
    List Extended.Request → Bordered.State f → LocatorTable → Inventory → ℕ → ℕ → Prop
  | done {I : Inputs} {w : Bordered.State f} {loc : LocatorTable} {h : Inventory}
      (valid : Bordered.rep w I loc) (own : Own w h) : Journey f I w loc h [] w loc h 0 0
  | cons {I : Inputs} {w : Bordered.State f} {loc next : LocatorTable} {h h' : Inventory}
      {c : Extended.Request} {r : CallResult (Bordered.State f)} {cs : List Extended.Request} {k : ℕ}
      {z : Bordered.State f} {last : LocatorTable} {out : Inventory} {ticks work : ℕ}
      (valid : Bordered.rep w I loc) (own : Own w h)
      (one : Recorded w I loc h c.side c.pivot c.fresh r next h' k)
      (tail : Journey f (c.apply I) r.state next h' cs z last out ticks work) :
      Journey f I w loc h (c::cs) z last out (r.time+ticks) (k+work)

theorem journey (valid : f.Suitable R) (old : Domain R I)
    (safe : Safe I cs) (sub : targets I cs⊆R) (own : Own w h)
    (run : Bordered.Walk f I w loc cs z last ticks) :
    ∃h' work, Journey f I w loc h cs z last h' ticks work := by
  induction run generalizing h with
  | nil ok => exact ⟨_,_,.done ok own⟩
  | @cons I w loc c r next cs z last ticks ok run post tail ih =>
    obtain ⟨after,later,within⟩ := PaperReplace.Extended.next safe sub
    obtain ⟨next',h',k,one⟩ := recorded valid ok old safe.1.1 after own run
    have e : next'=next := one.post.valid.2.2.trans post.valid.2.2.symm
    subst next'
    obtain ⟨out,u,rest⟩ := ih after later within one.ready
    exact ⟨out,k+u,.cons ok own one rest⟩

theorem Journey.paid (trace : Journey f I w loc h cs z last h' ticks work) :
    Bordered.Walk f I w loc cs z last ticks ∧ Bordered.rep z final_ last ∧
      Own z h' ∧ work+reserve z h'≤reserve w h+bound*budget I cs := by
  induction trace with
  | done valid now => exact ⟨.nil valid,valid,now,by simp [budget]⟩
  | @cons I w loc next h after c r cs k z last out ticks work valid _ one _ ih =>
    obtain ⟨walk,rep,ready,total⟩ := ih
    have paid := one.paid
    rw [one.post.ordered,List.length_map] at paid
    refine ⟨.cons valid one.run one.post walk,rep,ready,?_⟩
    rw [budget,Extended.Request.size,Nat.mul_add bound (1+c.fresh.length+_)]
    change k+reserve r.state after≤reserve w h+bound*(1+c.fresh.length+(I.report (c.apply I)).length) at paid
    omega

theorem campaign (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (safe : Safe I cs) :
    ∃f start loc h cost z last out ticks work, (Bordered.ops f).create I.left I.right start ∧
      Launch f I start h cost ∧ Bordered.rep start.state I loc ∧ Own start.state h ∧
      start.output=I.visible.map loc.locate ∧ install start h cost≤bound*(1+I.left.length+I.right.length) ∧
      Journey f I start.state loc h cs z last out ticks work ∧
      Bordered.Walk f I start.state loc cs z last ticks ∧ Bordered.rep z final_ last ∧ Own z out ∧
      cost+work+reserve z out≤bound*(1+I.left.length+I.right.length+budget I cs) := by
  obtain ⟨f,valid⟩ := Rim.Frame.choose (targets I cs)
  have old : Domain (targets I cs) I := ⟨PaperReplace.Extended.initial I cs,legal,gp,ex⟩
  obtain ⟨start,run⟩ := Bordered.create_total valid old
  obtain ⟨loc,h,cost,build,own,ok,output,paid,peak_⟩ := begin_books valid old run
  obtain ⟨z,last,ticks,walk⟩ := Bordered.walk valid ok old safe (Finset.Subset.refl _)
  obtain ⟨out,work,trace⟩ := journey valid old safe (Finset.Subset.refl _) own walk
  obtain ⟨_,rep,now,total⟩ := trace.paid
  refine ⟨f,start,loc,h,cost,z,last,out,ticks,work,run,build,ok,own,output,peak_,
    trace,walk,rep,now,?_⟩
  rw [Nat.mul_add bound (1+I.left.length+I.right.length)]
  omega

end Gaps.Books
end DCH.Merger.Physical.PaperReplace.Direct.Junction
