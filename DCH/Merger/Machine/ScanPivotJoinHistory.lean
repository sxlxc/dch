module

public import DCH.Merger.Machine.ScanPivotJoinPath
import Mathlib.Tactic

/-! Replay arbitrary side changes. Internal calls form one uninterrupted state path from the bordered merger produced by Create through every subsequent priority change, splice, and switch of direction. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Symbolic Filter
open Specialized (Setting)
open PaperReplace.Extended (Request finish budget)

variable {I : Inputs} {cs : List Request} {s : Setting}
  {a b c : Bordered.State s.inner} {xs ys : List (Augment.Invocation s)}
  {v z : Concrete s} {idx last : Point → ℕ} {es : List Entry}

theorem Strikes.append (first : Strikes s a xs b) (second : Strikes s b ys c) :
    Strikes s a (xs++ys) c := by
  induction first with
  | nil => exact second
  | cons read h gone run out effect act bridge clock _ ih =>
    exact .cons read h gone run out effect act bridge clock (ih second)

def Linked (s : Setting) (v z : Concrete s) (I : Inputs) (cs : List Request) (es : List Entry) :=
  ∃xs,Strikes s v.core.raw xs z.core.raw ∧
      (xs.map Augment.Invocation.fee).sum≤ticks es ∧
      xs.length≤2*cs.length ∧ (xs.map (fun a => a.packet.length)).sum≤budget I cs

theorem linked (trace : Uniform.Replay meter s I v idx cs z last es) :
    Linked s v z I cs es := by
  induction trace with
  | nil => exact ⟨[],.nil,by simp,by simp,by simp⟩
  | @cons I w idx c r k cs z last es _ _ _ _ _ _ added _ _ ih =>
    obtain ⟨xs,head,paid,_,short,size,_⟩ := actual_path added
    obtain ⟨ys,tail,cost,count,packets⟩ := ih
    refine ⟨_,head.append tail,?_,?_,?_⟩
    · rw [List.map_append,List.sum_append,paid]
      change k+_≤r.time+k+ticks es
      omega
    · rw [List.length_append,List.length_cons]
      omega
    · rw [List.map_append,List.sum_append,budget,Request.size]
      omega

theorem mixed (legal : I.Legal) (safe : Legal I cs) :
    ∃(s : Setting) (r : CallResult (Concrete s)) (start : Entry) (es : List Entry) (z : Concrete s) (last : Point → ℕ),
      (Specialized.ops s).create I.left I.right r ∧ Specialized.Created s I r ∧
      Uniform.receipt meter s 0 r 0=start ∧
      Uniform.Replay meter s I r.state (Tie.Book.first I) cs z last es ∧
      Linked s r.state z I cs es ∧ es.length=cs.length ∧
      Specialized.rep s z (finish I cs) last ∧
      start.time+ticks es+(z.phi+meter.extra s z)≤
        Uniform.rate meter*(1+I.left.length+I.right.length+budget I cs) := by
  obtain ⟨s,start,es,z,last,⟨r,created,ok,record,trace⟩,length,valid,fee⟩ :=
    Uniform.finite_sequence meter legal safe
  exact ⟨s,r,start,es,z,last,created,ok,record,trace,linked trace,length,valid,fee⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
