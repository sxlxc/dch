module

public import DCH.Merger.Machine.ScanPivotJoinMixed
import Mathlib.Tactic

/-! Express the two clocks with one list of actual internal calls. Extract the unique read pivot in each invocation, including an intermediate priority change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Symbolic Filter
open Specialized (Setting)


inductive Strikes (s : Setting) :
    Bordered.State s.inner → List (Augment.Invocation s) → Bordered.State s.inner → Prop where
  | nil {w} : Strikes s w [] w
  | cons {w z : Bordered.State s.inner} {a : Augment.Invocation s} {xs} {p : Point}
      {Y : Inputs} {raw : CallResult (Active (s.inner.pad Y))} {k : ℕ}
      (read : (w.store.read a.id).ret=some p)
      (handle : w.store.loc p=a.id) (gone : p∉a.packet)
      (run : Replace w.store a.d a.id a.packet (fun _ => none) 125 raw)
      (out : a.out=Bordered.finish (f:=s.inner) Y raw)
      (effect : Y=w.inputs.replace a.d p a.packet)
      (activation : Invoice w.store a.d p a.packet (fun _ => none) 125 raw)
      (bridge : Online.Search.Measured s (s.inner.pad w.inputs) a.d p raw.state.source k)
      (clock : a.fee=6000*raw.time+charge w.store a.d+k)
      (tail : Strikes s a.out.state xs z) :
      Strikes s w (a::xs) z

variable {s : Setting} {d : Bool} {id k : ℕ} {L : List Point}
  {w z : Bordered.State s.inner} {xs : List (Augment.Invocation s)}
  {v : Concrete s} {ans : CallResult (Concrete s)}

theorem strikes (trace : Augment.Path both s w xs z) : Strikes s w xs z := by
  induction trace with
  | nil => exact .nil
  | @cons w z a xs _ bill _ ih =>
    obtain ⟨_,k,⟨⟨p,Y,raw,read,handle,gone,run,out,activation_⟩,cost⟩,
      ⟨q,also,effect,bridge⟩,price⟩ := bill
    have eq := Option.some.inj (also.symm.trans read)
    subst q
    rw [out] at bridge cost effect
    rw [cost] at price
    exact .cons read handle gone run out effect activation_ bridge price ih

theorem actual_path (paid : meter.added s v d id L ans k) :
    ∃xs,Strikes s v.core.raw xs ans.state.core.raw ∧
      (xs.map Augment.Invocation.fee).sum=k ∧ Augment.TraceForm s d L xs ∧
      xs.length≤2 ∧ (xs.map (fun a => a.packet.length)).sum≤1+L.length ∧
      (xs.map (fun a => a.out.time)).sum≤ans.time := by
  obtain ⟨xs,path,cost,form,clock⟩ := Augment.Meter.Added.path (M:=both) paid
  exact ⟨xs,strikes path,cost,form,form.counts.1,form.counts.2,clock⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
