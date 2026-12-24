module

public import DCH.Merger.Machine.ScanPivotJoinSelected
import Mathlib.Tactic

/-! The public finite history induces an uninterrupted sequence of internal batches. This derives each actual query and its clock from the direct operation, including both strikes at a change of priority. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Symbolic
open Specialized (Setting)
open PaperReplace.Extended (Request finish budget)

inductive Batches (s : Setting) :
    Bordered.State s.inner → List (Augment.Invocation s) → Bordered.State s.inner → ℕ → ℕ → Prop where
  | nil {w} : Batches s w [] w 0 0
  | cons {w z : Bordered.State s.inner} {a : Augment.Invocation s} {xs} {p : Point}
      {Y : Inputs} {raw : CallResult (Active (s.inner.pad Y))} {k i j u v : ℕ}
      (read : (w.store.read a.id).ret=some p)
      (handle : w.store.loc p=a.id) (gone : p∉a.packet)
      (run : Replace w.store a.d a.id a.packet (fun _ => none) 125 raw)
      (out : a.out=Bordered.finish (f:=s.inner) Y raw)
      (effect : Y=w.inputs.replace a.d p a.packet)
      (activation : Invoice w.store a.d p a.packet (fun _ => none) 125 raw)
      (batch : BatchRun w.store a.d p a.packet (fun _ => none) 125 raw i j)
      (measured : 32*i+32*j≤6000*raw.time+charge w.store a.d)
      (bridge : Online.Search.Measured s (s.inner.pad w.inputs) a.d p raw.state.source k)
      (clock : a.fee=6000*raw.time+charge w.store a.d+k)
      (tail : Batches s a.out.state xs z u v) :
      Batches s w (a::xs) z (i+u) (j+v)


variable {s : Setting} {I : Inputs} {cs : List Request}
  {a b : Bordered.State s.inner} {xs : List (Augment.Invocation s)}

theorem Strikes.extracted (calls : Strikes s a xs b) :
    ∃k r,Batches s a xs b k r ∧ 32*k+32*r≤(xs.map Augment.Invocation.fee).sum := by
  induction calls with
  | nil => exact ⟨0,0,.nil,le_rfl⟩
  | cons read handle gone run out effect activation bridge clock _ ih =>
    obtain ⟨i,j,batch,fee,_⟩ := activation.extracted
    obtain ⟨k,r,later,price⟩ := ih
    refine ⟨_,_,.cons read handle gone run out effect activation batch fee bridge clock later,?_⟩
    rw [List.map_cons,List.sum_cons,clock]
    omega

theorem mixed_batches (legal : I.Legal) (safe : Legal I cs) :
    ∃(s : Setting) (r : CallResult (Concrete s)) (start : Entry) (es : List Entry)
      (z : Concrete s) (last : Point → ℕ) (xs : List (Augment.Invocation s)) (k u : ℕ),
      (Specialized.ops s).create I.left I.right r ∧ Specialized.Created s I r ∧
      Uniform.receipt meter s 0 r 0=start ∧
      Uniform.Replay meter s I r.state (Tie.Book.first I) cs z last es ∧
      Batches s r.state.core.raw xs z.core.raw k u ∧
      32*k+32*u≤ticks es ∧ xs.length≤2*cs.length ∧
      (xs.map (fun a => a.packet.length)).sum≤budget I cs ∧ es.length=cs.length ∧
      Specialized.rep s z (finish I cs) last ∧
      start.time+ticks es+(z.phi+meter.extra s z)≤
        Uniform.rate meter*(1+I.left.length+I.right.length+budget I cs) := by
  obtain ⟨s,r,start,es,z,last,created,ok,record,trace,⟨xs,calls,fee,extent,load⟩,length,valid,paid⟩ :=
    mixed legal safe
  obtain ⟨k,u,cases_,bill⟩ := calls.extracted
  exact ⟨s,r,start,es,z,last,xs,k,u,created,ok,record,trace,cases_,bill.trans fee,
    extent,load,length,valid,paid⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
