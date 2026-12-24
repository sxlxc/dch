module

public import DCH.Merger.Machine.ReplaceAugmentCalls
import Mathlib.Tactic

/-! Recover the sequence of billed raw calls from a public call, including the intermediate handle on the two-call branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
open Specialized (Setting)
open scoped Classical

structure Invocation (s : Setting) where
  d : Bool
  id : ℕ
  packet : List Point
  out : CallResult (Bordered.State s.inner)
  fee : ℕ

inductive Path (M : Meter) (s : Setting) :
    Bordered.State s.inner → List (Invocation s) → Bordered.State s.inner → Prop where
  | nil {w} : Path M s w [] w
  | cons {w z} {a : Invocation s} {xs}
      (run : (Bordered.ops s.inner).replace w a.d a.id a.packet a.out)
      (charged : M.charged s w a.d a.id a.packet a.out a.fee)
      (tail : Path M s a.out.state xs z) :
      Path M s w (a::xs) z

def TraceForm (s : Setting) (d : Bool) (L : List Point) (xs : List (Invocation s)) : Prop :=
  xs=[] ∨ ∃last : Invocation s,last.d=d ∧ last.packet=(Labelled.load s.code d L).ret.2 ∧
    (xs=[last] ∨ ∃first : Invocation s,first.d=false ∧ first.packet.length=1 ∧
      first.out.output=[last.id] ∧ xs=[first,last])

variable {s : Setting} {M : Meter} {d : Bool} {L : List Point}
  {v : Concrete s} {id k : ℕ} {ans : CallResult (Concrete s)} {xs : List (Invocation s)}

theorem TraceForm.counts (form : TraceForm s d L xs) :
    xs.length≤2 ∧ (xs.map (fun a => a.packet.length)).sum≤1+L.length := by
  rcases form with rfl|⟨last,_,pack,lastOnly|⟨first,_,one,_,both⟩⟩
  · simp
  · subst xs
    simp [pack,(Labelled.load_spec ..).1,Labelled.mapped,Labelled.row]
  · subst xs
    simp [one,pack,(Labelled.load_spec ..).1,Labelled.mapped,Labelled.row]

theorem Meter.Added.path (paid : M.Added s v d id L ans k) :
    ∃xs,Path M s v.core.raw xs ans.state.core.raw ∧ (xs.map Invocation.fee).sum=k ∧
      TraceForm s d L xs ∧ (xs.map (fun a => a.out.time)).sum≤ans.time := by
  cases paid with
  | same => exact ⟨[],.nil,rfl,.inl rfl,Nat.zero_le _⟩
  | @edit q ref k out lookup patch =>
    obtain ⟨gate,raw,i,j,lower,high,rfl,rfl⟩ := patch
    cases lower with
    | same =>
      obtain ⟨result,call,rfl,bill⟩ := high
      let last : Invocation s := ⟨d,ref,(Labelled.load s.code d L).ret.2,result,j⟩
      refine ⟨[last],.cons call bill .nil,by simp [last],.inr ⟨last,rfl,rfl,.inl rfl⟩,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,last,
        Labelled.publish,Labelled.spliceResult,Labelled.finish]
      omega
    | @lower prev next i _ strike one =>
      obtain ⟨result,call,rfl,bill⟩ := high
      obtain ⟨before,start,rfl,fee⟩ := strike
      let first : Invocation s := ⟨false,ref,[s.code.lower (v.core.find ref).ret.pt],before,i⟩
      let last : Invocation s := ⟨d,next,(Labelled.load s.code d L).ret.2,result,j⟩
      refine ⟨[first,last],.cons start fee (.cons call bill .nil),by simp [first,last],
        .inr ⟨last,rfl,rfl,.inr ⟨first,rfl,rfl,one,rfl⟩⟩,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,first,last,
        Labelled.publish,Labelled.spliceResult,Labelled.finish,Labelled.forwarded]
      omega

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
