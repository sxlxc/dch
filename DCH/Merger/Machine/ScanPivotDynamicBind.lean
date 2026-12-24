module

public import DCH.Merger.Machine.ScanPivotDynamicEligibility
import Mathlib.Tactic

/-! The public clock and output are reconstructed from the actual inner invocation records. In the two-strike case the first returned manager provides the source of the second finish operation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic
open Specialized (Setting)
open Filter
open PaperReplace.Extended (Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k : ℕ} {ans : CallResult (Concrete s)}
  {w z : Bordered.State s.inner} {r : CallResult (Bordered.State s.inner)}
  {xs : List (Augment.Invocation s)} {a : Augment.Invocation s}
local notation "J" => I.replace d p L

open Labelled (Core Gate)
open Augment (Invocation Path TraceForm)

def demoted (s : Setting) (b : Core s.inner) (ref : ℕ) (raw : CallResult (Bordered.State s.inner)) :=
  Labelled.finish b false (Labelled.single (b.find ref).ret.pt) [s.code.lower (b.find ref).ret.pt] raw

def result (s : Setting) (v : Concrete s) (id : ℕ) (q : Point) (d : Bool) (L : List Point)
    (gate : Gate s.inner) (raw : CallResult (Bordered.State s.inner)) :=
  let packet := Labelled.load s.code d L
  let final := Labelled.finish gate.state d packet.ret.1 packet.ret.2 raw
  Labelled.publish v id q L (Labelled.spliceResult s.code gate d L final)

inductive Linked (s : Setting) (v : Concrete s) (d : Bool) (id : ℕ) (L : List Point) :
    List (Invocation s) → CallResult (Concrete s) → Prop
  | same {q ref} (lookup : (Labelled.entry v id L).ret=some (q,ref,true)) :
    Linked s v d id L [] (Labelled.keep v id L)
  | one {q ref raw k} (lookup : (Labelled.entry v id L).ret=some (q,ref,false))
      (side : (v.core.find ref).ret.side=d) :
    Linked s v d id L [⟨d,ref,(Labelled.load s.code d L).ret.2,raw,k⟩]
      (result s v id q d L (Labelled.immediate v.core ref) raw)
  | two {q ref mid raw i k next}
      (lookup : (Labelled.entry v id L).ret=some (q,ref,false))
      (side : (v.core.find ref).ret.side≠d) (bridge : (demoted s v.core ref mid).output=[next]) :
    Linked s v d id L [⟨false,ref,[s.code.lower (v.core.find ref).ret.pt],mid,i⟩,
      ⟨d,next,(Labelled.load s.code d L).ret.2,raw,k⟩]
      (result s v id q d L (Labelled.forwarded v.core ref (demoted s v.core ref mid) next) raw)

theorem linked (paid : tagged.Added s v d id L ans k) :
    ∃xs,Linked s v d id L xs ans ∧ Path tagged s v.core.raw xs ans.state.core.raw ∧
      (xs.map Invocation.fee).sum=k ∧ TraceForm s d L xs ∧ (xs.map (fun a => a.out.time)).sum≤ans.time := by
  cases paid with
  | same lookup => exact ⟨[],.same lookup,.nil,rfl,.inl rfl,Nat.zero_le _⟩
  | @edit q ref k out lookup patch =>
    obtain ⟨gate,raw,i,j,lower,high,rfl,rfl⟩ := patch
    cases lower with
    | same side =>
      obtain ⟨ans,call,rfl,bill⟩ := high
      let last : Invocation s := ⟨d,ref,(Labelled.load s.code d L).ret.2,ans,j⟩
      refine ⟨[last],.one lookup side,.cons call bill .nil,by simp [last],.inr ⟨last,rfl,rfl,.inl rfl⟩,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,last,
        Labelled.publish,Labelled.spliceResult,Labelled.finish]
      omega
    | @lower prev next i side strike one =>
      obtain ⟨ans,call,rfl,bill⟩ := high
      obtain ⟨before,start,rfl,fee⟩ := strike
      let first : Invocation s := ⟨false,ref,[s.code.lower (v.core.find ref).ret.pt],before,i⟩
      let last : Invocation s := ⟨d,next,(Labelled.load s.code d L).ret.2,ans,j⟩
      refine ⟨[first,last],.two lookup side one,.cons start fee (.cons call bill .nil),by simp [first,last],
        .inr ⟨last,rfl,rfl,.inr ⟨first,rfl,rfl,one,rfl⟩⟩,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,first,last,
        Labelled.publish,Labelled.spliceResult,Labelled.finish,Labelled.forwarded]
      omega

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction
