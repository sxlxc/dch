module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessCache
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DCH.Merger.Physical.BridgeCode PerturbCmp
open TieBookWrapper (Heap Row Split)
open scoped Classical

open DCH.Unified.JoinDelete (optPtr)
open Shadow
variable {s : Shadow.State} {high : Bool}

theorem program_exec {v : Loc} {n : Option Loc} {l : Option Line} {i}
    (cur : s.reg 12 = .ptr i) (pay : Splitter.Points s.heap (.ptr i) (.ptr v.cache))
    (face : Facing s.heap high v n) (ptr : s.reg 13 = lineWord l)
    (live : ∀ d ∈ l, Stored s.heap d) :
    ∃ t, (program high).exec s = some t ∧ t.heap = s.heap ∧ t.reg 14 = bit (value high v n l) := by
  let u := s.put 11 .nil
  rw [program,Script.exec,show (Script.atom (.assignment (.clear 11)) : Shadow.Code).exec s =
    some u from rfl,Option.bind_some]
  have reg : u.reg 13 = lineWord l := ptr
  have nil : u.reg 11 = .nil := rfl
  cases l with
  | none =>
    obtain ⟨t,run,k,out⟩ := output_exec u false
    exact ⟨t,by simp [Script.exec,Comparison.target,reg,nil,lineWord,optPtr,run],k.heap,out⟩
  | some d =>
    obtain ⟨w,go,h,z,p,hv,hn⟩ := Access.neighbor_exec (s:=u) cur pay face nil
    obtain ⟨y,read,heap,zero,rv,rn,ha,hb,hq,hr⟩ := Access.descriptor_exec (s:=w) (l:=d)
      (p.trans reg) (by rw [h];exact live d rfl)
    have av : Has y 0 v.point := by
      unfold Has;rw [heap,show y.reg (arg 0) = w.reg (arg 0) from rv];exact hv
    have an : Holds y 1 (n.map Loc.point) := by
      cases e : n.map Loc.point <;> rw [e] at hn
      · exact rn.trans hn
      unfold Holds Has;rw [heap,show y.reg (arg 1) = w.reg (arg 1) from rn];exact hn
    obtain ⟨t,res,k,out⟩ := choose_exec (high:=high) (zero.trans z) av an ha hb hq hr
    exact ⟨t,by simp [Script.exec,Comparison.target,reg,nil,lineWord,optPtr,go,read,res],
      k.heap.trans (heap.trans h),out⟩

end DCH.Unified.Merger.TwoPhaseEngine.Access
