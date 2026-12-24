module
public import DCH.Unified.Merger.DisjointCore.ShadowLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Shadow
open PointerMachine DCH.Merger.Physical.BridgeCode PerturbCmp
open scoped Classical

open DCH.Unified.JoinDelete (optPtr)
variable {s : State} {v a b : TaggedPoint} {n q r : Option TaggedPoint} {high : Bool}

def score (high : Bool) (v : TaggedPoint) (n : Option TaggedPoint) (a b : TaggedPoint)
    (q r : Option TaggedPoint) :=
  q.any fun d => column high v a b d r || n.any fun w => side high v w a b d r

theorem choose_exec (nil : s.reg 11 = .nil)
    (hv : Has s 0 v) (hn : Holds s 1 n) (ha : Has s 2 a) (hb : Has s 3 b)
    (hq : Holds s 4 q) (hr : Holds s 5 r) :
    Returns (chooseHit high) s (score high v n a b q r) := by
  unfold Returns
  cases q with
  | none =>
    have miss : s.reg 4 = .nil := hq
    simp only [chooseHit,Script.exec,Comparison.target,nil,miss,decide_true,Option.bind_some,
      ite_true]
    exact output_exec s false
  | some d =>
    have hit : s.reg 4 ≠ .nil := Has.nonempty hq
    have go := test_exec (high:=high) hv hn ha hb (show Has s 4 d from hq) hr
    cases r with
    | none =>
      have wall : s.reg 5 = .nil := hr
      simpa [chooseHit,Script.exec,Comparison.target,nil,hit,wall,score,Returns] using go
    | some e =>
      have line : s.reg 5 ≠ .nil := Has.nonempty hr
      simpa [chooseHit,Script.exec,Comparison.target,nil,hit,line,score,Returns] using go

def value (high : Bool) (v : Loc) (n : Option Loc) (l : Option Line) :=
  l.any fun d => score high v.point (n.map Loc.point) d.a.point d.b.point
    (d.hitA.map Loc.point) (d.hitB.map Loc.point)

def lineWord (l : Option Line) := optPtr (l.map Line.addr)

theorem program_exec {v : Loc} {n : Option Loc} {l : Option Line} {i}
    (cur : s.reg 12 = .ptr i) (pay : Splitter.Points s.heap (.ptr i) (.ptr v.cache))
    (face : Facing s.heap high v n) (ptr : s.reg 13 = lineWord l)
    (live : ∀ d ∈ l, Stored s.heap d) :
    ∃ t, (program high).exec s = some t ∧ t.heap = s.heap ∧ t.reg 14 = bit (value high v n l) := by
  let u := s.put 11 .nil
  rw [program,Script.exec,show (Script.atom (.assignment (.clear 11)) : Code).exec s =
    some u from rfl,Option.bind_some]
  have reg : u.reg 13 = lineWord l := ptr
  have nil : u.reg 11 = .nil := rfl
  cases l with
  | none =>
    obtain ⟨t,run,k,out⟩ := output_exec u false
    exact ⟨t,by simp [Script.exec,Comparison.target,reg,nil,lineWord,optPtr,run],k.heap,out⟩
  | some d =>
    obtain ⟨w,go,h,z,p,hv,hn⟩ := neighbor_exec (s:=u) cur pay face nil
    obtain ⟨y,read,heap,zero,rv,rn,ha,hb,hq,hr⟩ := descriptor_exec (s:=w) (l:=d)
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

end DCH.Unified.Merger.DisjointCore.Shadow
