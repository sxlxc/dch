module

public import DCH.Queries.Machine.Interface
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Combine two optional secondary answers in the arbitrary-time vertical
query. Homogeneous arithmetic eliminates division, including at an envelope
breakpoint where the smaller slope must win. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.VerticalMerge
open PointerMachine IntervalTree Merger.Physical.BridgeCode

abbrev Mem (F : ℕ) := Store 11 F
abbrev Code (F : ℕ) := Script 11 F

/-- The current answer uses the public reply ports. The next secondary
answer occupies registers 3--5 and the homogeneous probe stays in 6--7. -/
def Candidate (s : Mem F) : Option Point → Prop
  | none => s.reg 3=.nil
  | some p => s.reg 3=.scalar 0 ∧ s.reg 4=.scalar p.1 ∧ s.reg 5=.scalar p.2

def Probe (s : Mem F) (n d : ℝ) := s.reg 6=.scalar n ∧ s.reg 7=.scalar d

def takeCandidate : Code F := ops [.assignment (.copy 3 0),.assignment (.copy 4 1),.assignment (.copy 5 2)]

def compareValues : Code F :=
  .seq (ops [.assignment (.arithmetic .sub 1 4 9),.assignment (.arithmetic .mul 9 6 9),
    .assignment (.arithmetic .sub 2 5 10),.assignment (.arithmetic .mul 10 7 10)])
    (.branch (.less 9 10) .skip
      (.branch (.equal 9 10) (.branch (.less 4 1) takeCandidate .skip) takeCandidate))

def select : Code F :=
  .seq (assign (.clear 8)) (.branch (.equal 3 8) .skip (.branch (.equal 0 8) takeCandidate compareValues))

private def copyResult (s : Mem F) :=
  ((s.put 0 (s.reg 3)).put 1 (s.reg 4)).put 2 (s.reg 5)

private theorem take_exec (s : Mem F) : takeCandidate.exec s=some (copyResult s) := by
  simp [takeCandidate,ops,Script.exec,Atom.exec,Assignment.eval,copyResult,Store.put,Function.update]

private theorem copied {s : Mem F} {a : Option Point} (ok : Candidate s a) :
    PointReply (K:=2) (copyResult s) a := by
  cases a <;> simpa [Candidate,PointReply,Argument,Pair,Store.base,port,copyResult,Store.put,Function.update] using ok

private theorem compare_exec {s : Mem F} (p q : Point) {n d : ℝ} (hd : 0<d)
    (h : PointReply (K:=2) s (some p)) (b : Candidate s (some q)) (x : Probe s n d) :
    ∃ t, compareValues.exec s=some t ∧ PointReply (K:=2) t (directedLower (n/d) (some p) (some q)) ∧
      t.heap=s.heap ∧ Probe t n d := by
  obtain ⟨np,dp⟩ := x
  obtain ⟨pt,px,py⟩ := h
  change s.reg 0=.scalar 0 at pt
  change s.reg 1=.scalar p.1 at px
  change s.reg 2=.scalar p.2 at py
  obtain ⟨qt,qx,qy⟩ := b
  let l := (p.1-q.1)*n
  let r := (p.2-q.2)*d
  let w := (((s.put 9 (.scalar (p.1-q.1))).put 9 (.scalar l)).put 10 (.scalar (p.2-q.2))).put 10 (.scalar r)
  have pre : (ops [.assignment (.arithmetic .sub 1 4 9),.assignment (.arithmetic .mul 9 6 9),
      .assignment (.arithmetic .sub 2 5 10),.assignment (.arithmetic .mul 10 7 10)]).exec s = some w := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,px,py,qx,qy,np,dp,w,l,r]
  have left : dual p (n/d)*d=p.1*n-p.2*d := by unfold dual; field_simp
  have right : dual q (n/d)*d=q.1*n-q.2*d := by unfold dual; field_simp
  have lt : dual p (n/d)<dual q (n/d) ↔ l<r := by
    rw [←mul_lt_mul_iff_left₀ hd,left,right]; dsimp [l,r]; constructor <;> intro h <;> linarith
  have eq : dual p (n/d)=dual q (n/d) ↔ l=r := by
    rw [←mul_left_inj' hd.ne',left,right]; dsimp [l,r]; constructor <;> intro h <;> linarith
  have val₁ : w.reg 9=.scalar l := by simp [w,Store.put,Function.update]
  have val₂ : w.reg 10=.scalar r := by simp [w,Store.put]
  have keep : PointReply (K:=2) w (some p) := ⟨pt,px,py⟩
  have take : PointReply (K:=2) (copyResult w) (some q) := copied (by exact ⟨qt,qx,qy⟩)
  have decision (a : Code F) : (Script.branch (.less 9 10) .skip
      (.branch (.equal 9 10) (.branch (.less 4 1) a .skip) a)).exec w =
      (if l<r ∨ (l=r ∧ p.1≤q.1) then some w else a.exec w) := by
    have q₁ : w.reg 4=.scalar q.1 := qx
    have p₁ : w.reg 1=.scalar p.1 := px
    by_cases low : l<r <;> by_cases equal : l=r <;> by_cases tie : p.1≤q.1 <;>
      simp [Script.exec,Comparison.target,val₁,val₂,q₁,p₁,low,equal,tie,←not_le]
  have executed : compareValues.exec s =
      (if l<r ∨ (l=r ∧ p.1≤q.1) then some w else some (copyResult w)) := by
    rw [compareValues,Script.exec,pre]
    exact (decision takeCandidate).trans (by rw [take_exec])
  rw [executed,directedLower]
  simp only [lt,eq]
  split_ifs with choice
  · exact ⟨w,rfl,keep,rfl,np,dp⟩
  · exact ⟨copyResult w,rfl,take,rfl,np,dp⟩

/-- All executions, including absent secondary results, preserve the probe
and the entire heap. The accumulator is again a public point reply. -/
theorem select_runs {s : Mem F} {n d : ℝ} (hd : 0<d) (probe : Probe s n d)
    {a b : Option Point} (acc : PointReply (K:=2) s a) (candidate : Candidate s b) :
    ∃ t, ((select (F:=F)).code 0).Runs s t 24 s.size ∧
      PointReply (K:=2) t (directedLower (n/d) a b) ∧ t.heap=s.heap ∧ Probe t n d := by
  let w := s.put 8 .nil
  have nilreg : w.reg 8=.nil := by simp [w,Store.put]
  have start : (assign (.clear 8)).exec s=some w := rfl
  have done_ {t} (ev : select.exec s=some t) (out : PointReply (K:=2) t (directedLower (n/d) a b))
      (heap : t.heap=s.heap) (pr : Probe t n d) :
      ∃ t, ((select (F:=F)).code 0).Runs s t 24 s.size ∧
        PointReply (K:=2) t (directedLower (n/d) a b) ∧ t.heap=s.heap ∧ Probe t n d :=
    ⟨t,((Script.sound select 0 ev).1).mono (by norm_num [select,compareValues,takeCandidate,Script.cost,ops,assign]) le_rfl,out,heap,pr⟩
  cases b with
  | none =>
    have absent : w.reg 3=.nil := candidate
    apply done_ (t:=w)
    · simp [select,Script.exec,start,Comparison.target,absent,nilreg]
    · cases a with
      | none => exact acc
      | some p => exact ⟨acc.1,acc.2.1,acc.2.2⟩
    · rfl
    · exact ⟨probe.1,probe.2⟩
  | some q =>
    have present : w.reg 3=.scalar 0 := candidate.1
    have cand : Candidate w (some q) := ⟨present,candidate.2.1,candidate.2.2⟩
    cases a with
    | none =>
      have absent : w.reg 0=.nil := acc
      apply done_ (t:=copyResult w)
      · simp [select,Script.exec,start,Comparison.target,present,nilreg,absent,take_exec]
      · exact copied cand
      · rfl
      · exact ⟨probe.1,probe.2⟩
    | some p =>
      have actual : w.reg 0=.scalar 0 := acc.1
      have typed : PointReply (K:=2) w (some p) := ⟨actual,acc.2.1,acc.2.2⟩
      obtain ⟨t,ev,out,heap,pr⟩ := compare_exec p q hd typed cand ⟨probe.1,probe.2⟩
      apply done_ (t:=t) _ out heap pr
      simp [select,Script.exec,start,Comparison.target,present,nilreg,actual,ev]

theorem select_correct {s : Mem F} {n d : ℝ} {A B : Finset Point} {a b : Option Point}
    (hd : 0<d) (probe : Probe s n d) (acc : PointReply (K:=2) s a) (candidate : Candidate s b)
    (ha : DirectionalAnswer A (n/d) a) (hb : DirectionalAnswer B (n/d) b) :
    ∃ t c, ((select (F:=F)).code 0).Runs s t 24 s.size ∧ PointReply (K:=2) t c ∧
      DirectionalAnswer (A ∪ B) (n/d) c ∧ t.heap=s.heap ∧ Probe t n d := by
  obtain ⟨t,run,reply,heap,x⟩ := select_runs hd probe acc candidate
  exact ⟨t,_,run,reply,directedLower_valid ha hb,heap,x⟩

end DCH.Primal.Physical.VerticalMerge
