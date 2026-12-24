module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Swept
import Mathlib.Tactic

/-! Update one stationary site, or skip it when its direction is reversed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

open Candidate (openCode closedCode)
variable {next : Word}

def bothTime (n : ℕ) := Meter.time false n + 1 + Meter.time true n

structure Updated (a : Enclosed w t) (g g' : Heap) (y x : SiteData) : Prop where
  preserved : Preserved g g' y x
  both : Both w y x
  next : ∀ᶠ τ in levels, Refresh.Next a g' τ y x

theorem both_runs (args : Regs w v) (head : bankRegs v 0 = .ptr y.addr)
    (hd : Head v.heap y next) (nd : y.ids.Nodup) (inc : Contains w.ext v.heap)
    (off : ∀ i ∈ y.ids, i ∉ w.ext) (src : Source a v.heap y) (side : Seek.Matches b y) :
    ∃ r x, both.Runs v r (bothTime xs.length) v.size ∧ Saved v r ∧ Updated a v.heap r.heap y x := by
  obtain ⟨pay,ok⟩ := src.2.2 (src.1.mp side)
  obtain ⟨u,z,first,ku,left,act⟩ := refresh_runs args head inc (hd.site pay false) (ok false)
  obtain ⟨p₁,pay'⟩ := act.preserve nd pay
  have ptr : bankRegs u 0 = .ptr z.addr := by rw [ku.upper 0 (by decide),p₁.fields.addr,head]
  have valid : Valid w z true := by
    unfold Valid
    rw [show boundary z true = boundary y true from left.other]
    exact ok true
  obtain ⟨r,x,last,kr,right,act'⟩ := refresh_runs (args.keep ku) ptr (p₁.inc inc off)
    ((p₁.head _ hd).site pay' true) valid
  obtain ⟨p₂,pay''⟩ := act'.preserve (by rw [p₁.fields.2];exact nd) pay'
  have ps := p₁.trans p₂
  exact ⟨_,_,(Routine.seq_runs _ first last).mono le_rfl (max_le le_rfl first.output_size),
    ku.trans kr,ps,fun _ => ⟨_,left,right⟩,next_of_both src side pay'' ps.fields left right⟩

theorem walkFlag_runs (b : Bool) (head : bankRegs v 0 = .ptr y.addr)
    (hd : Head v.heap y next) (zero : bankRegs v 15 = .nil) :
    ∃ r, ((walkFlag b).toRoutine (port 27)).Runs v r 9 v.size ∧ Saved v r ∧ r.heap = v.heap ∧
      (r.reg (port 4) ≠ r.reg (high 15) ↔ Seek.Matches b y) := by
  obtain ⟨_,_,_,_,_,_,read,_⟩ := hd
  let m := ((v.put (port 1) y.flags).put (port 2) (.scalar (openCode (!b)))).put
    (port 3) (.scalar (closedCode (!b)))
  let r := m.put (port 4) (if Seek.Matches b y then .ptr y.addr else .nil)
  change v.reg (high 0) = _ at head
  change v.reg (high 15) = _ at zero
  have ev : (walkFlag b).exec v = some r := by
    have sep (i) : high 0 ≠ port i := (Fusion.separate _ _).symm
    by_cases one : y.flags = .scalar (openCode (!b))
    · simp (disch:= first | apply Fusion.ports;decide | exact apart _ _) [walkFlag,Step.seqList,
        Step.exec,Store.put,r,m,head,read,siteRow,Seek.Matches,one]
      rw [Function.update_of_ne (sep 3),Function.update_of_ne (sep 2),Function.update_of_ne (sep 1),head]
    by_cases two : y.flags = .scalar (closedCode (!b))
    · simp (disch:= first | apply Fusion.ports;decide | exact apart _ _) [walkFlag,Step.seqList,
        Step.exec,Store.put,r,m,head,read,siteRow,Seek.Matches,two]
      rw [Function.update_of_ne (sep 3),Function.update_of_ne (sep 2),Function.update_of_ne (sep 1),head]
    simp (disch:= first | apply Fusion.ports;decide | exact apart _ _) [walkFlag,Step.seqList,
      Step.exec,Store.put,r,m,head,read,siteRow,Seek.Matches,one,two]
  have k : Saved v r := by
    constructor
    · intro i _
      simp [bankRegs,Fusion.reg_saved,r,m,Store.put,apart]
    intro i hi
    simp (disch:=apply Fusion.ports;omega) [Fusion.reg_low,r,m,Store.put]
  refine ⟨r,(Step.sound _ _ ev).1,k,rfl,?_⟩
  rw [show r.reg (high 15) = .nil from (k.upper 15 (by decide)).trans zero]
  change (if Seek.Matches b y then Word.ptr y.addr else .nil) ≠ .nil ↔ _
  split <;> simp_all only [ne_eq,not_true_eq_false,reduceCtorEq,not_false_eq_true]

def advanceTime (n : ℕ) := 10 + (bothTime n + 1)

theorem advance_runs (args : Regs w v) (head : bankRegs v 0 = .ptr y.addr)
    (hd : Head v.heap y next) (nd : y.ids.Nodup) (inc : Contains w.ext v.heap)
    (off : ∀ i ∈ y.ids, i ∉ w.ext) (src : Source a v.heap y) :
    ∃ r x, (advance b).Runs v r (advanceTime xs.length) v.size ∧
      Saved v r ∧ Updated a v.heap r.heap y x := by
  obtain ⟨u,start,ku,hp,flag⟩ := walkFlag_runs b head hd args.zero
  by_cases hit : Seek.Matches b y
  · obtain ⟨r,x,go,k,upd⟩ := both_runs (a:=a) (next:=next) (args.keep ku)
      ((ku.upper 0 (by decide)).trans head) (by rw [hp];exact hd) nd
      (by rw [hp];exact inc) off (by rw [hp];exact src) hit
    have call := ifEq_false (P:=.skip _ _) (flag.mpr hit) go
    rw [hp] at upd
    exact ⟨_,_,(Routine.seq_runs _ start call).mono le_rfl (by simp [Store.size,hp]),ku.trans k,upd⟩
  have ne : y.polarity ≠ !b := mt src.1.mpr hit
  have call := ifEq_true (Q:=both) (not_ne_iff.mp (mt flag.mp hit)) (Routine.skip_runs u)
  refine ⟨u,y,(Routine.seq_runs _ start call).mono (by unfold advanceTime;omega)
    (by simp [Store.size,hp]),ku,?_⟩
  rw [hp]
  refine ⟨⟨⟨rfl,rfl⟩,rfl,fun _ _ => rfl,fun _ h => h⟩,fun bad => (ne bad).elim,?_⟩
  filter_upwards with τ
  exact ⟨fun m => ⟨rfl,(src.2.1 m).2⟩,rfl,rfl,fun bad => (ne bad).elim,fun bad => (ne bad).elim,
    fun bad => (ne bad).elim⟩

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
