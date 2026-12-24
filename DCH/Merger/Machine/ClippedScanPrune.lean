module

public import DCH.Merger.Machine.ClippedScanRead
import Mathlib.Tactic

/-! Each stack pop follows one stored successor. The pop loop stops at
exactly the list selected by the same recursive cases as `Scan.push`. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
open PointerMachine FingerTree.Code BridgeCode SourceSplice

abbrev Row := ℕ × Point

/-- Residual stack and whether the incoming point should be prepended. -/
def prune (p : Point) : List Row → List Row × Bool
  | [] => ([],true)
  | q::qs => match Scan.action p q.2 (qs.map Prod.snd) with
    | .dropNew => (q::qs,false)
    | .keep => (q::qs,true)
    | .dropHead => prune p qs

def pushRows (a : Row) (qs : List Row) :=
  let v := prune a.2 qs
  if v.2 then a::v.1 else v.1

theorem prune_subset (p : Point) (qs : List Row) : (prune p qs).1 ⊆ qs := by
  induction qs with
  | nil => exact List.Subset.refl _
  | cons q qs ih =>
    cases h : Scan.action p q.2 (qs.map Prod.snd) <;> simp only [prune,h]
    · exact List.Subset.refl _
    · exact fun _ m => .tail _ (ih m)
    · exact List.Subset.refl _

theorem push_points (p : Row) (qs : List Row) :
    (pushRows p qs).map Prod.snd=(Scan.push p.2 (qs.map Prod.snd)).1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h : Scan.action p.2 q.2 (qs.map Prod.snd) <;> simp [pushRows,prune,Scan.push,h] at ih ⊢
    exact ih

def popStep : Routine R F := .seq 5 ((assign (.copy 162 161) : Code).code 5) (decision.code 5)
def popLoop : Routine R F := .repeatWhile (.less 19 159) 5 popStep
def perPop := decision.cost+4

private theorem pushes_pos (p : Point) (qs : List Point) : 0<(Scan.push p qs).2 := by
  cases qs with
  | nil => exact Nat.zero_lt_one
  | cons q qs => cases h : Scan.action p q qs <;> simp [Scan.push,h]

theorem pop_loop (s : Mem) {i p} (sample : Sample s.heap i p) (stack : List Row) (hull : HullRows s.heap stack)
    (source : s.reg 160=.ptr i) (top : s.reg 161=sampleHead stack) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (decision_ : s.reg 159=.scalar (tag (stackAction p stack))) (next : ∀q qs,stack=q::qs → s.reg 162=sampleHead qs) :
    let result := prune p stack
    ∃t,popLoop.Runs s t (perPop*((Scan.push p (stack.map Prod.snd)).2-1)+1) s.size ∧ t.heap=s.heap ∧
      t.reg 161=sampleHead result.1 ∧ t.reg 159=.scalar (if result.2 then 0 else -1) ∧ HullRows t.heap result.1 ∧
      ∀j : Reg,j.val<150 ∨ j=160 → t.reg j=s.reg j := by
  induction stack generalizing s with
  | nil =>
    have done_ : (Comparison.less 19 159).target s=some false := by norm_num [Comparison.target,zero,decision_,stackAction,tag]
    exact ⟨s,by simpa [popLoop,Scan.push] using (Routine.while_done (reg:=5) (body:=popStep) done_),rfl,top,decision_,hull,fun _ _ => rfl⟩
  | cons q qs ih =>
    cases op : Scan.action p q.2 (qs.map Prod.snd) with
    | dropNew =>
      have done_ : (Comparison.less 19 159).target s=some false := by norm_num [Comparison.target,zero,decision_,stackAction,op,tag]
      refine ⟨s,by simpa [popLoop,Scan.push,op] using (Routine.while_done (reg:=5) (body:=popStep) done_),rfl,
        by simpa only [prune,op] using top,by simpa only [prune,stackAction,op,tag,Bool.false_eq_true,↓reduceIte] using decision_,
        by simpa only [prune,op] using hull,fun _ _ => rfl⟩
    | keep =>
      have done_ : (Comparison.less 19 159).target s=some false := by norm_num [Comparison.target,zero,decision_,stackAction,op,tag]
      refine ⟨s,by simpa [popLoop,Scan.push,op] using (Routine.while_done (reg:=5) (body:=popStep) done_),rfl,
        by simpa only [prune,op] using top,by simpa only [prune,stackAction,op,tag,↓reduceIte] using decision_,
        by simpa only [prune,op] using hull,fun _ _ => rfl⟩
    | dropHead =>
      have on : (Comparison.less 19 159).target s=some true := by norm_num [Comparison.target,zero,decision_,stackAction,op,tag]
      let v := s.put 161 (sampleHead qs)
      have adv : (assign (.copy 162 161) : Code).exec s=some v := by
        change some (s.put 161 (s.reg 162))=some v
        rw [next q qs rfl]
      obtain ⟨u,check,h₁,act,child,stable⟩ := decide_stack v sample hull.2.2 source rfl nil_ zero
      obtain ⟨t,rest,h₂,head,flag,kept,regs⟩ := ih u (h₁ ▸ sample) (h₁ ▸ hull.2.2)
        ((stable 160 (.inr (.inl rfl))).trans source) ((stable 161 (.inr (.inr rfl))).trans (show v.reg 161=sampleHead qs from rfl))
        ((stable _ (.inl (by decide))).trans nil_) ((stable _ (.inl (by decide))).trans zero) act child
      have step := Routine.seq_runs 5 (Script.sound _ 5 adv).1 (decision.sound 5 check).1
      have loop_ := Routine.while_step on step rest
      have hu : u.size=s.size := congrArg (fun h => h.keys.card) h₁
      have positive := pushes_pos p (qs.map Prod.snd)
      have visits : (Scan.push p ((q::qs).map Prod.snd)).2-1=((Scan.push p (qs.map Prod.snd)).2-1)+1 := by
        simp only [List.map_cons,Scan.push,op];omega
      refine ⟨t,loop_.mono ?_ (by rw [hu];simp [v,Store.size,Store.put]),h₂.trans h₁,
        by simpa only [prune,op] using head,by simpa only [prune,op] using flag,by simpa only [prune,op] using kept,?_⟩
      · rw [visits,Nat.mul_add,Nat.mul_one]
        change (1+1+decision.cost)+2+(perPop*((Scan.push p (qs.map Prod.snd)).2-1)+1)≤_
        dsimp only [perPop];omega
      · intro j low
        have retain : u.reg j=v.reg j := stable j (low.imp_right Or.inl)
        have off : j≠161 := by intro e;subst j;rcases low with h|h <;> contradiction
        exact (regs j low).trans (retain.trans (Function.update_of_ne off ..))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
