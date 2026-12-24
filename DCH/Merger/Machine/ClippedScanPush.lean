module

public import DCH.Merger.Machine.ClippedScanPrune
import Mathlib.Tactic

/-! A completed insertion rewrites at most one successor field of an
owned sample row. The source stream, public marks and earlier cells keep
their payloads while the algorithm advances its hull stack. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
open PointerMachine FingerTree.Code BridgeCode SourceSplice SharedHandle

def WritesNext (h k : Storage) (ids : List ℕ) : Prop :=
  k.keys=h.keys ∧ ∀i f,i∉ids ∨ f≠6 → read k i f=read h i f

theorem WritesNext.refl (h : Storage) (ids : List ℕ) : WritesNext h h ids := ⟨rfl,fun _ _ _ => rfl⟩

theorem WritesNext.copySample {h k ids i p} (frame : WritesNext h k ids) (s : Sample h i p) : Sample k i p := by
  obtain ⟨v,at_,x,y,d⟩ := s
  exact ⟨v,at_,(frame.2 _ _ (.inr (by decide))).trans x,(frame.2 _ _ (.inr (by decide))).trans y,(frame.2 _ _ (.inr (by decide))).trans d⟩

theorem WritesNext.copyPending {h k ids rows} (frame : WritesNext h k ids) (s : SampleRows h rows) : SampleRows k rows := by
  induction rows with
  | nil => trivial
  | cons x xs ih => exact ⟨frame.copySample s.1,(frame.2 _ _ (.inr (by decide))).trans s.2.1,ih s.2.2⟩

theorem WritesNext.copyHull {h k ids rows} (frame : WritesNext h k ids) (s : HullRows h rows)
    (off : ∀a∈rows,a.1∉ids) : HullRows k rows := by
  induction rows with
  | nil => trivial
  | cons x xs ih => exact ⟨frame.copySample s.1,(frame.2 _ _ (.inl (off _ List.mem_cons_self))).trans s.2.1,
      ih s.2.2 (fun a m => off a (.tail _ m))⟩

theorem WritesNext.append {h k l a b} (x : WritesNext h k a) (y : WritesNext k l b) : WritesNext h l (a++b) := by
  refine ⟨y.1.trans x.1,?_⟩
  intro i f safe
  exact (y.2 i f (safe.imp_left fun m hit => m (List.mem_append_right _ hit))).trans
    (x.2 i f (safe.imp_left fun m hit => m (List.mem_append_left _ hit)))

def finishPush : Code := .branch (.equal 159 19)
  (.seq (putField 160 6 161) (assign (.copy 160 161))) .skip

private theorem finish_push (s : Mem) (p : Row) (stack : List Row) (accept : Bool)
    (sample : Sample s.heap p.1 p.2) (hull : HullRows s.heap stack) (outside : p.1∉stack.map Prod.fst)
    (src : s.reg 160=.ptr p.1) (top : s.reg 161=sampleHead stack) (zero : s.reg 19=.scalar 0)
    (flag : s.reg 159=.scalar (if accept then 0 else -1)) :
    let out := if accept then p::stack else stack
    ∃t,finishPush.exec s=some t ∧ WritesNext s.heap t.heap [p.1] ∧ t.reg 161=sampleHead out ∧
      HullRows t.heap out ∧ ∀j : Reg,j≠161 → t.reg j=s.reg j := by
  cases accept with
  | false =>
    have test : (Comparison.equal 159 19).target s=some false := by norm_num [Comparison.target,flag,zero]
    exact ⟨s,by simp [finishPush,Script.exec,test],.refl ..,top,hull,fun _ _ => rfl⟩
  | true =>
    have test : (Comparison.equal 159 19).target s=some true := by simp [Comparison.target,flag,zero]
    let w : Mem := {s with heap:=setField s.heap p.1 6 (s.reg 161)}
    let t := w.put 161 (.ptr p.1)
    obtain ⟨v,at_,vx,vy,vd⟩ := sample
    have alive := Finmap.mem_of_lookup_eq_some (fetch vx).choose_spec.1
    have write : (putField 160 6 161 : Code).exec s=some w := putField_exec src alive
    have move : (assign (.copy 160 161) : Code).exec w=some t := by
      change some (w.put 161 (s.reg 160))=some t
      rw [src]
    have frame : WritesNext s.heap t.heap [p.1] := ⟨set_keys ..,fun i f safe =>
      read_set_other _ _ _ _ _ _ (safe.imp_left fun h eq => h (List.mem_singleton.mpr eq))⟩
    have link : read t.heap p.1 6=some (sampleHead stack) := (set_read alive ..).trans (by simp [top])
    refine ⟨t,by simp only [finishPush,Script.exec,test,↓reduceIte,Option.bind_some,write,move],frame,rfl,
      ⟨frame.copySample ⟨v,at_,vx,vy,vd⟩,link,frame.copyHull hull ?_⟩,fun j off => Function.update_of_ne off ..⟩
    intro a mem at_
    exact outside (List.mem_singleton.mp at_ ▸ List.mem_map_of_mem mem)

def push : Routine R F := .seq 5 (decision.code 5) (.seq 5 popLoop (finishPush.code 5))
def pushUnit := perPop+finishPush.cost+3

theorem push_run (s : Mem) (p : Row) (qs : List Row) (sample : Sample s.heap p.1 p.2) (hull : HullRows s.heap qs)
    (outside : p.1∉qs.map Prod.fst) (src : s.reg 160=.ptr p.1) (top : s.reg 161=sampleHead qs)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,push.Runs s t (pushUnit*(Scan.push p.2 (qs.map Prod.snd)).2) s.size ∧
      WritesNext s.heap t.heap [p.1] ∧ t.reg 161=sampleHead (pushRows p qs) ∧ HullRows t.heap (pushRows p qs) ∧
      ∀j : Reg,j.val<150 ∨ j=160 → t.reg j=s.reg j := by
  obtain ⟨u,eval_,h₁,act,next,held⟩ := decide_stack s sample hull src top nil_ zero
  obtain ⟨v,walk,h₂,land,flag,rest,keep⟩ := pop_loop u (h₁ ▸ sample) qs (h₁ ▸ hull)
    ((held _ (.inr (.inl rfl))).trans src) ((held _ (.inr (.inr rfl))).trans top)
    ((held _ (.inl (by decide))).trans nil_) ((held _ (.inl (by decide))).trans zero) act next
  have same : v.heap=s.heap := h₂.trans h₁
  have preserved (j : Reg) (safe : j.val<150 ∨ j=160) : v.reg j=s.reg j := (keep _ safe).trans (held _ (safe.imp_right Or.inl))
  obtain ⟨t,write,frame,head,data,regs⟩ := finish_push v p (prune p.2 qs).1 (prune p.2 qs).2 (same ▸ sample) rest
    (fun mem => outside (List.map_subset Prod.fst (prune_subset p.2 qs) mem)) ((preserved _ (.inr rfl)).trans src) land
    ((preserved _ (.inl (by decide))).trans zero) flag
  have all_ := Routine.seq_runs 5 (decision.sound 5 eval_).1 (Routine.seq_runs 5 walk (finishPush.sound 5 write).1)
  have us : u.size=s.size := congrArg (fun h => h.keys.card) h₁
  have vs : v.size=s.size := congrArg (fun h => h.keys.card) same
  have pos : 0<(Scan.push p.2 (qs.map Prod.snd)).2 := by cases qs with
    | nil => exact Nat.zero_lt_one
    | cons q qs => cases h : Scan.action p.2 q.2 (qs.map Prod.snd) <;> simp [Scan.push,h]
  refine ⟨t,all_.mono ?_ (by rw [us,vs];simp),same ▸ frame,head,data,?_⟩
  · let n := (Scan.push p.2 (qs.map Prod.snd)).2
    have eq : n=(n-1)+1 := by change 0<n at pos;omega
    have pay : finishPush.cost+3 ≤ (finishPush.cost+3)*n := by exact Nat.le_mul_of_pos_right _ pos
    change decision.cost+1+(perPop*(n-1)+1+1+finishPush.cost)≤(perPop+(finishPush.cost+3))*n
    rw [Nat.add_mul,show perPop*n=perPop*(n-1)+perPop by conv_lhs => rw [eq,Nat.mul_add,Nat.mul_one]]
    unfold perPop at *
    omega
  · intro j safe
    have off : j≠161 := by intro e;subst j;rcases safe with h|h <;> contradiction
    exact (regs _ off).trans (preserved _ safe)

end DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
