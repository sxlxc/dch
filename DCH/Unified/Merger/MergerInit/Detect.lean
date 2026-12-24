module

public import DCH.Unified.Merger.MergerInit.Stack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Machine

def check (i j k l : R) : Step 16 10 :=
  .ifEq 10 i (.ifEq 11 j (.ifEq 12 k (.ifEq 13 l emit .skip) .skip) .skip) .skip

def dispatch : Step 16 10 :=
  .ifEq 10 14 (check 14 15 15 14) (check 15 14 14 15)

def detect := seq (orient 1 3 0 10) (seq (orient 1 3 2 11)
  (seq (orient 0 2 1 12) (seq (orient 0 2 3 13) (lift (dispatch.toRoutine 8)))))

variable {a b : Segment} {s : Mem} {f : Rows 10} {es : List Event}

structure Results (s : Mem) (a b : Segment) : Prop where
  pos : s.reg 14 = value .gt
  neg : s.reg 15 = value .lt
  first : s.reg 10 = value (turn b.1 b.2 a.1)
  second : s.reg 11 = value (turn b.1 b.2 a.2)
  third : s.reg 12 = value (turn a.1 a.2 b.1)
  fourth : s.reg 13 = value (turn a.1 a.2 b.2)

theorem dispatch_exec (res : Results s a b) :
    dispatch.exec s = some (if rises a b || rises b a then emitted s else s) := by
  simp only [dispatch,check,Step.exec,res.pos,res.neg,res.first,res.second,res.third,res.fourth,
    value_inj,emit_exec res.pos,rises,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  split_ifs <;> grind

structure Kept (s t : Mem) : Prop where
  inc : Seed.Contains s.heap t.heap
  reg : ∀ i : R, i < 10 → i ≠ 6 → i ≠ 7 → t.reg i = s.reg i
  pos : t.reg 14 = s.reg 14
  neg : t.reg 15 = s.reg 15

theorem dispatch_runs (res : Results s a b) (q : Quad s a b) (st : Stack f s.heap (s.reg 7) es) :
    ∃ t, Run (lift (dispatch.toRoutine 8)) s t 22 (s.size+1) ∧ Kept s t ∧
      Stack f t.heap (t.reg 7) (es ++ (crossing a b).toList) := by
  refine ⟨_,bank (Step.sound _ _ (dispatch_exec res)).1,?_⟩
  unfold crossing
  split
  · rename_i h
    have fr : s.heap.keys.sup Nat.succ ∉ s.heap := fresh_notMem_heap _
    have flag : s.reg 10 = value (if rises a b then .gt else .lt) := by
      rw [res.first];congr 1
      simp only [Bool.or_eq_true,rises,Bool.and_eq_true,beq_iff_eq] at h ⊢
      split <;> grind
    refine ⟨⟨?_,?_,by simp +decide [emitted,Store.put],by simp +decide [emitted,Store.put]⟩,
      emit_stack st q flag⟩
    · intro j v l
      exact (Finmap.lookup_insert_of_ne _ (fun (e : j = s.heap.keys.sup Nat.succ) => fr (e ▸ Finmap.mem_iff.mpr ⟨v,l⟩))).trans l
    intro i _ n m
    simp [emitted,Store.put,n,m]
  exact ⟨⟨fun _ _ => id,fun _ _ _ _ => rfl,rfl,rfl⟩,by simpa using st⟩

def detectCost := 4*predClock polyOrient + 110

theorem detect_runs (q : Quad s a b) (st : Stack f s.heap (s.reg 7) es)
    (pos : s.reg 14 = value .gt) (neg : s.reg 15 = value .lt) :
    ∃ t, Run detect s t detectCost (s.size+1) ∧ Kept s t ∧
      Stack f t.heap (t.reg 7) (es ++ (crossing a b).toList) := by
  let u := s.put 10 (value (turn b.1 b.2 a.1))
  let v := u.put 11 (value (turn b.1 b.2 a.2))
  let w := v.put 12 (value (turn a.1 a.2 b.1))
  let z := w.put 13 (value (turn a.1 a.2 b.2))
  have keep (i : R) (h : i < 10) : z.reg i = s.reg i := by
    fin_cases i <;> simp +decide [z,w,v,u,Store.put] at h ⊢
  have up : Quad u a b := by
    have ⟨e,g,j,k⟩ := q
    constructor <;> simp +decide [u,Store.put] <;> assumption
  have vp : Quad v a b := by
    rcases up with ⟨e,g,j,k⟩;constructor <;> simp +decide [v,Store.put] <;> assumption
  have wp : Quad w a b := by
    rcases vp with ⟨e,g,j,k⟩;constructor <;> simp +decide [w,Store.put] <;> assumption
  have zp : Quad z a b := by
    rcases wp with ⟨e,g,j,k⟩;constructor <;> simp +decide [z,Store.put] <;> assumption
  have res : Results z a b := by
    constructor <;> simp +decide [z,w,v,u,Store.put,pos,neg]
  obtain ⟨t,go,k,out⟩ := dispatch_runs res zp (by rw [keep 7 (by decide)];exact st)
  have run := (orient_runs 10 q.z q.w q.x).then ((orient_runs 11 up.z up.w up.y).then
    ((orient_runs 12 vp.x vp.y vp.z).then ((orient_runs 13 wp.x wp.y wp.w).then go)))
  refine ⟨t,run.mono (by unfold detectCost;omega) ?_,
    ⟨k.inc,fun i h n m => (k.reg i h n m).trans (keep i h),k.pos.trans (res.pos.trans pos.symm),
      k.neg.trans (res.neg.trans neg.symm)⟩,out⟩
  change max s.size (max s.size (max s.size (max s.size (s.size+1)))) ≤ _
  omega

end Machine
end DCH.Unified.Merger.MergerInit
