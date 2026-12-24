module

public import DCH.Unified.Merger.MergerInit.Detect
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

def nextPoint (cur next : Word) := if next = .nil then cur else next

inductive Stream (h : Rows 10) : Word → List Segment → Prop
  | nil : Stream h .nil []
  | cons {i r a A} (lk : h.lookup i = some r)
      (p : TaggedPointRow h i a.1) (q : point h (nextPoint (.ptr i) (r 4)) a.2)
      (tail : Stream h (r 4) A) : Stream h (.ptr i) (a::A)

variable {h f : Rows 10} {w : Word} {a b : Segment} {A B : List Segment}
    {s : Mem} {es : List Event}

theorem stream {xs : List TaggedPoint} (a : Renew.Cursor h w xs) : Stream h w (segments xs) := by
  obtain ⟨ys,path,pts,rfl⟩ := a.points
  clear a
  induction ys generalizing w with
  | nil => change w = .nil at path;rw [path];exact .nil
  | cons y ys ih =>
    obtain ⟨rfl,v,lk,tail⟩ := path
    rw [List.map_cons,segments]
    refine .cons lk (pts y List.mem_cons_self) ?_ (ih tail (fun _ m => pts _ (.tail _ m)))
    cases ys with
    | nil =>
      change v 4 = .nil at tail
      exact ⟨y.1,by simp [nextPoint,tail],pts y List.mem_cons_self⟩
    | cons z zs =>
      obtain ⟨eq,_⟩ := tail
      exact ⟨z.1,by simp [nextPoint,eq],pts z (.tail _ List.mem_cons_self)⟩

theorem point.mono {p} (a : point h w p) (inc : Seed.Contains h f) : point f w p := by
  obtain ⟨i,e,r,l,v⟩ := a
  exact ⟨i,e,r,inc _ _ l,v⟩

theorem Stream.mono (a : Stream h w A) (inc : Seed.Contains h f) : Stream f w A := by
  induction a with
  | nil => exact .nil
  | cons l p q _ ih =>
    obtain ⟨v,rd,z⟩ := p
    exact .cons (inc _ _ l) ⟨v,inc _ _ rd,z⟩ (q.mono inc) ih

theorem Stream.peek (x : Stream h w (a::A)) :
    ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧ point h w a.1 ∧
      point h (nextPoint w (r 4)) a.2 ∧ Stream h (r 4) A := by
  cases x with
  | cons l p q tail => exact ⟨_,_,rfl,l,⟨_,rfl,p⟩,q,tail⟩

structure Config (s : Mem) (f : Rows 10) (A B : List Segment) (es : List Event) : Prop where
  left : Stream s.heap (s.reg 0) A
  right : Stream s.heap (s.reg 1) B
  out : Stack f s.heap (s.reg 7) es
  nil : s.reg 8 = .nil
  pos : s.reg 14 = value .gt
  neg : s.reg 15 = value .lt

def fetch : Step 16 10 := .seqList [.read 0 4 4,.read 1 4 5,
  .ifEq 4 8 (.copy 0 2) (.copy 4 2),.ifEq 5 8 (.copy 1 3) (.copy 5 3)]

def move : Step 16 10 := .ifEq 10 14 (.copy 5 1) (.copy 4 0)

def step := seq (lift (fetch.toRoutine 8)) (seq detect
  (seq (compareX 2 3 10) (lift (move.toRoutine 8))))

def rate := detectCost + predClock polyCmpX + 40

theorem step_runs (c : Config s f (a::A) (b::B) es) :
    ∃ t, Run step s t rate (s.size+1) ∧
      Config t f (if before a.2 b.2 then A else a::A) (if before a.2 b.2 then b::B else B)
        (es ++ (crossing a b).toList) ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨i,r,ix,lk,x,y,l⟩ := c.left.peek
  obtain ⟨j,v,jx,rd,z,w,g⟩ := c.right.peek
  let u := (((s.put 4 (r 4)).put 5 (v 4)).put 2 (nextPoint (s.reg 0) (r 4))).put 3
    (nextPoint (s.reg 1) (v 4))
  have ev : fetch.exec s = some u := by
    by_cases hl : r 4 = .nil <;> by_cases hr : v 4 = .nil <;>
      simp +decide [fetch,Step.seqList,Step.exec,ix,jx,lk,rd,c.nil,u,Store.put,nextPoint,hl,hr]
  have read : Run (lift (fetch.toRoutine 8)) s u 9 s.size := bank (Step.sound _ _ ev).1
  have q : Quad u a b := by
    constructor <;> simp +decide [u,Store.put] <;> assumption
  obtain ⟨m,run,k,out⟩ := detect_runs q (f:=f) (es:=es)
    (by simpa +decide [u,Store.put] using c.out) (by simp +decide [u,Store.put,c.pos])
    (by simp +decide [u,Store.put,c.neg])
  have reg (i : R) (h : i < 6) : m.reg i = u.reg i :=
    k.reg i (lt_trans h (by decide)) h.ne (ne_of_lt (lt_trans h (by decide)))
  have h0 : m.reg 0 = s.reg 0 := by rw [reg 0 (by decide)];simp +decide [u,Store.put]
  have h1 : m.reg 1 = s.reg 1 := by rw [reg 1 (by decide)];simp +decide [u,Store.put]
  have h4 : m.reg 4 = r 4 := by rw [reg 4 (by decide)];simp +decide [u,Store.put]
  have h5 : m.reg 5 = v 4 := by rw [reg 5 (by decide)];simp +decide [u,Store.put]
  have h8 : m.reg 8 = .nil := by rw [k.reg 8 (by decide) (by decide) (by decide)];simp +decide [u,Store.put,c.nil]
  have h14 : m.reg 14 = value .gt := by rw [k.pos];simp +decide [u,Store.put,c.pos]
  have h15 : m.reg 15 = value .lt := by rw [k.neg];simp +decide [u,Store.put,c.neg]
  have hy : point m.heap (m.reg 2) a.2 := by rw [reg 2 (by decide)]; exact q.y.mono k.inc
  have hw : point m.heap (m.reg 3) b.2 := by rw [reg 3 (by decide)]; exact q.w.mono k.inc
  let n := m.put 10 (value (cmp a.2 b.2))
  let t := if before a.2 b.2 then n.put 0 (r 4) else n.put 1 (v 4)
  have mv : move.exec n = some t := by
    by_cases h : cmp a.2 b.2 = .gt <;>
      simp +decide [move,Step.exec,n,t,Store.put,h14,h4,h5,before,value_inj,h]
  have last : Run (lift (move.toRoutine 8)) n t 2 m.size := bank (Step.sound _ _ mv).1
  have sz : m.size ≤ s.size+1 := (run (fun _ => .nil)).choose_spec.output_size
  refine ⟨t,(read.then (run.then ((compareX_runs 10 hy hw).then last))).mono
    (by unfold rate;omega) ?_,?_⟩
  · change max s.size (max (s.size+1) (max m.size m.size)) ≤ _;omega
  have inc : Seed.Contains s.heap m.heap := k.inc
  constructor
  case right =>
    have h9 : m.reg 9 = s.reg 9 := by rw [k.reg 9 (by decide) (by decide) (by decide)];simp +decide [u,Store.put]
    unfold t;split <;> simp +decide [n,Store.put,h9]
  by_cases e : before a.2 b.2 = true
  · simp only [e,↓reduceIte,t]
    constructor <;> simp +decide [n,Store.put,h1,h8,h14,h15]
    · exact l.mono inc
    · exact c.right.mono inc
    exact out
  simp only [e,t]
  constructor <;> simp +decide [n,Store.put,h0,h8,h14,h15]
  · exact c.left.mono inc
  · exact g.mono inc
  exact out

end Machine
end DCH.Unified.Merger.MergerInit
