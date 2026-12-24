module

public import DCH.Unified.Merger.MergerReplace.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Probe
open SplitterIO SymbolicApply
open Color (port)
open Splitter (values)
open FingerTree24SplitJoin (Rep)

def normalize (P : Routine Color.R 10) :=
  Routine.seq (port 27) P (finish.bank MarkRegs)

variable {s : Color.State} {es : Entries} {c : ProtectedColoring es.length}
    {base frame h : Rows 10} {side : Bool} {ps : List Point} {xs : List Item}

theorem normalize_runs {P : Routine Color.R 10} {t : Color.State} {work peak q : ℕ}
    (run : P.Runs s t work peak) (reply : Reply physSplitter.closed physSplitter.scale es c t frame q) :
    ∃ v z k, (normalize P).Runs s v k peak ∧ Partition es c (v.base (R:=32) (K:=MarkRegs)) frame z ∧
      k+(1+oracleCost)*z ≤ work+(1+oracleCost)*q + ((1+oracleCost)*(trimCost+15)+1) := by
  obtain ⟨u,z,w,fix',out,bill⟩ := finish_runs reply
  have lifted := finish.bank_runs (t.extra (R:=32) (K:=MarkRegs)) fix'
  rw [Store.extend_base] at lifted
  refine ⟨_,z,_,(Routine.seq_runs (port 27) run lifted).mono le_rfl
    (max_le le_rfl run.output_size),by rw [Store.base_extend]; exact out,?_⟩
  have fee := Splitter.Full.weighted (c:=oracleCost) bill
  rw [Nat.mul_add (1+oracleCost) q] at fee
  omega

def queryPartition := normalize routine

theorem queryPartition_runs {p : ℕ} {old next : ProtectedColoring (values xs).length}
    {red blue : SymShortcut}
    (tree : physSplitter.closed (s.reg (port 0)) (values xs) old p h)
    (data : Seed.Payloads base side ps xs) (inc : Seed.Contains base frame)
    (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame) (shrink : old.Shrinks next)
    (r : Line frame (s.reg (port 4)) red) (b : Line frame (s.reg (port 5)) blue)
    (colors : Colors side ps red blue next) :
    ∃ t z k, queryPartition.Runs s t k (frame.keys.card + physSplitter.C*(1+ps.length)) ∧
      Partition (values xs) next (t.base (R:=32) (K:=MarkRegs)) frame z ∧
      k+(1+oracleCost)*z ≤ (1+oracleCost)*(p+physSplitter.C+trimCost+15)+1 := by
  obtain ⟨v,q,w,run,reply,bill⟩ := query_runs tree data inc heap dis shrink r b colors
  obtain ⟨t,z,k,go,out,price⟩ := normalize_runs run reply
  refine ⟨t,z,k,go,out,?_⟩
  rw [Nat.add_assoc (p+physSplitter.C),Nat.mul_add (1+oracleCost) (p+physSplitter.C)]
  omega

private theorem payload_eq {ys : List Item} (a : Seed.Payloads base side ps xs)
    (same : values ys = values xs) : Seed.Payloads base side ps ys := by
  unfold Seed.Payloads at *
  induction a generalizing ys with
  | nil =>
    simp [values] at same
    subst ys
    exact .nil
  | @cons x p xs ps h _ ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨eq,tl⟩ := List.cons.inj same
      have key : y.key = x.key := congrArg Prod.fst eq
      have ptr : y.payload = x.payload := congrArg Prod.snd eq
      exact .cons (by rw [key,ptr];exact h) (ih tl)

theorem unpack {w lo hi : Word} {p : ℕ} (rep : Rep w lo hi (values xs) p h)
    (a : Seed.Payloads base side ps xs) :
    ∃ ys, OpenShape w ys p h ∧ lo = firstPtr ys ∧ hi = lastPtr ys ∧
      Seed.Payloads base side ps ys := by
  obtain ⟨ys,model,e,l,r⟩ := rep.unpack
  refine ⟨ys,?_,by simpa [FingerTree24SplitJoin.endWord,firstPtr] using l,
    by simpa [FingerTree24SplitJoin.endWord,lastPtr] using r,payload_eq a e⟩
  rcases model with ⟨rfl,rfl,rfl,rfl⟩ | ⟨_,rfl,t⟩
  · exact .empty
  exact .live t

theorem payload_halves (a : Seed.Payloads base side ps xs) (i : ℕ) :
    Seed.Payloads base side (ps.take i) (xs.take i) ∧
      Seed.Payloads base side (ps.drop i) (xs.drop i) := by
  unfold Seed.Payloads at *
  induction a generalizing i with
  | nil => simp
  | cons h t ih =>
    cases i with
    | zero => exact ⟨.nil,.cons h t⟩
    | succ n => exact ⟨.cons h (ih n).1,(ih n).2⟩

/-- On a hit, the two disjoint trees are eligible to be published as
open handles over successive parts of the original tagged source. -/
theorem Partition.handles {color : ProtectedColoring (values xs).length}
    {t : Splitter.Mem} {z band : ℕ}
    (a : Partition (values xs) color t frame z)
    (pay : Seed.Payloads base side ps xs) (hit : ∃ i, color.Uncolored i)
    (leftNext rightNext : Word) :
    ∃ i l r p q, color.Uncolored i ∧ t.heap = l ∪ r ∪ frame ∧
      l.Disjoint r ∧ (l ∪ r).Disjoint frame ∧
      Handle base band leftNext ⟨side,ps.take i⟩
        (descriptor band leftNext .nil (t.reg 29) (t.reg 30) (t.reg 31)
          (.scalar (ps.take i).length)) p l ∧
      Handle base band rightNext ⟨side,ps.drop i⟩
        (descriptor band rightNext .nil (t.reg 0) (t.reg 24) (t.reg 25)
          (.scalar (ps.drop i).length)) q r ∧ z = p+q := by
  rcases a with ⟨_,none,_⟩ | ⟨i,_,l,r,p,q,valid,_,heap,dis,sep,x,y,eq⟩
  · exact (none _ hit.choose_spec).elim
  obtain ⟨pl,pr⟩ := payload_halves pay i
  rw [show (values xs).take i = values (xs.take i) by simp [values]] at x
  rw [show (values xs).drop i = values (xs.drop i) by simp [values]] at y
  obtain ⟨ls,u,first,last,payL⟩ := unpack x pl
  obtain ⟨rs,v,lo,hi,payR⟩ := unpack y pr
  refine ⟨i,l,r,physSplitter.scale*p,physSplitter.scale*q,valid,heap,dis,sep,?_,?_,
    eq.trans (Nat.mul_add ..)⟩
  · have len : ls.length = (ps.take i).length := List.Forall₂.length_eq payL
    rw [first,last,← len]
    exact .opened u payL
  have len : rs.length = (ps.drop i).length := List.Forall₂.length_eq payR
  rw [lo,hi,← len]
  exact .opened v payR

end Probe

end DCH.Unified.Merger.MergerReplace
