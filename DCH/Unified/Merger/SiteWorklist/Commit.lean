module

public import DCH.Unified.Merger.SiteWorklist.Write
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

def Stacks (base : Rows 10) (s : State) (xs ys : List Site) :=
  s.reg 33 = .nil ∧ ∃ g, WorklistRep base (s.reg 34) ys g ∧ WorklistRep g (s.reg 32) xs s.heap

variable {base g f a b : Rows 10} {xs ys : List Site} {x : Site}
    {s u : State} {i p q z : ℕ} {v : Projection}

theorem fork_runs (ctx : Context s x.cell) (pj : Projected s u v)
    (out : WorklistRep base (s.reg 34) ys g) (tail : WorklistRep g x.cell.nextSite xs f)
    (heap : s.heap = a ∪ b ∪ f) (d : a.Disjoint b) (sep : (a ∪ b).Disjoint f)
    (l : Rep (s.reg 0) (s.reg 24) (s.reg 25) (x.inner.take i) p a)
    (r : Rep (s.reg 7) (s.reg 8) (s.reg 9) (x.inner.drop (i-1)) q b) :
    ∃ t j, (forkStep.toRoutine 33).Runs u t 47 (u.size+2) ∧
      Stacks base t (childL x i v s p j :: childR x i v s q :: xs) ys := by
  let j := s.heap.keys.sup Nat.succ
  let right := childR x i v s q
  let left := childL x i v s p j
  let y := putRow u wiresR right.cell.row
  let k := y.heap.keys.sup Nat.succ
  let t := putRow y wiresL left.cell.row
  have ev : forkStep.exec u = some t := fork_exec ctx pj i p q
  have eq : y.heap = a ∪ (b ∪ f).insert j right.cell.row := by
    have fresh : j ∉ a := by
      intro m
      apply FingerTree24Mut.fresh_notMem_heap s.heap
      change j ∈ s.heap
      rw [heap]
      exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl m)))
    change u.heap.insert (u.heap.keys.sup Nat.succ) right.cell.row = _
    rw [pj.heap]
    change s.heap.insert j _ = _
    have ds := rows_disjoint_union_right.mpr ⟨d,(rows_disjoint_union_left.mp sep).1⟩
    rw [heap,rows_union_assoc,rows_union_comm ds,rows_insert_union fresh,
      rows_union_comm (FingerTree24Mut.rows_disjoint_insert_left (rows_disjoint_comm ds) fresh)]
  have fresh : j ∉ a ∪ (b ∪ f) := by
    rw [←rows_union_assoc,←heap]
    exact FingerTree24Mut.fresh_notMem_heap _
  rw [Finmap.mem_union,not_or] at fresh
  obtain ⟨af,bf⟩ := rows_disjoint_union_left.mp sep
  have dis : a.Disjoint ((b ∪ f).insert j right.cell.row) := by
    intro h m n
    rcases Finmap.mem_insert.mp n with rfl|n
    · exact fresh.1 m
    exact (rows_disjoint_union_right.mpr ⟨d,af⟩) h m n
  have jr : right.Owns b := ⟨q,r,rfl⟩
  have kl : left.Owns a := ⟨p,l,rfl⟩
  have res : WorklistRep g (.ptr k) (left::right::xs) (y.heap.insert k left.cell.row) := by
    have n : k ∉ y.heap := FingerTree24Mut.fresh_notMem_heap _
    rw [eq] at n ⊢
    exact .cons kl (.cons jr tail bf fresh.2) dis n
  refine ⟨t,j,(Step.sound _ _ ev).1,?_,g,?_,res⟩
  · simpa +decide [t,y,putRow,wiresR,wiresL,Store.put,pj.keep 33 (by decide)
      (by decide) (by decide) (by decide)] using ctx.nil
  simpa +decide [t,y,putRow,wiresR,wiresL,Store.put,pj.keep 34 (by decide)
    (by decide) (by decide) (by decide)] using out

def publish : Micro := .seq (.const 1 29) (write wiresOut)

theorem publish_runs (ctx : Context s x.cell)
    (out : WorklistRep base (s.reg 34) ys g) (tail : WorklistRep g x.cell.nextSite xs f)
    (heap : s.heap = a ∪ f) (sep : a.Disjoint f)
    {c : ProtectedColoring x.inner.length} (closed : physSplitter.closed (s.reg 0) x.inner c z a) :
    ∃ t, (publish.toRoutine 33).Runs s t 25 (s.size+1) ∧
      Stacks base t xs (paused x s z :: ys) := by
  let u := s.put 29 (.scalar 1)
  let i := s.heap.keys.sup Nat.succ
  let y := paused x s z
  let t := putRow u wiresOut y.cell.row
  have ctx' : Context u x.cell := by
    exact ⟨ctx.next,ctx.nil,ctx.left,ctx.right,ctx.head,ctx.tail,ctx.polarity⟩
  have ev : publish.exec s = some t := publish_exec ctx' (by simp [u,Store.put]) z
  have n : i ∉ a ∪ f := heap ▸ FingerTree24Mut.fresh_notMem_heap s.heap
  have dg : a.Disjoint g := fun j m l => sep j m (tail.sub l)
  have ng : i ∉ a ∪ g := by
    intro m
    exact n (Finmap.mem_union.mpr ((Finmap.mem_union.mp m).imp_right tail.sub))
  have owns : y.Owns a := ⟨c,closed⟩
  refine ⟨t,(Step.sound _ _ ev).1,?_,(a ∪ g).insert i y.cell.row,?_,?_⟩
  · simp +decide [t,putRow,u,wiresOut,Store.put,ctx.nil]
  · change WorklistRep base (.ptr i) (y::ys) _
    exact .cons owns out dg ng
  change WorklistRep _ _ _ (s.heap.insert i y.cell.row)
  rw [heap,show t.reg 32 = x.cell.nextSite by simp +decide [t,putRow,u,wiresOut,Store.put,ctx.next]]
  exact (tail.grow sep).addRow n _

end DCH.Unified.Merger.SiteWorklist
