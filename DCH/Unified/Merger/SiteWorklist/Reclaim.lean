module

public import DCH.Unified.Merger.SiteWorklist.Stack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

def discardOpen : Splitter.Code :=
  RegisterMap.program Splitter.reclaimTreeRoutine Seed.disposeBank

def discard : Code :=
  ifEq 40 33 (discardOpen.bank 16) (physSplitter.reclaim.bank 16)

variable {s : State} {x : Site} {a b f : Rows 10}

theorem discard_runs (ld : Loaded s x.cell) (nil : s.reg 33 = .nil)
    (one : x.Owns a) (heap : s.heap = a ∪ b) (sep : a.Disjoint b) :
    ∃ t, discard.Runs s t (physSplitter.C*(1+a.keys.card)+1) s.size ∧
      t.heap = b ∧ t.reg 32 = s.reg 32 ∧ t.reg 33 = .nil ∧ t.reg 34 = s.reg 34 := by
  let u := s.base (R:=32) (K:=16)
  have aux (p : Splitter.Code) {v} (run : p.Runs u v (physSplitter.C*(1+a.keys.card)) s.size)
      (out : v.heap = b) :
      ∃ t, (p.bank 16).Runs s t (physSplitter.C*(1+a.keys.card)) s.size ∧
        t.heap = b ∧ t.reg 32 = s.reg 32 ∧ t.reg 33 = .nil ∧ t.reg 34 = s.reg 34 := by
    have go := p.bank_runs (s.extra (R:=32) (K:=16)) run
    unfold u at go
    rw [Store.extend_base] at go
    exact ⟨_,go,out,rfl,nil,rfl⟩
  unfold Site.Owns at one
  split at one
  · rename_i mode
    obtain ⟨c,r⟩ := one
    have root : u.reg 0 = x.cell.splitterHandle := ld.root
    rw [←root] at r
    obtain ⟨v,run,out⟩ := physSplitter.reclaim_runs u r heap sep
    obtain ⟨t,go,post⟩ := aux _ run out
    have ne : s.reg 40 ≠ s.reg 33 := by simp [ld.mode,mode,nil,Splitter.bitWord]
    exact ⟨t,(ifEq_false ne go).mono le_rfl (by simp),post⟩
  rename_i mode
  obtain ⟨p,r,_⟩ := one
  obtain ⟨ys,m,_,l,_⟩ := r.unpack
  let v := RegisterMap.gather Seed.disposeBank u
  have root : v.reg FingerTree24.reclaimRoot = x.cell.splitterHandle := ld.root
  have head : v.reg FingerTree24.reclaimHead = firstPtr ys := ld.first.trans (by
    simpa [FingerTree24SplitJoin.endWord,firstPtr] using l)
  have shape := Splitter.Full.shape m
  rw [←root] at shape
  obtain ⟨w,run,out⟩ := Splitter.reclaimTreeRoutine_runs shape head heap sep
  have go := RegisterMap.runs _ Seed.disposeBank u.reg run
  unfold v at go
  rw [RegisterMap.store_gather] at go
  have le := Nat.mul_le_mul_right (1+a.keys.card)
    (show 1000 ≤ physSplitter.C from Splitter.Full.cap_min)
  obtain ⟨t,call,post⟩ := aux _ (go.mono (by omega) le_rfl) out
  have e : s.reg 40 = s.reg 33 := by simp [ld.mode,mode,nil,Splitter.bitWord]
  exact ⟨t,(ifEq_true e call).mono le_rfl (by simp),post⟩

def sweepStep : Code := .seq 33 (pop.toRoutine 33) discard
def sweep : Code := repeatWhileNeq 32 33 33 sweepStep
def reclaimWorklistRoutine : Code := .seq 33 ((Step.clear 33).toRoutine 33) sweep

theorem sweep_runs {xs : List Site} (rep : WorklistRep f (s.reg 32) xs s.heap)
    (nil : s.reg 33 = .nil) :
    ∃ t k, sweep.Runs s t k s.size ∧ t.heap = f ∧ t.reg 32 = .nil ∧
      t.reg 34 = s.reg 34 ∧ k + (physSplitter.C+27)*f.keys.card ≤
        (physSplitter.C+27)*s.size + 1 := by
  induction xs generalizing s with
  | nil =>
    generalize ptr : s.reg 32 = w at rep
    generalize heap : s.heap = h at rep
    cases rep
    exact ⟨s,1,whileNeq_done (ptr.trans nil.symm),heap,ptr,rfl,by rw [Store.size,heap];omega⟩
  | cons x xs ih =>
    obtain ⟨u,a,b,go,ld,h,d,one,tail,n,o,sz⟩ := pop_runs rep
    obtain ⟨v,run,hv,ptr,null,save⟩ := discard_runs ld (n.trans nil) one h d
    obtain ⟨t,k,more,out,top,keep,cost⟩ := ih (s:=v) (by rw [hv,ptr];exact tail) null
    have ne : s.reg 32 ≠ s.reg 33 := by
      generalize e : s.reg 32 = w at rep
      generalize s.heap = g at rep
      cases rep
      simp [nil]
    have size : s.size = a.keys.card + v.size + 1 := by
      rw [sz,Store.size,Store.size,h,hv,FingerTree24Mut.rows_union_card d]
    have first := Routine.seq_runs 33 go run
    have vs := run.output_size
    refine ⟨t,_,(whileNeq_step (body:=sweepStep) ne first more).mono le_rfl (by omega),
      out,top,keep.trans (save.trans o),?_⟩
    rw [size]
    simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at cost ⊢
    omega

theorem reclaimWorklistRoutine_runs {xs : List Site}
    (rep : WorklistRep f (s.reg 32) xs s.heap) :
    ∃ t k, reclaimWorklistRoutine.Runs s t k s.size ∧ t.heap = f ∧ t.reg 32 = .nil ∧
      t.reg 34 = s.reg 34 ∧ k + (physSplitter.C+27)*f.keys.card ≤
        (physSplitter.C+27)*s.size + 3 := by
  let u := s.put 33 .nil
  have ini : ((Step.clear 33 : Micro).toRoutine 33).Runs s u 1 s.size := (Step.sound _ _ rfl).1
  obtain ⟨t,k,go,out,top,keep,cost⟩ := sweep_runs (s:=u)
    (by simpa +decide [u,Store.put] using rep : WorklistRep f _ xs _) (by simp [u,Store.put])
  have size : u.size = s.size := rfl
  rw [size] at cost
  exact ⟨t,_,(Routine.seq_runs 33 ini go).mono le_rfl (by omega),out,top,
    by simpa +decide [u,Store.put] using keep,by omega⟩

end DCH.Unified.Merger.SiteWorklist
