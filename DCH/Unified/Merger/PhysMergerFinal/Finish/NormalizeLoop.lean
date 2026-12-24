module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeLinks
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFootprint
import Mathlib.Tactic

/-! Normalize a chain while keeping its descriptors and the frame fixed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open CertRefine hiding Program Mem Row
open FingerTree24Mut (Step)
open SplitterFast TwoPhaseEngine Fusion
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open Refine (StackRows)
def loop : Machine := repeatWhileNeq cursor (port 0) (port 27) withPrev

theorem headers (stack : StackRows h zs)
    (keep : ∀ z ∈ zs, g.lookup z.addr = h.lookup z.addr) : StackRows g zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,lk⟩,rest⟩ := stack
    exact ⟨⟨p,(keep z List.mem_cons_self).trans lk⟩,ih rest (fun _ m => keep _ (.tail _ m))⟩

theorem addresses (chain : List.Forall₂ Change zs ys) :
    ys.map SiteData.addr = zs.map SiteData.addr := by
  induction chain with
  | nil => rfl
  | cons change _ ih => rw [List.map_cons,List.map_cons,change.addr,ih]

theorem member (m : z ∈ zs) (i) (hi : i ∈ z.ids) : i ∈ zs.flatMap SiteData.ids :=
  List.mem_flatMap.mpr ⟨z,m,hi⟩

theorem through {u : Heap} {is js : List ℕ}
    (left : Region h f is) (right : Region g f js)
    (tail : Region f u (zs.flatMap SiteData.ids))
    (stack : StackRows h zs) (clean : ∀ z ∈ zs, Clean h z) :
    StackRows g zs ∧ ∀ z ∈ zs, Clean g z := by
  have eq (z) (m : z ∈ zs) (i) (hi : i ∈ SiteData.ids z) : g.lookup i = h.lookup i := by
    have mem := (tail.domain i).mpr (.inl (member m _ hi))
    exact (Refine.projected right i mem).symm.trans (Refine.projected left i mem)
  exact ⟨headers stack (fun _ m => eq _ m _ List.mem_cons_self),
    fun z m => (clean _ m).move (eq z m)⟩

def room (zs : List SiteData) := (zs.map extra).sum
def unitPrice := fee + 14

structure Stack (s t : State) (f : Heap) (zs ys : List SiteData) (k : ℕ) : Prop where
  run : loop.Runs s t k (s.size + room zs)
  reg : Region t.heap f (ys.flatMap SiteData.ids)
  rows : StackRows t.heap ys
  prev : Predecessors t.heap (s.reg (port 1)) (ys.map SiteData.addr)
  clean : ∀ z ∈ ys, Clean t.heap z
  zero : t.reg (port 0) = .nil
  bank : saved t = Function.update (saved s) (arg 9) .nil
  chain : List.Forall₂ Change zs ys
  cost : k + archiveReserve ys ≤ archiveReserve zs + unitPrice*zs.length + 1

theorem loop_runs (head : saved s (arg 9) = front (zs.map SiteData.addr))
    (zero : s.reg (port 0) = .nil)
    (reg : Region s.heap f (zs.flatMap SiteData.ids))
    (stack : StackRows s.heap zs) (clean : ∀ z ∈ zs, Clean s.heap z) :
    ∃ t ys k, Stack s t f zs ys k := by
  induction zs generalizing s f with
  | nil =>
    change s.reg cursor = .nil at head
    have nil : saved s (arg 9) = .nil := head
    exact ⟨s,[],_,(whileNeq_done (head.trans zero.symm)).mono le_rfl (Nat.le_add_right _ _),
      reg,stack,trivial,clean,zero,by rw [←nil,Function.update_eq_self],.nil,by simp [archiveReserve]⟩
  | cons z zs ih =>
    change s.reg cursor = .ptr z.addr at head
    have ne : s.reg cursor ≠ s.reg (port 0) := by rw [head,zero];simp
    obtain ⟨⟨p,lk⟩,rest⟩ := stack
    rw [List.flatMap_cons] at reg
    obtain ⟨g,left,right⟩ := reg.partition
    obtain ⟨u,y,k,go,part,ok,rd,change,nil,prior,bank,bill⟩ :=
      linkedStep head lk (clean z List.mem_cons_self) left
    obtain ⟨rows,keep⟩ := through left part right rest (fun _ m => clean _ (.tail _ m))
    obtain ⟨a,tail,one⟩ := (part.compose right).move.partition
    have cur : saved u (arg 9) = front (zs.map SiteData.addr) := by rw [bank,Function.update_self];rfl
    obtain ⟨t,ys,n,out⟩ := ih cur nil tail rows keep
    have frame (i) (m : i ∈ y.ids) : t.heap.lookup i = u.heap.lookup i := by
      have mem := (one.domain _).mpr (.inl m)
      exact (Refine.projected out.reg i mem).symm.trans (Refine.projected tail i mem)
    refine ⟨t,y::ys,_,(whileNeq_step ne go out.run).mono le_rfl ?_,(out.reg.compose one).move,
      ⟨⟨s.reg (port 1),?_⟩,out.rows⟩,⟨⟨_,(frame _ List.mem_cons_self).trans rd,rfl⟩,
        by rw [←prior]; exact out.prev⟩,?_,out.zero,?_,.cons change out.chain,?_⟩
    · have := go.output_size
      rw [show room (z::zs) = extra z + room zs by simp [room]]
      omega
    · rw [frame _ List.mem_cons_self,rd]
      simp only [Refine.stackHead,addresses out.chain]
    · intro w m
      rcases List.mem_cons.mp m with rfl|m
      · exact ok.move frame
      exact out.clean w m
    · rw [out.bank,bank,Function.update_idem]
    have eb := out.cost
    simp only [archiveReserve,List.map_cons,List.sum_cons,List.length_cons,unitPrice,Nat.mul_succ] at eb ⊢
    omega

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
