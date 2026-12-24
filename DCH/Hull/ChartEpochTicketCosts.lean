module

public import DCH.Hull.ChartEpochTicketCostBook
import Mathlib.Tactic

/-! A history witness records the accumulated cost of the actual physical journal. It lives only in Prop and is preserved by extending the dictionary. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

variable {b t : TicketBook} {M past : ℕ}
  {s : TaggedPhase hs base b j} {a : State hs baseHeap j}

def accrued (s : TaggedPhase hs base b j) (M : ℕ) (past : ℕ) : Prop :=
  ∃ (n : Dynamic.Local hs base b.decode b.tag j) (ps : List Point)
    (sc : List SCall) (cs : List SecondaryCall) (tm prim : ℕ),
    n.outer=s.frame ∧ SymbolicTrace n s.idx ps s.deletes sc cs s.spent tm prim ∧
    (↑ps.toFinset : Set Point)⊆b.domain ∧
    invoice M (bookConfig b j) (Sentinels.Symbolic.empty base) sc=past

theorem accrued.exists (s : TaggedPhase hs base b j) (M : ℕ) : ∃p,accrued s M p := by
  obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,sub⟩ := s.history
  exact ⟨_,n,ps,sc,cs,tm,prim,eq,tr,sub,rfl⟩

def allotment (s : TaggedPhase hs base b j) (M : ℕ) :=
  extraRate M*(s.count*j+s.deletes*(baseCost (j^4))^2)

theorem accrued.le (h : accrued s M past) (big : 256≤j) : past≤allotment s M := by
  obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,_,rfl⟩ := h
  have pay := epoch_allowance (c:=bookConfig b j) M big tr
  have len : n.outer.epoch.count=ps.length := tr.plain.volume.1.entries.1.counts.1
  rw [eq] at len
  rw [←len] at pay
  exact pay

theorem accrued.extend (h : accrued s M past) (e : b.Extends t) :
    accrued (s.rebase e) M past := by
  obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,scope,eq⟩ := h
  obtain ⟨n',cs',tm',same,history⟩ := (tr.reticket b.domain {i | i<b.next} scope
    (fun p m => ⟨(e.tag p m).symm,(b.named m).1⟩) (fun i m => (e.decode i m).symm)).2
  exact ⟨n',ps,sc,cs',tm',prim,same.trans fields,history,scope.trans e.old,
    (reticket_invoice tr scope e M).symm.trans eq⟩

theorem invoice_append (M : ℕ) (c : Config) (idx : Buckets.Epoch) (xs ys : List SCall) :
    invoice M c idx (xs++ys)=invoice M c idx xs+
      invoice M c (ExecSymbolic base c.point c.tag c.exponent idx xs).ret.data ys := by
  induction xs generalizing idx with
  | nil => exact (Nat.zero_add _).symm
  | cons cmd xs ih =>
    rw [List.cons_append,invoice,ih,invoice,Nat.add_assoc]
    rfl

theorem accrued.install (h : accrued s M past) (p : Point) (big room fresh permit) :
    let z := s.frame.add p big room fresh
    accrued (s.install p big room fresh permit).ret M
      (past+invoice M (bookConfig b j) s.idx (z.data.emit b.tag).ret) := by
  obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,sub,pay⟩ := h
  cases n with | mk f t ok safe =>
    dsimp only at eq
    subst f
    let a : Dynamic.Local hs base b.decode b.tag j := ⟨s.frame,t,ok,safe⟩
    have step := SymbolicTrace.add tr p big room fresh (b.named permit).2
    refine ⟨(a.insert p big room fresh (b.named permit).2).ret,ps++[p],_,_,_,_,rfl,step,?_,?_⟩
    · intro x m
      rcases List.mem_append.mp (List.mem_toFinset.mp m) with old|new_
      · exact sub (List.mem_toFinset.mpr old)
      · exact List.mem_singleton.mp new_ ▸ permit
    · let z := s.frame.add p big room fresh
      have first : (ExecSymbolic base (bookConfig b j).point (bookConfig b j).tag
        (bookConfig b j).exponent (Sentinels.Symbolic.empty base) sc).ret.data=s.idx := tr.index
      rw [invoice_append,pay,first]
      dsimp only
      rw [(z.data.emit_ok b.tag).1]

theorem accrued.remove (h : accrued s M past) (p : Point) (big member) :
    let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p member)
    let z := s.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
    accrued (s.remove p big member).ret M
      (past+invoice M (bookConfig b j) s.idx (z.data.emit b.tag).ret) := by
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p member)
  let z := s.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,sub,pay⟩ := h
  cases n with | mk f t ok safe =>
    dsimp only at eq
    subst f
    let a : Dynamic.Local hs base b.decode b.tag j := ⟨s.frame,t,ok,safe⟩
    have step := SymbolicTrace.erase tr k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
    refine ⟨(a.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono).ret,
      ps,_,_,_,_,rfl,step,sub,?_⟩
    have first : (ExecSymbolic base (bookConfig b j).point (bookConfig b j).tag
      (bookConfig b j).exponent (Sentinels.Symbolic.empty base) sc).ret.data=s.idx := tr.index
    rw [invoice_append,pay,first]
    dsimp only
    rw [(z.data.emit_ok b.tag).1]

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
