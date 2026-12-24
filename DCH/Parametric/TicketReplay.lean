module

public import DCH.Parametric.TicketUpdates
public import DCH.Parametric.GlobalQueries
public import DCH.Parametric.OnlineTickets

/-! Ticket allocation is transparent to the prior execution. The same
physical state has an equal-time history in any extended directory,
so rebasing preserves the amortized accounting without replay at run time. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point next : ℕ→Point} {tag tag' : Point→ℕ} {j : ℕ}

theorem TicketBook.Extends.agrees {s t : TicketBook} (e : s.Extends t) : AgreesOn s.decode t.decode s.tag t.tag s.domain :=
  fun p m => ⟨(e.tag p m).symm,(e.decode _ (s.named m).1).symm⟩

namespace Dynamic

structure Same (s : Dynamic hs A hp point tag j) (t : Dynamic hs A hp next tag' j) : Prop where
  outer : s.outer=t.outer
  index : s.index=t.index

theorem Same.ext {s t : Dynamic hs A hp point tag j} (rel : Same s t) : s=t := by
  cases s;cases t;obtain ⟨x,y⟩ := rel;dsimp only at x y;cases x;cases y;rfl

theorem CostTrace.replay {s : Dynamic hs A hp point tag j} {ps d cs w prim} (run : CostTrace s ps d cs w prim)
    (same : AgreesOn point next tag tag' (↑ps.toFinset : Set Point)) :
    ∃ (t : Dynamic hs A hp next tag' j) (cs' : List SecondaryCall),Same s t ∧ CostTrace t ps d cs' w prim := by
  induction run with
  | start base => exact ⟨_,[],⟨rfl,rfl⟩,.start base⟩
  | @add s ps d cs w b prev p big room fresh tk ih =>
    have old (q) (m : q∈ps.toFinset) : q∈(ps++[p]).toFinset :=
      List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp m))
    have current (q) (m : q∈Insert.insert p s.outer.epoch.lines) : q∈(ps++[p]).toFinset := by
      rcases Finset.mem_insert.mp m with rfl|m
      · simp
      · exact old _ (prev.live m)
    obtain ⟨t,cs',eq,first⟩ := ih (same.weaken old)
    have support := add_relabel s p big room fresh tk (same.weaken current)
    have name := same p (show p∈(ps++[p]).toFinset by simp)
    have renamed : next (tag' p)=p := by rw [←name.1,←name.2,tk]
    cases s with | mk f idx st ss =>
      cases t with | mk f' idx' tt ts =>
        obtain ⟨fields,tab⟩ := eq;dsimp only at fields tab;subst f';subst idx'
        let before : Dynamic hs A hp point tag j := ⟨f,idx,st,ss⟩
        let after_ : Dynamic hs A hp next tag' j := ⟨f,idx,tt,ts⟩
        let z := f.add p big room fresh
        change applyAdded hp point tag (degree j) idx z.data=applyAdded hp next tag' (degree j) idx z.data at support
        have duration : (before.insert p big room fresh tk).time=(after_.insert p big room fresh renamed).time :=
          congrArg (fun a : TimeM ℕ (Mutable V) => (f.store.add hs (degree j) (rankBudget j) p).time+a.time) support
        refine ⟨(after_.insert p big room fresh renamed).ret,cs'++z.data.calls tag',⟨rfl,congrArg (fun a : TimeM ℕ (Mutable V) => a.ret) support⟩,?_⟩
        change CostTrace (after_.insert p big room fresh renamed).ret _ _ _ (w+(before.insert p big room fresh tk).time) _
        rw [duration];exact .add first p big room fresh renamed
  | @erase s ps d cs w b prev i c lookup live big mon ih =>
    obtain ⟨t,cs',eq,first⟩ := ih same
    have support := erase_relabel s i c lookup live big mon (same.weaken prev.live)
    cases s with | mk f idx st ss =>
      cases t with | mk f' idx' tt ts =>
        obtain ⟨fields,tab⟩ := eq;dsimp only at fields tab;subst f';subst idx'
        let before : Dynamic hs A hp point tag j := ⟨f,idx,st,ss⟩
        let after_ : Dynamic hs A hp next tag' j := ⟨f,idx,tt,ts⟩
        let z := f.erase i c lookup live big mon
        change applyRemoved hp point tag (degree j) idx z.data=applyRemoved hp next tag' (degree j) idx z.data at support
        have duration : (before.erase i c lookup live big mon).time=(after_.erase i c lookup live big mon).time :=
          congrArg (fun a : TimeM ℕ (Mutable V) => (f.store.remove hs (rankBudget j) f.epoch.valid.2.2 i).time+a.time) support
        refine ⟨(after_.erase i c lookup live big mon).ret,cs'++z.data.calls tag',⟨rfl,congrArg (fun a : TimeM ℕ (Mutable V) => a.ret) support⟩,?_⟩
        change CostTrace (after_.erase i c lookup live big mon).ret _ _ _ (w+(before.erase i c lookup live big mon).time) _
        rw [duration];exact .erase first i c lookup live big mon

theorem reserve_relabel {U W : Set Point} {s : Local hs hp point tag j} {t : Local hs hp next tag' j}
    (scope : U⊆W) (rel : Same s t) (agree : AgreesOn point next tag tag' U) (paid : Funded U s) :
    reserve W t≤reserve U s := by
  obtain ⟨ps,d,cs,w,prim,run,inside,money⟩ := funded_min paid
  obtain ⟨t',cs',recode,new_⟩ := run.replay (agree.weaken inside)
  have eq : t'=t := Same.ext ⟨recode.outer.symm.trans rel.outer,recode.index.symm.trans rel.index⟩
  exact least ⟨ps,d,cs',w,prim,eq ▸ new_,inside.trans scope,money⟩

end Dynamic

end DCH.Parametric.Outer.Catalog
