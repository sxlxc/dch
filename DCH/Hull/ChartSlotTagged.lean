module

public import DCH.Hull.ChartSlotInsert
public import DCH.Hull.ChartEpochJob
import Mathlib.Tactic

/-! Route issuance for either tagged round. The comparison with the
primary budget is for the same successful call and the same returned
frame. Null epoch registers already represent every unused route. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer Catalog
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m frame : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}

theorem initial (hs : Merger.Spec op rep φ C) (hp : VerticalHeap V D) (j : ℕ) (m : Rows 6) :
    let f := (Tagged.init hs hp j).ret.data.frame.epoch.head
    let tab := Table.empty (epochHeight j)
    Pool tab m .nil .nil f.free ∧ Ranked tab m [] f.ranks f.free ∧
      Separated tab [] ∧ tab.cells.card=0 := by

  refine ⟨Pool.initial _ _,⟨.empty,?_,.nil,?_,?_,routes_nd _⟩,?_,
    (Table.empty_valid m (epochHeight j)).space.1⟩
  · intro b mem;cases mem
  · intro _ mem;cases mem
  · intro _ mem;cases mem
  · intro _ mem;cases mem

theorem primary_time (hs : Merger.Spec op rep φ C) (a : Catalog.Store rep h) (g l : ℕ) (p : Point) :
    (a.head.insert hs g p).time≤(a.add hs g l p).time := by
  unfold Catalog.Store.add
  dsimp only
  split <;> dsimp only <;> omega

theorem tagged_choice (a : Tagged hs hp j) (p : Point) (big room fresh) :
    let t := a.data.frame.add p big room fresh
    let f := a.data.frame.epoch.head
    let b := (a.add p big room fresh).ret.data.frame.epoch.head
    ∃r,Choice hs f (degree j) p t.data.primary r ∧
      (plan (degree j) f.ranks).retired++f.free=r::b.free ∧
      b.ranks=(plan (degree j) f.ranks).finish r ∧
      14*(plan (degree j) f.ranks).levels+38≤14*(Journal.emitAdd a p big room fresh).primary := by
  let t := a.data.frame.add p big room fresh
  let f := a.data.frame.epoch.head
  let b := (a.add p big room fresh).ret.data.frame.epoch.head
  obtain ⟨raw,head,_⟩ :=
    add_origin hs a.data.frame.store (degree j) (rankBudget j) p t.data t.returned
  have eq : t.data.primary.head=b := head.trans (congrArg Catalog.Store.head t.updated)
  obtain ⟨r,pick⟩ := choice f p t.data.primary raw
  exact ⟨r,pick,pick.pick.trans (congrArg (fun u => r::u.free) eq),
    (congrArg Head.ranks eq.symm).trans pick.ranks,
    pick.work.trans (Nat.mul_le_mul_left _ (primary_time hs a.data.frame.store
      (degree j) (rankBudget j) p))⟩

theorem tagged_runs (a : Tagged hs hp j) (p : Point) (big room fresh)
    (s : Mem) (eq : s.heap=m ∪ frame) (away : m.Disjoint frame)
    (pool : Pool d m (s.reg 0) (s.reg 1) a.data.frame.epoch.head.free)
    (rank : Ranked d m ids a.data.frame.epoch.head.ranks a.data.frame.epoch.head.free)
    (sep : Separated d ids) (root : s.reg 5=front ids .nil)
    (stop : s.reg 6=front (ids.drop (Blocks.selection a p).levels) .nil) :
    let f := a.data.frame.epoch.head
    let b := (a.add p big room fresh).ret.data.frame.epoch.head
    let q := Blocks.selection a p
    ∃r t k e,carry.Runs s t (14*q.levels+38) (s.size+1) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ q.retired++f.free=r::b.free ∧ b.ranks=q.finish r ∧
      Result d m (s.reg 2) q.retired r b.free e k t ∧ Ready e k t ids f.ranks (degree j) r b.free ∧
      14*q.levels+38≤14*(Journal.emitAdd a p big room fresh).primary := by
  obtain ⟨r,_,pick,finish,paid⟩ := tagged_choice a p big room fresh
  have degree_ : 2≤degree j := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
  rw [Blocks.selection_eq] at stop ⊢
  obtain ⟨t,k,e,run,heap,dis,result⟩ :=
    carry_runs s degree_ eq away pool rank root stop pick
  exact ⟨r,t,k,e,run,heap,dis,pick,finish,result,result.ready rank sep pick,paid⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
