module

public import DCH.Hull.ChartSlotReady
import Mathlib.Tactic

/-! The actual branch taken in Head.insert chooses the same slot
and residual free stack as the machine execution. The proof-only
enumeration of routes never enters the machine code. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {h g : ℕ} {m frame : Rows 6}
  {ids : List ℕ} {d : Table h}

structure Choice (hs : Merger.Spec op rep φ C) (a : Head rep h) (g : ℕ) (p : Point)
    (z : Insertion rep h) (r : Route h) : Prop where
  pick : (plan g a.ranks).retired++a.free=r::z.head.free
  ranks : z.head.ranks=(plan g a.ranks).finish r
  payload : z.head.blocks.get r=(readJournal hs g 0 a.blocks
    ((BlockState.primary hs).singleton p).ret a.ranks).result.final
  births : z.births=(readJournal hs g 0 a.blocks
    ((BlockState.primary hs).singleton p).ret a.ranks).result.steps
  work : 14*(plan g a.ranks).levels+38≤14*(a.insert hs g p).time

theorem choice (a : Head rep h) (p : Point) (z : Insertion rep h)
    (raw : (a.insert hs g p).ret=some z) : ∃r,Choice hs a g p z r := by
  let P := BlockState.primary hs
  let leaf := (P.singleton p).ret
  let x := (readJournal hs g 0 a.blocks leaf a.ranks).result.final
  have selection := (readJournal_ok hs g 0 a.blocks leaf a.ranks).1
  dsimp only [leaf,P] at selection
  cases pick : (plan g a.ranks).retired++a.free with
  | nil => simp [Head.insert,selection,pick] at raw
  | cons r rest =>
    simp only [Head.insert,selection,pick,Option.some.injEq] at raw
    subst z
    refine ⟨r,pick,rfl,?_,rfl,?_⟩
    · exact ((Layer.putBlock_spec P a.blocks (plan g a.ranks).retired r x).1 r).trans
        (ite_eq_left rfl)
    · simp only [Head.insert,selection,pick]
      omega

theorem insert_runs (a : Head rep h) (p : Point) (z : Insertion rep h)
    (raw : (a.insert hs g p).ret=some z)
    (s : Mem) (big : 2≤g) (eq : s.heap=m ∪ frame) (away : m.Disjoint frame)
    (pool : Pool d m (s.reg 0) (s.reg 1) a.free)
    (rank : Ranked d m ids a.ranks a.free) (sep : Separated d ids)
    (root : s.reg 5=front ids .nil)
    (stop : s.reg 6=front (ids.drop (plan g a.ranks).levels) .nil) :
    ∃r t k e,Choice hs a g p z r ∧ carry.Runs s t (14*(plan g a.ranks).levels+38) (s.size+1) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Result d m (s.reg 2) (plan g a.ranks).retired r z.head.free e k t ∧
      Ready e k t ids a.ranks g r z.head.free := by
  obtain ⟨r,pick⟩ := choice a p z raw
  obtain ⟨t,k,e,run,heap,dis,result⟩ :=
    carry_runs s big eq away pool rank root stop pick.pick
  exact ⟨r,t,k,e,pick,run,heap,dis,result,result.ready rank sep pick.pick⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
