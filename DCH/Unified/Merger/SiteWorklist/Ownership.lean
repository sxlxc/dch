module

public import DCH.Unified.Merger.SiteWorklist.Engine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Active
open DCH.Merger Inversion
open FingerTree24Mut (C_pot_del)
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys : List Site}

variable {f g : Rows 10} {act : Action} {kids bands : List Site}
  {read : Decoder S T H} {bill : ℕ}

def Referenced (i : ℕ) (ys : List Site) :=
  ∃ y ∈ ys, y.cell.leftBound = .ptr i ∨ y.cell.rightBound = .ptr i

theorem Move.new_row (r : Move d base x act f kids bands)
    {i} (n : i ∉ base) (live : i ∈ f) :
    Referenced i bands ∧ ∃ s : State, f.lookup i = some (contact s) := by
  cases r <;> try contradiction
  rename_i b u is zs ds q k ctx data eq tr ne fresh
  obtain rfl := (Finmap.mem_insert.mp live).resolve_right n
  exact ⟨⟨_,List.mem_cons_self,by cases b <;> simp [fragment,equality]⟩,u,Finmap.lookup_insert ..⟩

/-- Exact ownership of the frame delta. Each retained row is a contact
referenced from the archive, even if later allocations reused addresses. -/
theorem History.ownership (r : History read base xs f ys bill) :
    Seed.Contains base f ∧ ∀ i, i ∉ base → i ∈ f →
      Referenced i ys ∧ ∃ s : State, f.lookup i = some (contact s) := by
  induction r with
  | done => exact ⟨fun _ _ lk => lk,fun _ n m => (n m).elim⟩
  | @step a x act b kids bands xs h rest cost bill mv _ _ _ _ ih =>
    refine ⟨fun i r lk => ih.1 i r (mv.grow _ _ lk),?_⟩
    intro i n mem
    by_cases old : i ∈ b
    · obtain ⟨⟨y,m,p⟩,u,read⟩ := mv.new_row n old
      exact ⟨⟨y,List.mem_append.mpr (.inl m),p⟩,u,ih.1 _ _ read⟩
    obtain ⟨⟨y,m,p⟩,eq⟩ := ih.2 i old mem
    exact ⟨⟨y,List.mem_append.mpr (.inr m),p⟩,eq⟩

theorem History.archive (r : History read base xs f ys bill)
    (out : WorklistRep f ((view s).reg 34) ys.reverse s.heap) :
    Seed.Contains base s.heap ∧ ∀ i, i ∉ base → i ∈ f →
      Referenced i ys.reverse ∧ ∃ u : State, s.heap.lookup i = some (contact u) := by
  obtain ⟨inc,new⟩ := r.ownership
  refine ⟨fun _ _ lk => out.includes _ _ (inc _ _ lk),?_⟩
  intro i n m
  obtain ⟨⟨y,h,p⟩,u,lk⟩ := new i n m
  exact ⟨⟨y,List.mem_reverse.mpr h,p⟩,u,out.includes _ _ lk⟩

end Active

end DCH.Unified.Merger.SiteWorklist
