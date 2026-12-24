module

public import DCH.Hull.ChartGroupNativeLoop
public import DCH.Machine.GrowingFields
import Mathlib.Tactic

/-! Lift queue construction to the native merger heap. Preparation only
grows the heap, so all three high fields of old records survive. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

open RecordFields

theorem growing : Growing Group.prepare := by
  have r : Growing reserve := by
    intro i;fin_cases i <;> first | exact rfl | trivial
  have put (pair) : Growing (enqueue pair) :=
    r.seq (script_effect true (fill pair) 11) 11
  have begin_ : Growing loadFirst :=
    r.seq ((script_effect true setup 11).seq (put false) 11) 11
  have insert : Growing importOne := (script_effect true grab 11).seq (put false) 11
  have gather : Growing collect := begin_.seq (insert.loop loopTest 11) 11
  have node : Growing combine := (put true).seq (script_effect true move 11) 11
  have build : Growing work :=
    (script_effect true enter 11).seq (node.loop loopTest 11) 11
  exact (script_effect true visit 11).seq ((gather.seq build 11).bank 1) 11

variable {m k : Rows 6} {e : Extra 3}

theorem wider (xs : List Cell) (buf : Buffer m k xs a) :
    Extends (heap e m) (heap e k) := by
  intro i row hit
  rw [lookup] at hit ⊢
  obtain ⟨u,rd,eq⟩ := Option.map_eq_some_iff.mp hit
  rw [buf.keep _ (Finmap.mem_of_lookup_eq_some rd),rd];exact congrArg some eq

theorem last_record (ord : Order xs zs root) :
    ∃ys,xs++zs=ys++[root] := by
  induction ord with
  | done x => exact ⟨[],rfl⟩
  | @step x y xs more root a _ ih =>
    obtain ⟨ys,eq⟩ := ih
    refine ⟨x::y::ys,?_⟩
    rw [List.append_assoc,List.singleton_append] at eq
    simp only [List.cons_append,eq]

theorem widened_tape (chain : Line m a zs) : Tape (RecordFields.heap e m) a zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨row,rd,link,data⟩,rest⟩ := chain
    refine ⟨⟨RecordFields.extend row (e z.addr),?_,link,data 1 (by decide),
      data 2 (by decide)⟩,ih rest⟩
    rw [lookup,rd];rfl

theorem last_link (ord : Order xs zs root) (chain : Line m a (xs++zs)) :
    ∃v,(RecordFields.heap e m).lookup root.addr=some v ∧ v 0=.ptr a := by
  obtain ⟨ys,eq⟩ := last_record ord
  rw [eq] at chain
  obtain ⟨⟨row,rd,link,_⟩,_⟩ := chain.suffix_
  exact ⟨RecordFields.extend row (e root.addr),by rw [lookup,rd];rfl,link⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
