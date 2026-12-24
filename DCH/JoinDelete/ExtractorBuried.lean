module

public import DCH.JoinDelete.ExtractorLower
import Mathlib.Tactic

/-! A hidden point's lower occurrence list survives the extractor installation. All of its addresses have the same coordinate payload, so none is an old occurrence of a newly promoted point. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

open ExtractorInstall (PointsAt Lower Changes Away)

variable {outer out : List Cell} {owner : ℕ} {low : Cell → Option ℕ} {z : Storage}

/-- The lower tree's live and postponed records. No execution history
or operation on the upper merger is part of this predicate. -/
def LowerTree (D : Physical.Directory) (live : Point → Bool) (root owner : ℕ)
    (k : Storage) (T : Finset Point) : Prop :=
  ∀q∈T,FingerTree.Code.read k (D.base q) 3=some (flag (D.base q) (!live q)) ∧
    (∃row,k.lookup (D.base q)=some row ∧ row 0=.scalar q.1 ∧ row 1=.scalar q.2) ∧
    ∃slots,LocatorStack.Stack k (D.base q) slots ∧
      ∀i∈D.base q::slots,i≠root ∧ i≠owner

theorem stack_away {q : Point} {slots : List ℕ} {i : ℕ}
    (base : Base k ⟨0,D.base q,q⟩)
    (stack : LocatorStack.Stack k (D.base q) slots) (member : i∈D.base q::slots)
    (old : Chain k 1 outer) (lower : ∀c∈outer,Lower k c (low c))
    (fresh : q∉outer.map Cell.point) : Away i outer low := by
  have at_ : PointsAt k i q := by
    rcases List.mem_cons.mp member with rfl|in_
    · exact .inr ⟨⟨0,D.base q,q⟩,rfl,rfl,base⟩
    · exact .inl ⟨⟨i,D.base q,q⟩,rfl,rfl,stack.bases _ in_,base⟩
  intro c hc
  have ne : ¬PointsAt k i c.point := fun hit =>
    fresh ((at_.unique hit).symm ▸ List.mem_map_of_mem hc)
  have payload := Chain.hasPayload old hc
  exact ⟨fun eq => ne (.inl ⟨c,eq.symm,rfl,payload⟩),
    fun eq => ne (.inr ⟨c,eq.symm,rfl,payload.2⟩),
    fun eq => ne (.inl ⟨⟨i,c.base,c.point⟩,rfl,rfl,((lower _ hc).leaf i eq).1⟩)⟩

theorem LowerTree.hidden (child : LowerTree D live root owner k T)
    (old : Chain k 1 outer) (lower : ∀c∈outer,Lower k c (low c))
    (changes : Changes k h root owner outer low) (member : pivot∈outer)
    (cut : ∀i∈k.keys,i≠owner → z.lookup i=h.lookup i)
    (found : p∈T) (fresh : p∉outer.map Cell.point) :
    FingerTree.Code.read z (D.base p) 3=some (flag (D.base p) (!live p)) ∧
    ∃slots,LocatorStack.Stack z (D.base p) slots ∧ pivot.addr∉D.base p::slots ∧ root∉D.base p::slots := by
  obtain ⟨marked,base,slots,stack,separate⟩ := child _ found
  have avoid (i) (hi : i∈D.base p::slots) := stack_away (D:=D) base stack hi old lower fresh
  have frame (i) (hi : i∈D.base p::slots) (f) :
      FingerTree.Code.read z i f=FingerTree.Code.read k i f := by
    have valid := JoinFork.stack_live stack i hi
    obtain ⟨row,read_⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp valid))
    obtain ⟨nr,no⟩ := separate i hi
    simp [FingerTree.Code.read,cut i valid no,changes.rows i nr no (avoid i hi) _ read_,read_]
  exact ⟨(frame _ List.mem_cons_self _).trans marked,slots,stack.transport frame,
    fun hit => (avoid _ hit _ member).1 rfl,fun hit => (separate _ hit).1 rfl⟩

theorem restrict_thread {ids : List ℕ} (tree : Thread h root outer)
    (head_ : root∉ids) (away : ∀c∈outer,c.addr∉ids ∧ c.base∉ids) :
    Thread (Reclaim.erased h ids) root outer := by
  induction ids generalizing h with
  | nil => exact tree
  | cons i ids ih =>
    exact ih (tree.erase i (fun eq => head_ (by simp [eq]))
      (fun c hc eq => (away c hc).1 (by simp [eq])) (fun c hc eq => (away c hc).2 (by simp [eq])))
      (fun mem => head_ (List.mem_cons_of_mem _ mem))
      (fun c hc => ⟨fun h => (away c hc).1 (List.mem_cons_of_mem _ h),
        fun h => (away c hc).2 (List.mem_cons_of_mem _ h)⟩)

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
