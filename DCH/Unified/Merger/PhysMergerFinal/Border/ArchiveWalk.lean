module
public import DCH.Unified.Merger.SpineCore.CrossOwner
public import DCH.Unified.Merger.TwoPhaseEngine.Thread
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineCore.Init SpineCore.Init.Axis SpineCore.Init.Cross TwoPhaseEngine
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Sequence
variable {x y : Data} {τ : Params} {I A : Inputs} {c : Columns}
  {d e f : Bool} {a b : ℝ} {z : SiteData} {us vs xs ys zs : List SiteData}
  {rows : List (Bool × SiteData)}

def lane (d : Bool) (xs : List SiteData) := xs.filter (fun z => z.polarity == d)

/-- The active archive is carried across the two ends of a splice. -/
inductive Walk : Bool → List SiteData → Bool → Prop
  | nil (d : Bool) : Walk d [] d
  | cons {z : SiteData} {d : Bool} {xs : List SiteData} {e : Bool} (pol : z.polarity = d) (tail : Walk (switch d z) xs e) : Walk d (z::xs) e

theorem Walk.append (one : Walk d xs e) (two : Walk e ys f) : Walk d (xs ++ ys) f := by
  induction one with
  | nil => exact two
  | cons pol _ ih => exact .cons pol (ih two)

theorem Walk.split (w : Walk d (xs ++ ys) e) :
    ∃ m, Walk d xs m ∧ Walk m ys e := by
  induction xs generalizing d with
  | nil => exact ⟨d,.nil _,w⟩
  | cons z xs ih =>
    cases w with
    | cons pol tail =>
      obtain ⟨m,left,right⟩ := ih tail
      exact ⟨m,.cons pol left,right⟩

theorem Walk.map {g : SiteData → SiteData} (w : Walk d xs e)
    (pol : ∀ z ∈ xs, (g z).polarity = z.polarity)
    (kind : ∀ z ∈ xs, (g z).hi.kind = z.hi.kind) : Walk d (xs.map g) e := by
  induction w with
  | nil => exact .nil _
  | @cons z d xs e eq _ ih =>
    refine .cons ((pol _ List.mem_cons_self).trans eq) ?_
    have s : switch d (g z) = switch d z := by rw [switch,kind _ List.mem_cons_self,switch]
    rw [s]
    exact ih (fun z m => pol z (.tail _ m)) (fun z m => kind z (.tail _ m))

theorem Walk.read (w : Walk d xs e) {n : ℕ} (fuel : xs.length ≤ n) :
    interleave n (lane d xs) (lane (!d) xs) = xs := by
  induction w generalizing n with
  | nil => cases n <;> rfl
  | @cons z d xs e pol _ ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      specialize ih (n:=n) (by simpa using fuel)
      by_cases h : z.hi.kind = .equality <;>
        simpa [lane,pol,interleave,switch,h] using ih

theorem Walk.order (w : Walk false xs e) (proj : ∀ d, History.plain x d = lane d xs) :
    spine x = xs := by
  rw [spine,proj,proj]
  apply w.read
  have le (d) : (lane d xs).length ≤ (x.archive d).length := by
    rw [←proj,←(x.serial_perm d).length_eq]
    exact List.length_filter_le ..
  have eq : (lane false xs).length + (lane true xs).length = xs.length := by
    clear w proj le
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      cases pol : z.polarity <;> simp [lane,pol] at ih ⊢ <;> omega
  rw [Data.both,List.length_append,←eq]
  exact Nat.add_le_add (le _) (le _)

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
