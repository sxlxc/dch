module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Args
import Mathlib.Tactic

/-! A lane cursor may start inside a shortcut. The first hop then consumes one extra step. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

open Set

def below (x : Data) (τ : Params) (p : ℝ) (vs : List Loc) :=
  (vs.filter (fun v => decide (Enabled x v ∧ (v.eval τ).1 < p))).length

def inside (x : Data) (τ : Params) (c : Columns) (z : SiteData) (vs : List Loc) :=
  (vs.filter (fun v => decide (Enabled x v ∧ (v.eval τ).1 ∈ Ico (c.lo z) (c.hi z)))).length

/-- The start register is only needed if the first column lies below this lane. -/
def Start (x : Data) (τ : Params) (c : Columns) (d : Bool) (zs : List SiteData) (word : Word) :=
  ∀ z ∈ zs.head?, d ≠ z.polarity →
    ∃ pre raw, x.lane d = pre ++ raw ∧ word = Ends.first raw ∧
      (∀ v ∈ pre, Enabled x v → (v.eval τ).1 < c.lo z) ∧ below x τ (c.lo z) raw ≤ 1000

def Starts (x : Data) (w : SpineBack.Window) (I : Inputs) (G : Finset Point) :=
  ∀ᶠ τ in levels, ∀ d, Start x τ (Axis.columns τ (painted τ I G) x)
    d w.sites.mid (w.limit d)

/-- Cost of a single upper stretch, including its incoming cursor. -/
def room (x : Data) (τ : Params) (c : Columns) (d : Bool) (z : SiteData) :=
  if d = z.polarity then 1 else inside x τ c z (x.lane d) + 1002

def bill (x : Data) (τ : Params) (c : Columns) (d : Bool) (zs : List SiteData) :=
  (zs.map (room x τ c d)).sum

def bonus (x : Data) (vs : List Loc) :=
  if ∀ v ∈ vs.head?, Enabled x v then 0 else 1

def fuel (x : Data) (τ : Params) (p : ℝ) (vs : List Loc) :=
  below x τ p vs + bonus x vs

theorem fuel_inside (width : c.lo z < c.hi z) {pre : List Loc}
    (cut : x.lane d = pre ++ vs) (gap : below x τ (c.lo z) vs ≤ 1000) :
    fuel x τ (c.hi z) vs + 1 ≤ inside x τ c z (x.lane d) + 1002 := by
  have split_ : below x τ (c.hi z) vs = below x τ (c.lo z) vs + inside x τ c z vs := by
    clear cut gap
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      by_cases a : Enabled x v
      · rcases lt_or_ge (v.eval τ).1 (c.lo z) with lo|lo
        · simp [below,inside,a,lo,lo.trans width,lo.not_ge,Set.mem_Ico] at ih ⊢
          omega
        by_cases hi : (v.eval τ).1 < c.hi z <;>
          simp [below,inside,a,hi,lo,lo.not_gt,Set.mem_Ico] at ih ⊢ <;> omega
      simp [below,inside,a] at ih ⊢
      exact ih
  rw [fuel,split_,cut]
  simp only [inside,List.filter_append,List.length_append]
  unfold bonus
  split <;> omega

end DCH.Unified.Merger.PhysMergerFinal.Selective
