module
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineWalk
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

open PhysMergerStep
def actual (edited relative : Bool) := if relative then edited else !edited

def labels (edited : Bool) (rows : List (Bool × SiteData)) :=
  ∀ r ∈ rows, r.2.polarity = actual edited r.1

theorem projection (p : labels d rows) (e : Bool) :
    lane (actual d e) (rows.map Prod.snd) = stream e rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    specialize ih (fun s m => p s (.tail _ m))
    have eq := p r List.mem_cons_self
    have key : (actual d r.1 == actual d e) = (r.1 == e) := by
      cases d <;> cases e <;> cases r.1 <;> rfl
    simp only [lane,stream,List.map_cons,List.filter_cons,eq,key] at ih ⊢
    split <;> simp [ih]

theorem walk_rows (p : labels d rows) (w : Follows e rows) :
    Walk (actual d e) (rows.map Prod.snd) (rows.map Prod.snd |>.foldl switch (actual d e)) := by
  induction w with
  | done => exact .nil _
  | @step e z rs _ _ ih =>
    have pol : z.polarity = actual d e := p _ List.mem_cons_self
    have eq : actual d (switch e z) = switch (actual d e) z := by
      unfold switch
      split <;> cases d <;> cases e <;> rfl
    rw [List.map_cons,List.foldl_cons]
    apply Walk.cons pol
    rw [←eq]
    exact ih (fun r m => p r (.tail _ m))

theorem fold_eq (w : Walk d xs e) : xs.foldl switch d = e := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Equality between the serial archives and the physical thread, after the
ordinary cells have been relabeled and the inside cells replaced. -/
theorem splice {g : SiteData → SiteData} (m : Model τ A I x c)
    (src : spine x = us ++ (xs ++ vs))
    (pol : ∀ z, (g z).polarity = z.polarity)
    (kind : ∀ z, (g z).hi.kind = z.hi.kind)
    (replace : ∀ d e, Walk d xs e → Walk d ys e)
    (plain : ∀ d, History.plain y d = (lane d us ++ (lane d ys ++ lane d vs)).map g) :
    spine y = us.map g ++ (ys.map g ++ vs.map g) := by
  obtain ⟨⟨e,w⟩,_⟩ := path m
  rw [src] at w
  obtain ⟨i,pre,more⟩ := w.split
  obtain ⟨j,mid,post⟩ := more.split
  have h := pre.append ((replace i j mid).append post)
  rw [←List.map_append,←List.map_append]
  apply (h.map (g:=g) (fun z _ => pol z) (fun z _ => kind z)).order
  intro d
  rw [plain]
  simp [lane,List.filter_map,Function.comp_def,pol]

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
