module
public import DCH.Unified.Merger.TwoPhaseEngine.PacketEvents
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second
open Set Historical
variable {S T U V : Finset Point} {H K : Finset Shortcut} {l m r : ℝ}
  {W : EdgeWindows S U} {n k : ℕ} {es log : List (PhaseEvent S T H)}
  {raw rest : List (SiteBand S T H)} {old : List (SiteBand S V K)}

theorem Fragments.append (a : Fragments W l m raw es n) (b : Fragments W m r rest log k) :
    Fragments W l r (raw ++ rest) (es ++ log) (n+k) := by
  induction a with
  | nil => simpa using b
  | normal trace width _ ih =>
    rw [List.append_assoc,List.append_assoc,Nat.succ_add]
    exact .normal trace width (ih b)
  | reverse a d sound width _ ih =>
    rw [List.cons_append,Nat.succ_add]
    exact .reverse a d sound width (ih b)

/-- Keep the original site boundaries while concatenating the local
traces. A cut between two reversed fragments may disappear in fusion. -/
inductive BySite (W : EdgeWindows S U) : List (SiteBand S V K) → List (SiteBand S T H) →
    List (PhaseEvent S T H) → ℕ → Prop
  | nil : BySite W [] [] [] 0
  | cons {a : SiteBand S V K} {bs ys zs xs es n m}
      (head : Fragments W a.lo a.hi ys xs n) (tail : BySite W bs zs es m) :
      BySite W (a::bs) (ys++zs) (xs++es) (n+m)

theorem BySite.concat {D : Finset Point} (a : BySite W old raw es n) (tile : SiteBand.Tiling D l r old) :
    Fragments W l r raw es n := by
  induction tile generalizing raw es n with
  | nil => cases a;exact .nil _
  | cons _ _ _ _ ih =>
    cases a with
    | cons head tail => exact head.append (ih tail)

theorem BySite.retain {D : Finset Point} (a : BySite W old raw es n)
    (tile : SiteBand.Tiling D l r old) (g : Geometry S T U H l r)
    {z : Point} (mem : z ∈ siteOrigins old) (inside : z ∈ interior (upperClosure T)) :
    z ∈ siteOrigins raw := by
  induction tile generalizing raw es n with
  | nil => simp [siteOrigins] at mem
  | @cons b r bs sound width rest ih =>
    cases a with
    | cons head tail =>
      change z ∈ siteOrigins ([b] ++ bs) at mem
      rw [siteOrigins_append] at mem ⊢
      rcases Finset.mem_union.mp mem with here|later
      · apply Finset.mem_union_left
        obtain ⟨p,q,c,m,which,rfl⟩ := mem_siteOrigins.mp here
        obtain rfl := List.mem_singleton.mp m
        have edge : c.origin.1 = p.point.1 ∨ c.origin.1 = q.point.1 := by
          have same (a : SiteEnd S V K) (h : c ∈ a.names) : c.origin.1 = a.point.1 := by
            cases a with
            | equality => cases h
            | selected => obtain rfl := List.mem_singleton.mp h;rfl
          exact (List.mem_append.mp which).imp (same p) (same q)
        have vertex := c.rays.vertex
        apply boundary_origin (head.tiling (g.roofSite.restrict le_rfl rest.span)) width vertex _ edge
        rw [g.roofSite.clipped]
        exact (clipped_classification g.cuts vertex.1).2.mpr inside
      exact Finset.mem_union_right _ (ih tail ⟨g.roofSite.restrict width.le le_rfl,g.cuts,g.gp,g.dis,
        fun x h => g.spans _ ⟨width.le.trans h.1,h.2⟩⟩ later)

end Second

end DCH.Unified.Merger.TwoPhaseEngine
