module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceGraph
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open SpineCore.Init SpineCore.Init.Cross Set
open TieBookWrapper (Row)
variable {x : Data} {root : ℕ} {base g h : Heap} {tab : IncidentTable}
  {I A : Inputs} {K : Finset Point} {name : Name} {τ : Params} {c : Columns}
  {o : OwnerRec} {d high : Bool} {z y : SiteData} {us vs zs : List SiteData}

def near (high : Bool) (l r : List SiteData) := if high then l.getLast? else r.head?

structure AtJoint (x : Data) (tab : IncidentTable) (o : OwnerRec) (l r : List SiteData) : Prop where
  seq : spine x = l ++ r
  hit : ∀ high, ∀ z ∈ spine x,
    Cross.target tab high z = some o.addr ↔ near high l r = some z

theorem distinct (ord : zs.Pairwise (fun z y => c.hi z ≤ c.lo y)) (mz : z ∈ zs)
    (my : y ∈ zs) (one : c.lo z < c.hi z) (two : c.lo y < c.hi y)
    (eq : c.lo z = c.lo y ∨ c.hi z = c.hi y) : z = y := by
  induction zs with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp mz with rfl|m
    · rcases List.mem_cons.mp my with rfl|n
      · rfl
      have t := a _ n
      rcases eq with h|h <;> linarith
    rcases List.mem_cons.mp my with rfl|n
    · have t := a _ m
      rcases eq with h|h <;> linarith
    exact ih b m n

theorem location (live : LiveGraph x root base g tab) (logic : BareLogical x I K name)
    (m : Model τ A I x c) (mo : o ∈ owners x) {w : Joint A d} (desc : Describes τ o d w)
    (eq : spine x = us ++ vs)
    (l : ∀ z ∈ us.getLast?, c.hi z = w.e.point.1)
    (r : ∀ z ∈ vs.head?, c.lo z = w.e.point.1)
    (ne : spine x ≠ []) : AtJoint x tab o us vs := by
  have order := m.shape.order
  have last {z} (n : us.getLast? = some z) : z ∈ spine x :=
    eq.symm ▸ List.mem_append_left _ (List.mem_of_getLast? n)
  have first {z} (n : vs.head? = some z) : z ∈ spine x :=
    eq.symm ▸ List.mem_append_right _ (List.mem_of_mem_head? n)
  refine ⟨eq,?_⟩
  intro high z mz
  have width := order.width _ mz
  rw [slot_iff live logic mz mo]
  cases high
  · change sourceOf false z = some o.rightSrc ↔ vs.head? = some z
    rw [right_match live m mz mo desc]
    refine ⟨fun hit => ?_,r _⟩
    cases n : vs.head? with
    | some y =>
      rw [distinct order.sorted mz (first n) width (order.width _ (first n)) (.inl (hit.trans (r y n).symm))]
    | none =>
      have ev := List.head?_eq_none_iff.mp n
      subst vs
      rw [List.append_nil] at eq
      have u : us ≠ [] := eq ▸ ne
      let y := us.getLast u
      have hu : us = us.dropLast ++ [y] := (List.dropLast_append_getLast u).symm
      have bnd : c.hi y = w.e.point.1 := l y (by simp [List.getLast?_eq_getLast_of_ne_nil u,y])
      rw [eq,hu] at mz
      rcases List.mem_append.mp mz with n|n
      · have ord := order.sorted
        rw [eq,hu] at ord
        have le := (List.pairwise_append.mp ord).2.2 z n y List.mem_cons_self
        have lt := order.width y (by rw [eq,hu];exact List.mem_append_right _ List.mem_cons_self)
        linarith
      obtain rfl := List.mem_singleton.mp n
      linarith
  change sourceOf true z = some o.leftSrc ↔ us.getLast? = some z
  rw [left_match live m mz mo desc]
  refine ⟨fun hit => ?_,l _⟩
  cases n : us.getLast? with
  | some y =>
    rw [distinct order.sorted mz (last n) width (order.width _ (last n)) (.inr (hit.trans (l y n).symm))]
  | none =>
    have eu := List.getLast?_eq_none_iff.mp n
    subst us
    rw [List.nil_append] at eq
    cases vs with
    | nil => contradiction
    | cons y ys =>
      have bnd : c.lo y = w.e.point.1 := r y rfl
      rw [eq] at mz
      rcases List.mem_cons.mp mz with e|e
      · subst y;linarith
      have ord := order.sorted
      rw [eq] at ord
      have le := (List.pairwise_cons.mp ord).1 z e
      have lt := order.width y (by simp [eq])
      linarith

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
