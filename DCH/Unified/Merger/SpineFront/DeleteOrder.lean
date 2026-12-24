module
public import DCH.Unified.Merger.SpineFront.Forecast
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p [] h f s owned ext x a lo hi rows l r)
variable {y : Data} {d : Bool} {v w : Loc} {c : Cut}
  (out : Forecast x y I J K G b false a lo hi [] [])

open DisjointCoreCreate.Bridge
include post out

theorem Forecast.delete_mem : v ∈ y.lane d ↔ v ∈ x.lane d ∧ v ≠ a.pivot := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨pre,tail,span,now⟩ := out.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  by_cases side : d = b
  · subst d
    have nd := List.Nodup.of_map _ (simple_source post.logical b)
    have eq : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
    rw [eq] at nd
    obtain ⟨_,q,sep⟩ := List.nodup_append.mp nd
    have miss : a.pivot ∉ pre ++ [lo] := fun m => sep _ m _ List.mem_cons_self rfl
    have ne := (List.nodup_cons.mp q).1
    rw [eq,now,List.append_nil,List.mem_append,List.mem_append,List.mem_cons]
    grind
  have diff : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  subst d
  rw [out.other]
  refine ⟨fun m => ⟨m,?_⟩,And.left⟩
  rintro rfl
  exact side ((lane_side live.graph m).symm.trans (lane_side live.graph mp))

theorem Forecast.delete_order (mv : v ∈ x.lane d) (mw : w ∈ x.lane d) :
    ∀ᶠ τ in levels, ∀ z ∈ y.lane d,
      (z.eval τ).1 ∈ Set.Ioo (v.eval τ).1 (w.eval τ).1 ↔
        (z.eval τ).1 ∈ Set.Ioo ((fallback a.pivot lo v).eval τ).1
          ((fallback a.pivot hi w).eval τ).1 := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨pre,tail,eq⟩ := post.near.span
  have left : Consecutive (x.lane b) lo a.pivot := ⟨pre,_,eq⟩
  have right : Consecutive (x.lane b) a.pivot hi := ⟨pre ++ [lo],tail,by simp [eq]⟩
  filter_upwards [post.logical.geometry] with τ facts
  obtain ⟨pad,cert,_⟩ := facts
  intro z mz
  obtain ⟨old,ne⟩ := (out.delete_mem post).mp mz
  have path := (cert.directions b).source.trans (pad.legal.side_canonical b)
  have L := left.eval path
  have R := right.eval path
  have bounds (side : d = b) :
      (z.eval τ).1 ≤ (lo.eval τ).1 ∨ (hi.eval τ).1 ≤ (z.eval τ).1 := by
    subst d
    have nd : ((x.lane b).map (Loc.eval τ)).Nodup := by
      rw [path];exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
    have vert := vertex_of_lane (cert.directions b).bare pad.legal old
    have diff : (z.eval τ).1 ≠ (a.pivot.eval τ).1 := fun e =>
      ne (List.inj_on_of_nodup_map nd old left.mem.2 (upperVertex_x_injective vert R.1 e))
    rcases lt_or_ge (lo.eval τ).1 (z.eval τ).1 with lt|le
    · exact .inr (R.2.2.2 _ vert (lt_of_le_of_ne (L.2.2.2 _ vert lt) diff.symm))
    exact .inl le
  have side {q : Loc} (m : q ∈ x.lane d) (e : q = a.pivot) : d = b := by
    subst q;exact (lane_side live.graph m).symm.trans (lane_side live.graph left.mem.2)
  have l₀ := L.2.2.1
  have r₀ := R.2.2.1
  simp only [Set.mem_Ioo,fallback]
  split
  next e => have := bounds (side mv e);rw [e];split <;> grind
  split
  next e => have := bounds (side mw e);rw [e];grind
  rfl

end DCH.Unified.Merger.SpineFront
