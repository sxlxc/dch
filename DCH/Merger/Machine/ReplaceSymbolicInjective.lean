module

public import DCH.Merger.Machine.ReplaceSymbolicPalette
import Mathlib.Tactic

/-! A palette contains at most one tag for a given interpreted point. Count the
eight new positions in each frame and the available priorities at each position.
The palette of the whole domain reaches all of these positions. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online
open Specialized (Setting)
open Tie (Boundary Layer Level Mark Payload)
open Search (palette)
open scoped Classical

variable {A : Finset Point} {s : Setting}

private theorem pair_count {e : Rim.Ends} (ok : e.Fresh A) :
    (e.add A).card=A.card+2 := by
  have right : e.right∉insert e.left A := fun m => ok.right _ m rfl
  have left : e.left∉A := fun m => ok.left _ m rfl
  rw [Rim.Ends.add,Finset.card_insert_of_notMem right,Finset.card_insert_of_notMem left]

private theorem frame_count {f : Rim.Frame} (ok : f.Suitable A) :
    (f.full A).card=A.card+8 := by
  rw [Rim.Frame.full,Rim.Frame.outside,pair_count ok.d.fresh,pair_count ok.c.fresh,
    Rim.Frame.middle,pair_count ok.b.fresh,Rim.Frame.first,pair_count ok.a.fresh]

private theorem mark_count (D : Finset Point) :
    (Tie.pool D).card=D.card*Fintype.card Level := by
  have inj : Function.Injective (fun z : Point × Level => Mark.mk z.1 z.2) := by
    rintro ⟨x,h⟩ ⟨y,k⟩ eq
    cases eq
    rfl
  rw [Tie.pool,Finset.card_image_of_injective _ inj,Finset.card_product,Finset.card_univ]

private theorem boundary_count : Fintype.card Boundary≤8 := by
  have surj : Function.Surjective (fun z : Layer × Bool => Boundary.mk z.1 z.2) :=
    fun c => ⟨(c.layer,c.east),rfl⟩
  refine (Fintype.card_le_of_surjective _ surj).trans ?_
  rw [Fintype.card_prod,Fintype.card_bool]
  decide

private theorem palette_count (s : Setting) :
    (palette s.domain).card≤(s.inner.full s.code.domain).card := by
  rw [frame_count s.cover,Tie.Coding.domain,Finset.card_image_of_injOn s.code.injective,
    mark_count,frame_count s.bracket]
  unfold palette
  refine (Finset.card_union_le ..).trans ?_
  refine (Nat.add_le_add ((Finset.card_union_le ..).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le).trans ?_
  rw [mark_count,Finset.card_univ,Finset.card_univ,Fintype.card_prod,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ boundary_count) _) boundary_count

private theorem all_points (s : Setting) :
    s.inner.full s.code.domain⊆(palette s.domain).image (point s) := by
  intro q m
  rcases Search.split m with old|⟨c,eq⟩
  · obtain ⟨r,mr,rfl⟩ := Finset.mem_image.mp old
    rcases Search.split (Tie.mem_pool.mp mr) with real|⟨c,hc⟩
    · exact Finset.mem_image.mpr ⟨Payload.source r,Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Tie.mem_pool.mpr real))),rfl⟩
    · refine Finset.mem_image.mpr ⟨Payload.border c r.level,Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,r.level),Finset.mem_univ _,rfl⟩)),?_⟩
      change s.code.send ⟨c.pick s.outer,r.level⟩=s.code.send r
      rw [←hc]
  · exact Finset.mem_image.mpr ⟨Payload.guard c,Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c)),eq.symm⟩

theorem unique_payload (dom : A⊆s.domain) : Set.InjOn (point s) ↑(palette A) := by
  have inj : Set.InjOn (point s) ↑(palette s.domain) :=
    Finset.card_image_iff.mp (Nat.le_antisymm Finset.card_image_le
      ((palette_count s).trans (Finset.card_le_card (all_points s))))
  have small : Tie.pool A⊆Tie.pool s.domain :=
    fun _ m => Tie.mem_pool.mpr (dom (Tie.mem_pool.mp m))
  have sub : palette A⊆palette s.domain := Finset.union_subset_union_left
    (Finset.union_subset_union_left (Finset.image_subset_image small))
  exact inj.mono (Finset.coe_subset.mpr sub)

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online
