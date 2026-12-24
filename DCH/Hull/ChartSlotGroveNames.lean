module

public import DCH.Hull.ChartSlotGroveCascade
public import DCH.Hull.ChartSlotGroveCover
public import DCH.Hull.ChartSlotWireIndexedRename
import Mathlib.Tactic

/-! All descendants of a promoted block survive translation to packed addresses. The controller keeps its original names. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Lift (moved directory renamed_read renamed_thread renamed_paths trim trim_keys trim_lookup)
variable {g : Names}

theorem sub_image (more : Extends H J) (emb : Embeds g ∅ J K) :
    Embeds g ∅ H (trim K (H.keys.image g)) := by
  constructor
  · have small : H.keys.image g⊆K.keys := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact emb.member (JoinDelete.Physical.JoinFork.extends_mem more hi)
    rw [trim_keys,Finset.inter_eq_right.mpr small]
    ext;simp
  · simp
  · intro i v rd
    rw [trim_lookup,ite_eq_left (Finset.mem_image_of_mem g (show i∈H.keys from
      Finmap.mem_of_lookup_eq_some rd))]
    exact emb.localRow _ _ (more _ _ rd)
  · simp

theorem At.rename (old : At d H S i A) (emb : Embeds g ∅ H K) :
    At (directory g d) K S (g i) (A.map (moved g)) :=
  ⟨renamed_thread emb old.thread,Wire.rename_hull emb old.hull,
    by rw [List.length_map];exact renamed_read emb old.count,renamed_paths emb old.vertical⟩

theorem Family.rename (tree : Family hs ranks ∅ d H l node X)
    (emb : Embeds g ∅ H K) (held : ∀i∈ranks,g i=i) :
    Family hs ranks ∅ (directory g d) K l (g node) (X.map (moved g)) := by
  induction tree generalizing K with
  | tip live mem _ =>
    refine .tip (live.rename emb) ⟨mem.unit,mem.small,?_,?_,?_,?_,by simp⟩ (Finset.empty_subset _)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact renamed_read emb (mem.bottom _ hy)
    · intro hit
      exact mem.away (g.injective (held _ hit) ▸ hit)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      change g y.addr∉ranks
      intro hit
      exact mem.detached _ hy (g.injective (held _ hit) ▸ hit)
    · intro i hi
      rw [←held i hi]
      exact emb.member (mem.controller hi)
  | branch points size balanced fork _ _ dis live index ih₁ ih₂ =>
    have prev := sub_image fork.extends_ emb
    exact .branch points size balanced (fork.rename prev emb) (ih₁ prev) (ih₂ prev) dis (live.rename emb) (index.rename prev emb)

theorem Rooted.rename (old : Rooted hs ranks d H w l)
    (emb : Embeds g ∅ H K) (held : ∀i∈ranks,g i=i) :
    Rooted hs ranks (directory g d) K (HeapFrame.word g w) l := by
  obtain ⟨live,i,X,ptr,tree⟩ := old
  exact ⟨live,g i,_,congrArg (HeapFrame.word g) ptr,tree.rename emb held⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
