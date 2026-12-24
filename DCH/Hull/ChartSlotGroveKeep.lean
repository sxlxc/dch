module

public import DCH.Hull.ChartSlotGroveFamily
import Mathlib.Tactic

/-! A new join grows the old forest without altering its existing entries. Queue writes are confined to the third-index field of a reserved row. -/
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


open JoinDelete.Physical.JoinFork (extends_mem)

theorem At.extend (old : At d H S node X) (more : Extends H K) : At d K S node X :=
  at_root ((old.rootAt rfl).move (e:=d) more (fun _ _ => rfl))

noncomputable def expand (pair : Wire.Mounted H J d S T A B i j child leaf root)
    (more : Extends J K) : Wire.Mounted H K d S T A B i j child leaf root := by
  refine ⟨pair.before,pair.after_,pair.issued,pair.extends_.trans more,pair.fresh_,?_,?_⟩
  · intro a hit
    obtain ⟨w,rd⟩ := Finmap.mem_iff.mp (pair.owned_live _ hit)
    exact (more _ _ rd).trans (rd.symm.trans (pair.read _ hit))
  · intro a x y left right
    obtain ⟨u,v⟩ := pair.coords _ _ _ left right
    exact ⟨Merger.Physical.SourceSplice.Extends.read more u,
      Merger.Physical.SourceSplice.Extends.read more v⟩

theorem Family.extend (tree : Family hs ranks pool d J l node X) (more : Extends J K) :
    Family hs ranks pool d K l node X := by
  cases tree with
  | tip live mem held =>
    refine .tip (live.extend more) ?_ (fun _ hi => extends_mem more (held hi))
    exact ⟨mem.unit,mem.small,fun x hx => Merger.Physical.SourceSplice.Extends.read more (mem.bottom x hx),
      mem.away,mem.detached,fun _ hi => extends_mem more (mem.controller hi),mem.reserve⟩
  | branch points size balanced fork left right apart live index =>
    exact .branch points size balanced (expand fork more) left right apart (live.extend more) index

theorem At.write (old : At d H S node X) (hit : H.lookup k=some v) (safe : ScratchWrite H k) :
    At d (patch H k v w) S node X :=
  at_root (updateRoot (old.rootAt rfl) hit w safe)

theorem narrow (more : Extends H K) (safe : ScratchWrite K k) : ScratchWrite H k :=
  ⟨fun _ _ h => safe.slot _ _ ((Above.extend more).occurrence h),
    fun h => safe.header ((Above.extend more).ancestor h)⟩

theorem patch_keys (rd : H.lookup k=some v) : (patch H k v w).keys=H.keys := by
  have hit := Finmap.mem_of_lookup_eq_some rd
  ext i
  simp [patch,Finmap.mem_keys]
  exact fun eq => eq.symm ▸ hit

theorem patch_more (more : Extends H K) : Extends (patch H k v w) (patch K k v w) := by
  intro a r rd
  by_cases eq : a=k
  · subst a;simp [patch] at rd ⊢;exact rd
  · rw [patch,Finmap.lookup_insert_of_ne _ eq] at rd ⊢
    exact more _ _ rd


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
