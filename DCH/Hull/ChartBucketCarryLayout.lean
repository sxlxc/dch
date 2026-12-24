module

public import DCH.Hull.ChartBucketCarryAscend
import Mathlib.Tactic

/-! Describe the older heap only. These conditions record the layout
of each independently owned ancestor alongside the selected subtree.
They mention no temporary pointers, incoming split results, or new rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

def frame (c : Config) (x : Leaf) (k) (z : Tier (k+1)) : Record :=
  ⟨k,tree c (k+1) z,Page.Focus.named c.tag (treeNamed c.tag k) (focus c x k z)⟩

inductive Layers (c : Config) (fb : Row) (x : Leaf) (base : ℕ) :
    (k : ℕ) → Tier k → ℕ → ℕ → List Record → Rows 6 → (height : ℕ) → Tier height → Prop
  | root {k z d} : Layers c fb x base k z base d [] ∅ k z
  | up {k z j d result f p q fs height t}
      (earlier : z.1<base)
      (data : ∀page,Agree c base page → ∃a left at_ right,a.descriptor=result ∧
        Shelf c fb f (c.page z.1) d z.2.arity (namedFocus c page x k z) a left at_ right)
      (sep : Anchor.Together f p q)
      (rest : Layers c fb x base (k+1) z j result fs p height t) :
      Layers c fb x base k (child c x k z) z.1 d (frame c x k z::fs) q height t

def Accessible (c : Config) (fb : Row) (source : Rows 6) (base : ℕ) (h : Rows 6)
    (x : Leaf) (k : ℕ) (z : Tier (k+1)) :=
  let b := bottom c x k z
  ∃core f a j fs,Anchor.Together core f h ∧ Table c core source fb b a ∧
    frames c x (k+1) z=Up.call c x b::fs ∧ Layers c fb x base 1 b j a.descriptor fs f (k+1) z

variable {c : Config} {fb : Row} {x : Leaf} {base k j d a height : ℕ} {z : Tier k} {t : Tier height}
    {h q f journal : Rows 6} {fs : List Record} {w : Word}

theorem trail (path : Layers c fb x base k z j d fs f height t)
    (high : ∀i∈f.keys,i<a) (avoid : Unlinked a f)
    {old : Finset ℕ} (stack : HierarchySeekMachine.Headers.Chain (Locate.addr c) (Arena.project h) old w fs)
    (new_ : ∀i,i∉old → ∀row,h.lookup i=some row → journal.lookup i=some row) :
    Trail c fb journal x base a k z j d w f height t := by
  induction path generalizing old w with
  | root =>
    cases stack
    exact .root
  | up earlier data sep rest ih =>
    cases stack with
    | cons free rd tail =>
      obtain ⟨v,hit,eq⟩ := LeafPage.Numeric.physical rd
      exact .up ⟨earlier,⟨_,v,rfl,new_ _ free _ hit,congrFun eq 0,congrFun eq 1,congrFun eq 3⟩,data⟩
        (fun _ hi => high _ (sep.member hi)) (fun _ _ hx => avoid _ _ (subset sep _ _ hx)) sep
        (ih (fun _ hi => high _ (sep.external hi)) (fun _ _ hx => avoid _ _ (sep.callerRow _ _ hx))
          tail (fun i absent => new_ i (fun mem => absent (Finset.mem_insert_of_mem mem))))

def excluding (f h : Rows 6) := Arena.clearedRows h f.keys.toList

theorem exclude {f h : Rows 6} {i} (away : i∉f.keys) : (excluding f h).lookup i=h.lookup i := by
  simp [excluding,Arena.clearedRows_lookup,away]

theorem partition (retained : Preserves f h) : Anchor.Together (excluding f h) f h := by
  constructor
  · rw [show (Function.Embedding.refl ℕ : ℕ→ℕ)=id by rfl,Finset.image_id,excluding,Arena.clearedRows_keys,
      Finset.toList_toFinset]
    have kept := Payload.kept retained
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    have h : i∈f.keys → i∈h.keys := fun mem => kept mem
    tauto
  · intro i mem
    rw [excluding,Arena.clearedRows_keys,Finset.toList_toFinset] at mem
    exact (Finset.mem_sdiff.mp mem).2
  · intro i row rd
    rw [Anchor.row_refl]
    exact NavigationSpliceRepack.localKept _ _ i row rd
  · exact retained

theorem reacquire {α : Rows 6} (origin : Anchor.Together α f q) (after : Preserves q h) :
    Anchor.Together (excluding f h) f h ∧ Preserves α (excluding f h) ∧
    (∀i,i∉q.keys → (excluding f h).lookup i=h.lookup i) := by
  refine ⟨partition (fun i row rd => after _ _ (origin.callerRow i row rd)),?_,?_⟩
  · intro i row rd
    have off : i∉f.keys := origin.separate i (Finmap.mem_of_lookup_eq_some rd)
    rw [exclude off]
    exact after _ _ (subset origin _ _ rd)
  · exact fun _ absent => exclude (fun mem => absent (origin.external mem))

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
