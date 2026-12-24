module

public import DCH.Parametric.StoreProjection
public import DCH.IntervalTree.LineRepair
public import DCH.IntervalTree.BucketSplit
import Mathlib.Tactic

/-! The relabeling coupling preserves physical bucket links and all
owner decisions, while bounding the charged first-component work. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Relabel
open Cslib.Algorithms.Lean IntervalTree Columns.Dictionary BTree.Addressed BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ} (hp : VerticalHeap H D) (e : Key ↪o Key) (d : ℕ→Point)

def buckets (e : Key ↪o Key) (s : BucketMemory.State (H×H)) : BucketMemory.State H :=
  ⟨s.links,fun i => store e (s.heaps i)⟩

theorem functionUpdate {α β : Type*} (f : α→β) (t : ℕ→α) (u : ℕ) (a : α) :
    Function.update (f ∘ t) u (f a) = f ∘ Function.update t u a := by
  funext i; by_cases q : i=u <;> simp [q,Function.comp_def]

theorem bucket_eq {links : Registry.State} (t : ℕ→SecondaryStore.State (H×H)) (u : ℕ) (a : SecondaryStore.State (H×H)) :
    BucketMemory.State.mk links (Function.update (fun i => store e (t i)) u (store e a))=
    buckets e ⟨links,Function.update t u a⟩ :=
  congrArg (BucketMemory.State.mk links) (functionUpdate (store e) t u a)

theorem place_projects (s : BucketMemory.State (H×H)) (i : ℕ) (u : Option ℕ) :
    Projects (buckets e) (place hp (point e ∘ d) (buckets e s) i u) (place (both hp e) d s i u) := by
  cases u with
  | none => exact ⟨rfl,le_rfl⟩
  | some u =>
    have ⟨v,t⟩ := put_projects hp e (s.heaps u) (d i)
    simp only [Projects,place,Function.comp_apply,buckets] at *
    exact ⟨v ▸ bucket_eq e _ _ _,by omega⟩

theorem bucketErase_projects (s : BucketMemory.State (H×H)) (i : ℕ) :
    Projects (buckets e) (erase hp (point e ∘ d) (buckets e s) i) (erase (both hp e) d s i) := by
  cases h : s.links.actual.owner i with
  | none => simp only [Projects,erase,buckets,h];exact ⟨trivial,le_rfl⟩
  | some u =>
    have ⟨v,t⟩ := erase_projects hp e (s.heaps u) (d i)
    simp only [Projects,erase,buckets,h,Function.comp_apply] at *
    exact ⟨v ▸ bucket_eq e _ _ _,by omega⟩

theorem clear_projects (s : BucketMemory.State (H×H)) (u : ℕ) :
    Projects (Prod.map (buckets e) id) (clear hp (buckets e s) u) (clear (both hp e) s u) := by
  constructor
  · exact congrArg (fun a => (a,_)) (bucket_eq e s.heaps u (SecondaryStore.empty (both hp e)))
  · simp only [clear,buckets,store,size_map,both]; omega

theorem replenish_projects (s : BucketMemory.State (H×H)) (xs : List ℕ) :
    Projects (buckets e) (replenish hp (point e ∘ d) (buckets e s) xs) (replenish (both hp e) d s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i xs ih =>
    obtain ⟨v,t⟩ := place_projects hp e d s i (s.links.canonical.owner i)
    obtain ⟨v',t'⟩ := ih (place (both hp e) d s i (s.links.canonical.owner i)).ret
    simp only [Projects,replenish,show (buckets e s).links=s.links from rfl,v]
    exact ⟨v',by omega⟩

theorem clean_projects (s : BucketMemory.State (H×H)) (u : ℕ) :
    Projects (buckets e) (clean hp (point e ∘ d) (buckets e s) u) (clean (both hp e) d s u) := by
  obtain ⟨v,t⟩ := clear_projects hp e s u
  obtain ⟨v',t'⟩ := replenish_projects hp e d (clear (both hp e) s u).ret.1 (clear (both hp e) s u).ret.2
  simp only [Projects,clean,v,Prod.map,id_eq]; exact ⟨v',Nat.add_le_add_right (Nat.add_le_add t t') 1⟩

theorem repair_projects (s : BucketMemory.State (H×H)) (u : ℕ) :
    Projects (buckets e) (repair hp (point e ∘ d) (buckets e s) u) (repair (both hp e) d s u) := by
  have ⟨v,t⟩ := clean_projects hp e d s u
  simp only [Projects,repair,show (buckets e s).links=s.links from rfl]
  split <;> simp_all

theorem tidy_projects (s : BucketMemory.State (H×H)) (u : Option ℕ) :
    Projects (buckets e) (tidy hp (point e ∘ d) (buckets e s) u) (tidy (both hp e) d s u) := by
  cases u with | none => exact ⟨rfl,le_rfl⟩ | some u => exact repair_projects hp e d s u

theorem split_projects (b : Bounds) (s : BucketMemory.State (H×H)) (ev : Event) :
    Projects (buckets e) (BucketMemory.split hp (point e ∘ d) b (buckets e s) ev)
      (BucketMemory.split (both hp e) d b s ev) := by
  obtain ⟨v,t⟩ := clean_projects hp e d {s with links := (Registry.splitHomes s.links ev b).ret} ev.old
  refine ⟨v,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left t _) 1

theorem splits_projects (b : Bounds) (s : BucketMemory.State (H×H)) (es : List Event) :
    Projects (buckets e) (splits hp (point e ∘ d) b (buckets e s) es)
      (splits (both hp e) d b s es) := by
  induction es with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons a as ih =>
    have ⟨v,t⟩ := ih
    have ⟨v',t'⟩ := split_projects hp e d b (splits (both hp e) d b s as).ret a
    simp only [Projects,splits,v]
    exact ⟨v',by omega⟩

theorem adjust_projects (m : Extents) (s : BucketMemory.State (H×H)) (i : ℕ) (dst : Option Placement) :
    Projects (buckets e) (adjust hp (point e ∘ d) m (buckets e s) i dst) (adjust (both hp e) d m s i dst) := by
  cases dst with
  | none => exact ⟨rfl,le_rfl⟩
  | some z =>
    simp only [Projects,adjust,show (buckets e s).links=s.links from rfl]
    generalize eq : s.links.actual.owner i=own
    cases own with
    | none =>
      have ⟨v,t⟩ := place_projects hp e d s i (some z.node)
      exact ⟨v,Nat.add_le_add_right t 2⟩
    | some u =>
      dsimp only
      split
      · exact ⟨rfl,le_rfl⟩
      · have ⟨v,t⟩ := bucketErase_projects hp e d s i
        have ⟨v',t'⟩ := place_projects hp e d (erase (both hp e) d s i).ret i (some z.node)
        rw [v]; exact ⟨v',Nat.add_le_add_right (Nat.add_le_add t t') 5⟩

theorem revise_projects (m : Extents) (s : BucketMemory.State (H×H)) (i : ℕ) (dst : Option Placement) :
    Projects (buckets e) (revise hp (point e ∘ d) m (buckets e s) i dst) (revise (both hp e) d m s i dst) := by
  obtain ⟨v,t⟩ := adjust_projects hp e d m s i dst
  simp only [Projects,revise,v]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right t _) 2⟩

theorem change_projects (m : Extents) (s : BucketMemory.State (H×H)) (i : ℕ) (dst : Option Placement) :
    Projects (buckets e) (changeLine hp (point e ∘ d) m (buckets e s) i dst) (changeLine (both hp e) d m s i dst) := by
  have ⟨v,t⟩ := revise_projects hp e d m s i dst
  have ⟨v',t'⟩ := tidy_projects hp e d (revise (both hp e) d m s i dst).ret (s.links.actual.owner i)
  simp only [Projects,changeLine,v,show (buckets e s).links=s.links from rfl]; exact ⟨v',by omega⟩

end DCH.Parametric.Relabel
