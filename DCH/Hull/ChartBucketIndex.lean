module

public import DCH.Hull.ChartMutableIndex
public import DCH.Parametric.BucketCleanup
import Mathlib.Tactic

/-! The query directory and the resident editor share a heap. A bucket
transition can rewrite the membership lists and every secondary record,
while the resident pages and the routing rows retain their addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic
open RecordKeys.VerticalPathMachine (Kept)
open IntervalTree.BucketMemory (contents Distinct Valid)
open IntervalTree.BucketMemory.Native
open IntervalTree.Incidence (Ref)
open Parametric.ResidentFleet (Slot)
open scoped Classical

abbrev Epoch := IntervalTree.Sentinels.Symbolic.Mutable Base
abbrev Fleet := ℕ → Slot
abbrev DB := BucketMemory.State Base

structure Config where
  registry : Registry.Native.Directory
  extra : Registry.Native.Extra
  pages : Finset ℕ
  page : ℕ → ℕ
  point : ℕ → Point
  tag : Point → ℕ
  root : Word
  exponent : ℕ

abbrev Config.step (c : Config) (h k : Rows 6) (m b : Fleet) (db : DB) :=
  Transition c.registry c.extra c.pages c.page c.point h k m b db

abbrev Config.active (c : Config) (u : ℕ) := Ref.head u ∈ c.registry.nodes.live
abbrev Config.line (c : Config) (i : ℕ) := Ref.line i ∈ c.registry.nodes.live
abbrev Config.area (c : Config) (m : Fleet) := BucketMemory.Native.area c.registry c.pages m
abbrev Config.assets (c : Config) (m : Fleet) := ResidentFleet.assets c.pages m
def Config.space (c : Config) (h : Rows 6) (m : Fleet) :=
  overhead h c.registry c.pages m + capacity c.pages m

/-- A proof-only submap identifies the rows read by the routing controller.
Only the stable resident pages may overlap the editor's working area. -/
structure Routing (c : Config) (h : Rows 6) (m : Fleet) (epoch : Epoch) : Prop where
  rows : ∃ r : Rows 4,
    Directory c.page r c.root (RecordKeys.Root.named c.tag epoch.tree.root) ∧
    Kept r (Arena.project h) ∧ ∀i∈r.keys, i∈c.pages ∨ i∉c.area m
  active : ∀i∈epoch.tree.root.nodes, c.active i

/-- Current state between edits of a fixed routing directory. The input
points, their incidence lists, and all mutable resident roots are in the
physical image. -/
structure At (c : Config) (h : Rows 6) (m : Fleet) (epoch : Epoch) : Prop where
  routing : Routing c h m epoch
  joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m
  aligned : Aligned c.registry c.page m epoch.db
  valid : Valid baseHeap.toVerticalHeap c.point epoch.db
  distinct : Distinct c.point epoch.db
  bound : ∀u,c.active u → (epoch.db.heaps u).epoch.history ≤ c.exponent^4

variable {c : Config} {h k : Rows 6} {m b : Fleet} {epoch : Epoch} {db : DB}

theorem Routing.after (r : Routing c h m epoch) (step : c.step h k m b db) :
    Routing c k b {epoch with db := db} := by
  obtain ⟨rows,tree,kept,out⟩ := r.rows
  have live (i) (hi : i∈rows.keys) : i∈h.keys := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    simpa using (show i∈(Arena.project h).keys from Finmap.mem_of_lookup_eq_some (kept _ _ rd))
  refine ⟨⟨rows,tree,?_,?_⟩,r.active⟩
  · intro i row rd
    have mem : i∈rows.keys := Finmap.mem_of_lookup_eq_some rd
    have same : k.lookup i=h.lookup i := (out i mem).elim
      (step.pages i) (step.frame.rows i (live i mem))
    rw [Arena.project_lookup,same,←Arena.project_lookup]
    exact kept _ _ rd
  · intro i hi
    exact (out i hi).imp_right (step.frame.free (live i hi))

theorem At.after (old : At c h m epoch) (step : c.step h k m b db)
    (valid : Valid baseHeap.toVerticalHeap c.point db) (distinct : Distinct c.point db)
    (limit : ∀u,c.active u → (db.heaps u).epoch.history≤c.exponent^4) :
    At c k b {epoch with db := db} :=
  ⟨old.routing.after step,step.joint,step.aligned,valid,distinct,limit⟩

theorem At.space (old : At c h m epoch) : h.keys.card ≤ c.space h m := old.joint.space

theorem At.points (old : At c h m epoch) {u} (active : c.active u) :
    (m (c.page u)).image.points=contents epoch.db u :=
  congrArg Prod.fst (old.aligned.slots _ active)

theorem At.history (old : At c h m epoch) {u} (active : c.active u) :
    (m (c.page u)).history=(epoch.db.heaps u).epoch.history :=
  congrArg Prod.snd (old.aligned.slots _ active)

theorem At.residents (old : At c h m epoch) :
    SecondaryEpoch.Residents h epoch c.page (fun r => (m r).image) := by
  intro i hi
  have active := old.routing.active i hi
  exact ⟨_,_,old.joint.fleet.slots _ (old.joint.allocated i active),old.points active⟩

/-- Every intermediate bucket edit restores the physical index. This does
not require a geometry certificate for the partially updated epoch. -/
theorem At.layer (old : At c h m epoch) :
    Layer mutableBase c.exponent epoch c.tag (Arena.project h) c.root := by
  obtain ⟨_,dir,kept,_⟩ := old.routing.rows
  refine ⟨c.page,fun r => (m r).image.points,dir.mono kept,?_⟩
  intro i hi
  have inside : i∈epoch.tree.root.nodes := by
    rw [←BaseQuerySnapshot.root_names c.tag]
    rcases hi with ⟨x,hx⟩ | ⟨q,hq⟩
    · exact BaseQuerySnapshot.path_nodes _ x _ hx
    · exact BaseQuerySnapshot.visit_nodes _ _ q _ hq
  have active := old.routing.active i inside
  have slot := old.joint.fleet.slots _ (old.joint.allocated i active)
  refine ⟨_,old.bound i active,?_,mutable_link slot _⟩
  dsimp only
  rw [old.points active]
  exact (old.valid.2.1 i).2.2

end DCH.Primal.Physical.ChartIndex.Buckets
